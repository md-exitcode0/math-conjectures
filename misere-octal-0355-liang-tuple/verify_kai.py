#!/usr/bin/env python3
"""Exact misère octal outcomes and bounded Liang tuple comparison."""
import argparse
import fcntl
from functools import lru_cache
import hashlib
from itertools import product
import json
import os
from pathlib import Path
import resource
import time

ROOT = Path(__file__).resolve().parent
TUPLES = {'0.355': (20, 2, 1, 1), '0.175': (19, 4, 1, 2)}
PRINTED = {
    '0.355': 'P N N N N N N N N N N N N N P N P N P N P N P N P N P N P N P N P N P',
    '0.175': 'P N N N N N N N N N N N N N N N P P N N P P N N P P N N P P N N P P N',
}


def canonical(heaps):
    return tuple(sorted((n for n in heaps if n), reverse=True))


def single_heap_moves(code, n):
    prefix, digits = code.split('.')
    if prefix != '0':
        raise ValueError('this total-token evaluator supports no zero-removal moves')
    for s, char in enumerate(digits, 1):
        if s > n:
            break
        mask, r = int(char, 8), n-s
        if not r and mask & 1:
            yield ()
        if r and mask & 2:
            yield (r,)
        if mask & 4:
            for b in range(1, r//2+1):
                yield (r-b, b)


class Budget(Exception):
    pass


def engine(code, deadline=float('inf')):
    moves = lru_cache(maxsize=1024)(lambda n: tuple(single_heap_moves(code, n)))
    calls = 0

    @lru_cache(maxsize=600_000)
    def is_n(u):
        nonlocal calls
        calls += 1
        if calls % 1024 == 0 and time.monotonic() >= deadline:
            raise Budget
        has_moves = False
        for i, heap in enumerate(u):
            if i and heap == u[i-1]:
                continue
            options = moves(heap)
            if not options:
                continue
            has_moves = True
            rest = u[:i] + u[i+1:]
            for option in options:
                if not is_n(canonical(rest + option)):
                    return True
        return not has_moves

    return is_n


def reduction(code, u):
    p1, t1, p2, t2 = TUPLES[code]
    if not u or u[0] < p1+t1:
        return None
    if len(u) == 1 or u[1] < p2+t2:
        return 'single', canonical((u[0]-t1,) + u[1:])
    return 'two', canonical((u[0]-t2, u[1]-t2) + u[2:])


def partitions(n, largest):
    if not n:
        yield ()
    else:
        for a in range(min(n, largest), 0, -1):
            for rest in partitions(n-a, a):
                yield (a,) + rest


def eligible(code, total):
    threshold = sum(TUPLES[code][:2])
    for a in range(total, threshold-1, -1):
        for rest in partitions(total-a, a):
            yield (a,) + rest


def boundaries(code, max_heap):
    threshold = sum(TUPLES[code][:2])
    edge = sum(TUPLES[code][2:])
    seen = set()
    for a, tail in product(range(threshold, max_heap+1), (
        (), (edge-1,), (edge-1,)*4, (edge,), (edge,)*3,
        (edge+1, edge, edge), ('tie',), ('tie',)*2, ('tie',edge,edge),
    )):
        u = canonical((a,) + tuple(a if x == 'tie' else x for x in tail))
        if u not in seen:
            seen.add(u)
            yield u


def check_controls():
    # 0.333... is Nim; with bounded heaps only the first 8 digits matter.
    nim = engine('0.'+'3'*8)
    count = 0
    for total in range(19):
        for u in partitions(total, 8):
            xor = 0
            for a in u:
                xor ^= a
            expect = len(u)%2 == 0 if all(a == 1 for a in u) else xor != 0
            assert nim(u) == expect, ('Nim', u)
            count += 1
    assert set(single_heap_moves('0.355', 1)) == {()}
    assert set(single_heap_moves('0.355', 3)) == {(), (2,)}
    assert set(single_heap_moves('0.355', 7)) == {(6,), (4,1), (3,2), (3,1), (2,2)}
    for code, printed in PRINTED.items():
        solve = engine(code)
        observed = ' '.join('N' if solve((n,)) else 'P' for n in range(1,36))
        # The printed table fails elementary hand checks under the paper's rules.
        hand = {'0.355': 'P N P N P N N', '0.175': 'P P N N P P N'}[code]
        assert observed.split()[:7] == hand.split(), (code, observed, hand)
        mismatches = [n for n, (a,b) in enumerate(zip(observed.split(), printed.split(), strict=True), 1) if a != b]
        print(f'SOURCE TABLE DISAGREEMENT {code}: sizes {mismatches}; observed {observed}', flush=True)
        solve.cache_clear()
    print(f'PASS: {count} solved Nim positions, 14 hand-checked single heaps, explicit split controls', flush=True)


def atomic_json(path, row):
    temp = path.with_suffix('.tmp')
    with temp.open('w') as f:
        json.dump(row, f, sort_keys=True, indent=2)
        f.write('\n')
        f.flush()
        os.fsync(f.fileno())
    os.replace(temp, path)


def run(code, total, max_heap, seconds):
    deadline = time.monotonic()+seconds
    compact = code.replace('.', '')
    path = ROOT/f'checkpoint-{compact}.json'
    pin = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    state = dict(code=code, pin=pin, total_limit=total, max_heap=max_heap,
                 envelope_total=sum(TUPLES[code][:2]), envelope_index=0,
                 boundary_index=0, compared=0, status='running', coverage={})
    if path.exists():
        saved = json.loads(path.read_text())
        for k in ('code', 'pin', 'total_limit', 'max_heap'):
            if state[k] != saved[k]:
                raise SystemExit(f'checkpoint mismatch: {k}')
        state = saved
        if state['status'] in ('hit', 'done'):
            raise SystemExit(f"not rerunning {state['status']} checkpoint")
    if list(ROOT.glob('witness-*.json')):
        raise SystemExit('witness already present; review first')
    state['status'] = 'running'
    solve = engine(code, deadline)
    last_save = 0

    def save_if_due():
        nonlocal last_save
        if time.monotonic()-last_save >= 4:
            last_save = time.monotonic()
            atomic_json(path, state)

    def compare(u, phase):
        if time.monotonic() >= deadline:
            raise Budget
        b, v = reduction(code, u)
        lhs, rhs = solve(u), solve(v)
        labels = ['N' if x else 'P' for x in (lhs, rhs)]
        state['compared'] += 1
        tags = [phase, b]
        if len(u)>1 and u[0] == u[1]:
            tags.append('tied_max')
        if len(u)>2 and u[1] == u[2]:
            tags.append('repeated_third')
        if len(u)>3 and u[2] == u[3]:
            tags.append('third_equals_fourth')
        if len(u)>1 and u[1] in (sum(TUPLES[code][2:])-1, sum(TUPLES[code][2:])):
            tags.append(f'second_{u[1]}')
        for tag in tags:
            state['coverage'][tag] = state['coverage'].get(tag,0)+1
        if lhs != rhs:
            proof = dict(code=code, parameters=TUPLES[code], position=u, branch=b,
                         reduced=v, outcomes=labels, total=sum(u), phase=phase,
                         engine_sha256=pin)
            atomic_json(ROOT/f'witness-{compact}.json', proof)
            print(json.dumps(proof), flush=True)
            state['status'] = 'hit'
            return False
        return True

    try:
        # Do the early exhaustive envelope first. Above that, interleave one
        # targeted case per total to avoid starving the boundary lane.
        stress = list(boundaries(code, max_heap))
        for t in range(state['envelope_total'], total+1):
            state['envelope_total'] = t
            for j, u in enumerate(eligible(code, t)):
                if j < state['envelope_index']:
                    continue
                if not compare(u, 'envelope'):
                    return
                state['envelope_index'] = j+1
                save_if_due()
            state['envelope_total'], state['envelope_index'] = t+1, 0
            if t >= 28 and state['boundary_index'] < len(stress):
                if not compare(stress[state['boundary_index']], 'boundary'):
                    return
                state['boundary_index'] += 1
                save_if_due()
        while state['boundary_index'] < len(stress):
            if not compare(stress[state['boundary_index']], 'boundary'):
                return
            state['boundary_index'] += 1
            save_if_due()
        state['status'] = 'done'
    except Budget:
        state['status'] = 'wave_budget'
    finally:
        state['memo'] = solve.cache_info()._asdict()
        atomic_json(path, state)
        print(json.dumps(state), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--controls', action='store_true')
    parser.add_argument('--verify', action='store_true', help='replay the frozen witness without changing files')
    parser.add_argument('--code', choices=TUPLES, default='0.355')
    parser.add_argument('--seconds', type=int, default=500)
    parser.add_argument('--total', type=int, default=55)
    parser.add_argument('--max-heap', type=int, default=48)
    args = parser.parse_args()
    if args.verify:
        u = (22, 3) + (2,) * 8
        v = (21,) + (2,) * 9
        solve = engine('0.355')
        if (solve(u), solve(v)) != (False, True):
            raise SystemExit('Witness replay failed')
        print(f'{u}=P; {v}=N')
        return
    if os.nice(0) < 15 or not 0 < args.seconds <= 540 or not 22 <= args.total <= 80 or not 22 <= args.max_heap <= 80:
        parser.error('require nice >=15 and bounded search arguments')
    cap = 768*1024*1024
    _, hard = resource.getrlimit(resource.RLIMIT_AS)
    if hard != resource.RLIM_INFINITY:
        cap = min(cap, hard)
    resource.setrlimit(resource.RLIMIT_AS,(cap,cap))
    with (ROOT/'search.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        if args.controls:
            check_controls()
        else:
            run(args.code, args.total, args.max_heap, args.seconds)


if __name__ == '__main__':
    main()
