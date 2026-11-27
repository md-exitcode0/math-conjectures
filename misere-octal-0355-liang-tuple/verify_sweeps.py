#!/usr/bin/env python3
"""Reproduce the README's bounded checks from Liang's pinned v2 PDF."""
import argparse
import hashlib
import re
import subprocess
import unicodedata
from functools import cache
from pathlib import Path

from verify_kai import engine, partitions

PDF_SHA256 = '5ff792cb77f1d25e7ad61daff7f9b9eab611ce13583debe5511de597cc589b09'
CODE = r'([04]\.[0-7\u0304\u0307\u0308]+)'


def read_tables(pdf):
    if hashlib.sha256(pdf.read_bytes()).hexdigest() != PDF_SHA256:
        raise ValueError('Expected the pinned arXiv:2608.13273v2 PDF')
    text = subprocess.check_output(['pdftotext', '-layout', str(pdf), '-'], text=True,
                                   encoding='utf-8')
    table = text.split('Code      p1', 1)[1].split('Given as a pair (preperiod, period).', 1)[0]
    tuples = {code: tuple(map(int, fields)) for code, *fields in re.findall(
        CODE + r'\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)', table)}
    words = dict(re.findall(CODE + r' +([PN](?: [PN])+) +\.\.\.', text))
    if len(tuples) != 25 or tuples.keys() != words.keys() or any(
        len(word.split()) != 35 for word in words.values()
    ):
        raise ValueError('Unexpected extraction of pages 27–28')
    return tuples, words


def finite_game(code):
    # Diacritics are not additional move rules in this experiment.
    digits = tuple(int(c) for c in unicodedata.normalize('NFD', code) if c in '01234567')

    @cache
    def replacements(heap):
        options = []
        for k, mask in enumerate(digits[:heap+1]):
            left = heap - k
            if mask & 1 and left == 0:
                options.append(())
            if mask & 2 and left > 0:
                options.append((left,))
            if mask & 4:
                options.extend((i, left-i) for i in range(1, left//2+1))
        return options

    @cache
    def is_n(u):
        # A zero-token split increases heap count, so (total, total-heaps)
        # still strictly decreases lexicographically on every legal move.
        has_move = False
        for i, heap in enumerate(u):
            if i and u[i-1] == heap:
                continue
            rest = u[:i] + u[i+1:]
            for rep in replacements(heap):
                has_move = True
                if not is_n(tuple(sorted(rest + rep, reverse=True))):
                    return True
        return not has_move

    return is_n


def scan(solve, params, limit):
    p1, t1, p2, t2 = params
    counts = [0, 0, 0]
    failures = [[], []]
    for total in range(p1+t1, limit+1):
        for a in range(p1+t1, total+1):
            for rest in partitions(total-a, a):
                single = not rest or rest[0] < p2+t2
                if single:
                    reduced = (a-t1,) + rest
                    counts[1] += 1
                    counts[2] += not rest
                else:
                    reduced = (a-t2, rest[0]-t2) + rest[1:]
                reduced = tuple(sorted(filter(None, reduced), reverse=True))
                counts[0] += 1
                if solve((a,) + rest) != solve(reduced):
                    failures[int(not single)].append(total)
    return counts, failures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('pdf', type=Path)
    args = parser.parse_args()
    tuples, words = read_tables(args.pdf)
    solve = engine('0.355')
    counts, (single, two) = scan(solve, tuples['0.355'], 44)
    assert counts == [18994, 276, 23] and not single and two == [41, 43, 43, 44]
    print(f'0.355 through total 44: {counts[0]} eligible, {counts[1]} single-branch '
          f'({counts[2]} singleton), {len(single)} single-branch failures, '
          f'two-heap failure totals {two}')
    solve.cache_clear()

    disagreements = survivors = 0
    sizes = []
    for code, params in tuples.items():
        solve = finite_game(code)
        disagreements += any(solve((i,)) != (symbol == 'N')
                             for i, symbol in enumerate(words[code].split(), 1))
        counts, failures = scan(solve, params, sum(params[:2])+12)
        survivors += not any(failures)
        sizes.append(counts[0])
        solve.cache_clear()
    assert (disagreements, survivors, min(sizes), max(sizes)) == (25, 24, 873, 890)
    print(f'Finite visible-digit decoding: {disagreements}/25 singleton rows disagree; '
          f'{survivors}/25 tuples survive through p1+t1+12 ({min(sizes)}–{max(sizes)} '
          'eligible positions per tuple)')


if __name__ == '__main__':
    main()
