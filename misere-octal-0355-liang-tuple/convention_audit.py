#!/usr/bin/env python3
"""Check small printed words against global conventions and alternative short codes."""
from functools import lru_cache
from itertools import permutations, product
import json

from verify_kai import PRINTED


def evaluator(masks, terminal, style='standard'):
    @lru_cache(None)
    def moves(n):
        out = set()
        for s, d in enumerate(masks):
            r = n-s
            if r < 0:
                break
            if d&1 and (r == 0 or (s and style == 'delete-any')):
                out.add(())
            if r>0 and s and (d&2 or (d&1 and style in ('delete-as-keep', 'allow-zero-split'))) or r>0 and s and d&4 and style == 'allow-zero-split':
                out.add((r,))
            if d&4:
                for a in range(1, r//2+1):
                    if style == 'no-equal-split' and a == r-a:
                        continue
                    if style == 'equal-only' and a != r-a:
                        continue
                    out.add((a,r-a))
        return sorted(out)

    @lru_cache(maxsize=200000)
    def win(u):
        movable = False
        for i, n in enumerate(u):
            if i and u[i-1] == n:
                continue
            for m in moves(n):
                movable = True
                child = tuple(sorted(u[:i]+u[i+1:]+m))
                if not win(child):
                    return True
        return terminal if not movable else False
    return win


def score(masks, terminal, flip, offset, style, target):
    win = evaluator(masks,terminal,style)
    prefix = ''
    try:
        for i,label in enumerate(target):
            n = i + offset
            c = 'N' if win((n,) if n else ()) ^ flip else 'P'
            prefix += c
            if c != label:
                break
    finally:
        win.cache_clear()
    return len(prefix)-(prefix[-1]!=target[len(prefix)-1]), prefix


def shifts(masks):
    for seq in set(permutations(masks[1:])):
        yield (0,*seq)
        yield (seq[0]&4,*seq[1:],0)
        yield (0,0,*seq)


def main():
    witness = ((22,3,*([2]*8)), (21,*([2]*9)))
    for name,text in PRINTED.items():
        target = ''.join(text.split())
        native = tuple(int(c) for c in name if c!='.')
        f = evaluator(native,True)
        print('literal', name, ''.join('N' if f((n,)) else 'P' for n in range(1,len(target)+1)), 'target',target,flush=True)
        if name == '0.355':
            print('literal witness', ['N' if f(tuple(sorted(u))) else 'P' for u in witness],flush=True)
        f.cache_clear()
        variants = set()
        for bits in permutations((1,2,4)):
            masks = tuple(sum(a for j,a in enumerate(bits) if d & 1<<j) for d in native)
            for m in shifts(masks):
                variants.add(m)
        champion = -1; winners=[]; matches=[]; tested=0
        for masks, terminal, flip, start, style in product(sorted(variants), (True,False), (False,True), (0,1,2), ('standard','delete-as-keep','delete-any','allow-zero-split','no-equal-split','equal-only')):
            n, word = score(masks,terminal,flip,start,style,target)
            row=[masks,terminal,flip,start,style,word]
            tested+=1
            if n==len(target): matches.append(row)
            if n>champion: champion=n; winners=[]
            if n==champion: winners.append(row)
        print('conventions',name,json.dumps(dict(tested=tested,max_prefix=champion,examples=winners[:6],matches=matches)),flush=True)
        champion=-1; winners=[]; matches=[]; tested=0
        # Enumerate every ordinary three-digit rule (plus optional zero-token split),
        # allowing normal/misère, inverted labels, and size starting at 0, 1, or 2.
        for masks, terminal, flip, start in product(product((0,4),range(8),range(8),range(8)), (True,False), (False,True), (0,1,2)):
            n,word=score(masks,terminal,flip,start,'standard',target)
            row=[masks,terminal,flip,start,word]
            tested+=1
            if n==len(target): matches.append(row)
            if n>champion: champion=n; winners=[]
            if n==champion: winners.append(row)
        print('all short codes',name,json.dumps(dict(tested=tested,max_prefix=champion,examples=winners[:6],matches=matches)),flush=True)
        if name=='0.355':
            for masks,terminal,flip,_,*rest in matches:
                f=evaluator(masks,terminal)
                print('alternate witness',masks,['N' if f(tuple(sorted(u))) ^ flip else 'P' for u in witness],flush=True)
                f.cache_clear()


if __name__ == '__main__':
    main()
