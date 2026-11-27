"""Independent misere solver for octal games, written without reading the repo's checkers.

Octal code 0.d1d2d3...: removing k tokens from a heap of size n is legal when
  bit 1 of d_k: n == k            (heap vanishes)
  bit 2 of d_k: n >  k            (one nonempty heap n-k remains)
  bit 4 of d_k: n >= k + 2        (remainder n-k split into two nonempty heaps)
Misere: the player who cannot move WINS (last mover loses), so the terminal
position is N, and otherwise a position is N iff some move reaches a P position.
"""
import sys
from functools import lru_cache

sys.setrecursionlimit(1_000_000)


def make(digits, misere=True):
    @lru_cache(maxsize=None)
    def heap_moves(n):
        """All replacements (tuples of heaps) for a single heap of size n."""
        out = set()
        for k, d in enumerate(digits, start=1):
            if k > n:
                break
            r = n - k
            if d & 1 and r == 0:
                out.add(())
            if d & 2 and r >= 1:
                out.add((r,))
            if d & 4 and r >= 2:
                for a in range(1, r // 2 + 1):
                    out.add((a, r - a))
        return tuple(out)

    def children(pos):
        seen = set()
        for i, h in enumerate(pos):
            if i and pos[i - 1] == h:
                continue
            rest = pos[:i] + pos[i + 1:]
            for rep in heap_moves(h):
                seen.add(tuple(sorted(rest + rep, reverse=True)))
        return seen

    memo = {}

    def win(pos):
        """True = N (player to move wins)."""
        pos = tuple(sorted(pos, reverse=True))
        # iterative DFS to avoid deep recursion
        stack = [pos]
        while stack:
            p = stack[-1]
            if p in memo:
                stack.pop()
                continue
            ch = children(p)
            if not ch:
                memo[p] = misere  # terminal: N in misere, P in normal
                stack.pop()
                continue
            pending = [c for c in ch if c not in memo]
            if pending:
                stack.extend(pending)
                continue
            memo[p] = any(not memo[c] for c in ch)
            stack.pop()
        return memo[pos]

    return win, children, memo


if __name__ == "__main__":
    win, children, memo = make((3, 5, 5))
    L = lambda b: "N" if b else "P"

    print("single heaps 1..35:", "".join(L(win((n,))) for n in range(1, 36)))

    A = (22, 3) + (2,) * 8
    B = (21, 2) + (2,) * 8
    print("A =", A, "->", L(win(A)))
    print("B =", B, "->", L(win(B)))
    pkids = sorted(c for c in children(B) if not memo[c])
    print("P-children of B:", pkids)
    print("A has", len(children(A)), "children; all N:", all(memo[c] for c in children(A)))

    # reachable-state count from A and B (to compare with the repo's 15,103)
    def reach(roots):
        seen, todo = set(), list(roots)
        while todo:
            p = todo.pop()
            if p in seen:
                continue
            seen.add(p)
            todo.extend(children(p))
        return seen
    R = reach([A, B])
    arcs = sum(len(children(p)) for p in R)
    print("reachable states from {A,B}:", len(R), " arcs:", arcs)
