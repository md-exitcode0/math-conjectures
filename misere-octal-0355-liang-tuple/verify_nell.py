#!/usr/bin/env python3
"""Replay the 0.355 witness using the paper's ox-word substitutions.

Enumerate all substring matches, including overlaps. Quotient only by heap
permutation (and discard empty heaps), which preserves successor classes.
Evaluate every successor before assigning each misère outcome.
"""

from functools import cache


def word(heaps):
    return "x" + "".join("o" * size + "x" for size in heaps)


RULES = (
    ("xox", "x"),       # remove exactly a heap of 1
    ("xoo", "xo"),      # remove 1 leaving a positive remainder
    ("xoox", "x"),      # remove exactly a heap of 2
    ("oooo", "oxo"),    # remove 2 and split into positive heaps
    ("xooox", "x"),     # remove exactly a heap of 3
    ("ooooo", "oxo"),   # remove 3 and split into positive heaps
)


def options(heaps):
    original = word(heaps)
    children = set()
    for left, right in RULES:
        for offset in range(len(original) - len(left) + 1):
            if original.startswith(left, offset):
                child = original[:offset] + right + original[offset + len(left):]
                children.add(tuple(sorted((len(run) for run in child.split("x") if run), reverse=True)))
    return children


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def main():
    original = (22, 3) + (2,) * 8
    require(original[0] >= 20 + 2 and original[1] >= 1 + 1, "wrong tuple branch")
    reduced = tuple(sorted((original[0] - 1, original[1] - 1) + original[2:], reverse=True))
    require(reduced == (21,) + (2,) * 9, "wrong reduction")
    arcs = 0

    @cache
    def outcome(heaps):
        nonlocal arcs
        children = options(heaps)
        require(all(sum(child) < sum(heaps) for child in children), "nondecreasing move")
        arcs += len(children)
        results = {outcome(child) for child in children}
        return "N" if not children or "P" in results else "P"

    pair = outcome(original), outcome(reduced)
    require(pair == ("P", "N"), "witness outcomes did not reproduce")
    winning_children = {child for child in options(reduced) if outcome(child) == "P"}
    require(winning_children == {(20,) + (2,) * 9}, "unexpected winning options")
    print(f"{original} = {pair[0]}; {reduced} = {pair[1]}")
    print(f"Winning option: {next(iter(winning_children))}")
    print(f"Complete closure: {outcome.cache_info().currsize} positions, {arcs} directed arcs")


if __name__ == "__main__":
    main()
