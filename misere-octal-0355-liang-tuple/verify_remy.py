#!/usr/bin/env python3
"""Independent exact 0.355 verifier from Liang, arXiv:2608.13273v2.

Use the octal digit table in §3.2 and the explicit misère formulation
in §3.4.2: terminal is N; nonterminal is N iff some option is P.
The P test in Def. 2.2 has a stray N where its companion N test and
§3.4.2 require P. No Grundy values, quotient, or periodicity are used.
"""

from functools import cache


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def heap_options(size):
    """All unordered replacements for one heap, decoded from 0.355."""
    for removed, digit in enumerate((3, 5, 5), start=1):
        remaining = size - removed
        if remaining == 0 and digit & 1:
            yield ()
        if remaining > 0 and digit & 2:
            yield (remaining,)
        if digit & 4:
            for left in range(1, remaining // 2 + 1):
                yield (left, remaining - left)


def options(heaps):
    """Sorted tuples represent multisets; duplicate moves are immaterial."""
    children = set()
    for i, size in enumerate(heaps):
        if i and size == heaps[i - 1]:
            continue
        rest = heaps[:i] + heaps[i + 1:]
        for replacement in heap_options(size):
            children.add(tuple(sorted(rest + replacement, reverse=True)))
    return children


@cache
def outcome(heaps):
    children = options(heaps)
    # Deliberately evaluate every option so cache size counts the full closure.
    results = {outcome(child) for child in children}
    return "N" if not children or "P" in results else "P"


def main():
    for size, expected in {
        1: {()}, 2: {(), (1,)}, 3: {(), (2,)},
        4: {(3,), (1, 1)},
        6: {(5,), (1, 3), (2, 2), (1, 2)},
    }.items():
        require(set(heap_options(size)) == expected, f"bad heap-{size} rules")
    require(outcome(()) == "N" and outcome((1,)) == "P", "bad misère base")

    original = (22, 3) + (2,) * 8
    p1, t1, p2, t2 = (20, 2, 1, 1)  # Def. 3.4 and printed p. 27
    require(original[0] >= p1 + t1, "largest heap fails threshold")
    require(original[1] >= p2 + t2, "second heap fails threshold")
    reduced = (original[0] - t2, original[1] - t2) + original[2:]
    require(reduced == (21,) + (2,) * 9, "unexpected reduction")
    child = (20,) + (2,) * 9
    require(child in options(reduced), "claimed child is not legal")
    require((21, 3) + (2,) * 8 in options(original), "first reachability edge absent")
    require(reduced in options((21, 3) + (2,) * 8), "second reachability edge absent")

    for label, root, expected in (
        ("original", original, "P"),
        ("reduced", reduced, "N"),
        ("child", child, "P"),
    ):
        outcome.cache_clear()
        result = outcome(root)
        print(f"{label}: {root}={result}; reachable including root: "
              f"{outcome.cache_info().currsize}; immediate options: {len(options(root))}")
        require(result == expected, f"unexpected {label} outcome")
    print("Verified: the applicable published tuple changes the misère outcome.")


if __name__ == "__main__":
    main()
