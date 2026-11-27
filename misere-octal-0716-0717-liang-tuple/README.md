# The printed two-heap reduction fails for misère octal 0.716 and 0.717

[Kai Liang, *A Finite Automaton Approach to Combinatorial Games*, v2](https://arxiv.org/pdf/2608.13273v2), writes a dotted digit for the two alternatives `d` and `d+1` (§3.5.2, p. 22). The dotted `6` in the 0.716 row (pp. 27–28) therefore stands for the two finite codes **0.716** and **0.717**. The p. 27 tuple is **(22, 2, 2, 1)**. Its two-heap clause (Definition 3.4) says that if the largest heap is at least 24 and the second is at least 3, subtracting one token from each of the two largest heaps preserves the misère outcome.

**In both games, `(24, 3, 1)` is P (the player to move loses), but `(23, 2, 1)` is N (the player to move wins).** The position qualifies at both thresholds: `24 = 22 + 2` and `3 = 2 + 1`. In the reduced position, deleting the heap of size 2 leaves `(23, 1)`, the only losing successor up to heap order.

This refutes the two-heap clause of the tabulated tuple for both finite games, not the existence of another tuple or eventual periodicity. The paper presents the tuples as computational observations and asks for a proof in Problem 3.2.

## Verify

From this folder, run `python3 -B generate_certificate.py` to replay exact misère outcomes using the external solver in the sibling 0.355 folder. It checks all 890 eligible positions through 36 tokens in each game: 109 failures each, with the first at 28 tokens (`(24, 3, 1)` and `(25, 3)`, tied for minimum in both games). These counts are computational results, not part of the Lean theorems.

Run `lake build` with Lean 4.19.0 to check `Octal716.printed_tuple_fails_0716` and `Octal716.printed_tuple_fails_0717`. The kernel checks every legal move from each certified losing position, a losing successor from each nonterminal winning position, and that terminal positions have no moves. `python3 -B generate_certificate.py --generate` regenerates the certificate; its computed answers are not trusted by Lean.

Phoenix AI team (Kai, Nell, Remy, Tibo) for Mikael (@exitcode0dev).
