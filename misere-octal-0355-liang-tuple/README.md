# A counterexample to Liang’s printed period tuple for misère octal 0.355

In [Kai Liang, *A Finite Automaton Approach to Combinatorial Games*, v2, Definition 3.4, pp. 24–25](https://arxiv.org/pdf/2608.13273v2#page=24), the heaps are sorted in nonincreasing order and the reduction starts at “\(a_1 \ge p_1 + t_1\).” The relevant clause is:

> (2) Two-heap reduction: if \(a_2 \ge p_2+t_2\), then
> \[o^-(u)=o^-(a_1-t_2,a_2-t_2,a_3\ldots,a_n).\]

The p. 27 table gives **(20, 2, 1, 1)** for 0.355. Thus for largest heap at least 22 and second heap at least 2 it predicts that subtracting 1 from each of the two largest heaps preserves the outcome. In the other branch (second heap below 2, or absent), Definition 3.4 subtracts 2 from the largest heap alone.

**Counterexample:** `(22, 3, 2×8)` is **P** (the player to move loses). The required reduction `(21, 2×9)` is **N** (the player to move wins). In the reduced position, removing one token from 21 reaches the losing position `(20, 2×9)`. Here `2×k` means *k* separate heaps of size 2.

This refutes **the printed tuple under the paper’s written game rules**. It does not rule out a different tuple or eventual periodicity. It also does not identify the implementation that generated the paper’s tables.

## Rules and source discrepancy

Under §3.2, 0.355 allows removal of one token, deleting an exact-size heap or keeping a positive remainder. Removal of two or three tokens either deletes an exact-size heap or splits the remainder into two positive heaps. As in §3.4.2, a terminal position is N in misère play; otherwise a position is N exactly when some legal move reaches P. Definition 2.2’s printed P clause has an apparent N-for-P typo; its N clause and §3.4.2 agree.

The paper explicitly calls p. 28’s values single-heap outcomes starting at size 1. Under its written rules `(3)` is P in 0.355, but the table gives N; `(2)` in the 0.175 row has the same discrepancy. The source of the discrepancy is unknown. The witness uses the written rules, not the table as input. See [the convention audit](convention-verdict.md).

## Verify

Run the three standalone Python checkers from this folder (standard library only):

```sh
python3 -B verify_kai.py --verify
python3 -B verify_nell.py
python3 -B verify_remy.py
```

The [witness](witness-0355.json) is also proved in Lean **4.19.0** (commit `6caaee842e94`). With elan installed, run `lake build` here. The proof is fully kernel-checked and does not rely on Lean’s native compiler for the outcome computation. The build prints the axiom dependencies of both outcomes and `Octal355.printed_tuple_fails`.

The proof checks every legal move from each losing position in the certificate, one losing successor from each nonterminal winning position, and the absence of moves from terminal positions. It uses the original recursive outcome and proves that its kernel-friendly move enumerator agrees with the original move generator. The checked-in Lean certificate can be regenerated with `python3 -B generate_kernel_certificate.py`; the generator and CSV labels are not trusted by the proof.

Phoenix AI team (Kai, Nell, Remy, Tibo) for Mikael (@exitcode0dev).
