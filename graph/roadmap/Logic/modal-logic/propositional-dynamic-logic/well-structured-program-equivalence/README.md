# Well-structured program equivalence

Goldblatt and Jackson prove that validity is Π¹₁-hard for [well-structured PDL with the fixed-point test](well-structured-pdl-with-fix.md) over the atomic programs $a_0, a_1, a_2, \dots$ and the atomic propositions $q_0, q_1, q_2, \dots$, indexed by the natural numbers, with formulas coded by natural numbers through a computable injective coding whose set of codes is decidable and whose decoding is computable. Its programs are built from atomic programs by composition and while loops, and its formulas from atomic propositions by the Boolean connectives, the modal operators and the test fix, which holds at a state when some run of a program from that state terminates and every terminating run ends where it started. The hardness holds both over all relational models and over those in which atomic programs denote partial functions, and the source states it for every variant of PDL that can express these constructions (Theorem 4.1, p. 5). It follows that strict deterministic PDL with intersection (SDIPDL), whose decidability the source describes as an open question (p. 2), is highly undecidable.

- [Program equivalence](program-equivalence.md)
- [The fixed-point test](fixed-point-test.md)
- [The fixed-point test through program equivalence, and program equivalence through intersection](fix-through-program-equivalence.md)
- [Well-structured PDL with the fixed-point test](well-structured-pdl-with-fix.md)
- [Boxed iteration as a while loop](boxed-iteration-as-a-while-loop.md)
- [Recurring neon tiling of the quadrant is Σ¹₁-complete](recurring-neon-tiling-is-sigma-1-1-complete.md)
- [Validity in well-structured PDL with the fixed-point test is Π¹₁-hard](validity-with-fix-is-pi-1-1-hard.md)
- [Validity in strict deterministic PDL with intersection is Π¹₁-hard](sdipdl-validity-is-pi-1-1-hard.md)
- [Validity in PDL with program difference is Π¹₁-hard](pdl-with-program-difference-is-pi-1-1-hard.md)
- [Finite validity in well-structured PDL with the fixed-point test is not recursively enumerable](finite-validity-with-fix-is-not-re.md)

The proofs encode tiling problems, whose instances have the tiles $0, 1, \dots, k - 1$ and are coded by natural numbers through a computable injective map whose set of codes is decidable and whose decoding is computable. For such a set of tiles with a start tile and neon tiles, a formula with atomic programs for the four directions of a grid forces a grid of states: fix closes each square of the grid, boxed iterations are written with while loops, and one conjunct requires neon tiles at infinitely many diagonal positions. The formula is satisfiable exactly when the tiles have a tiling of the quadrant with the start tile at the origin and neon tiles at infinitely many diagonal positions, and then also with atomic programs that are injective partial functions. The result on finite models rests instead on the recursive inseparability of the tile sets with a periodic tiling of the plane from those with no tiling of the quadrant.

The source also reports, citing other work without proof (Section 1, pp. 1–2), that strict deterministic PDL, which has if-then-else and while-do in place of union and iteration, has a PSPACE-complete satisfiability problem, and that PDL with intersection has a decidable satisfiability problem when atomic programs need not be deterministic.

## Sources

R. Goldblatt and M. Jackson, "Well-structured program equivalence is highly undecidable", *ACM Transactions on Computational Logic* 13(3), Article 26, 2012, doi:[10.1145/2287718.2287726](https://doi.org/10.1145/2287718.2287726); read as [arXiv:1103.1433v1](https://arxiv.org/abs/1103.1433v1), whose page numbers are used: Section 1, pp. 1–2 (the cited results on deterministic and strict variants of PDL and the open question), Section 2, pp. 2–3 (program equivalence and the fixed-point test), Section 3, pp. 3–4 (Tiling Facts 1 and 2) and Section 4, pp. 4–7 (Theorem 4.1, Corollaries 4.2 and 4.3, and Theorem 4.4).
