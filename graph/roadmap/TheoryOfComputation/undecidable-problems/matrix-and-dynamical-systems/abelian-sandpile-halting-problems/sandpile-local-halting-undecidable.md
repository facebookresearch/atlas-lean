# Local halting of periodic-plus-finite sandpiles on ℤ³ is undecidable

No algorithm decides, given a periodic configuration of chips on $\mathbb{Z}^3$ with finitely many chips added, whether the vertex at the origin topples infinitely often in the abelian sandpile process.

**Theorem.** The *p+f local halting problem* for [periodic-plus-finite abelian sandpiles on ℤ³](periodic-plus-finite-abelian-sandpiles-on-z3.md), which asks for a given p+f sandpile whether $N(0) = \infty$, is undecidable (Theorem 4 of the source).

## Depends on

- [Periodic-plus-finite abelian sandpiles on ℤ³](periodic-plus-finite-abelian-sandpiles-on-z3.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting of single-tape Turing machines is undecidable](../../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [A sandpile on ℤ³ that simulates a Turing machine over a bomb background](bomb-background-turing-machine-sandpile.md)
- [Bomb lemma for sandpiles on ℤ³](sandpile-bomb-lemma.md)
- [An odometer that is everywhere at least one is infinite](everywhere-toppling-odometer-is-infinite.md)

## Proof sketch

Given a machine and a tape, build the sandpile of the [bomb-background construction](bomb-background-turing-machine-sandpile.md). If the machine never halts, the origin never topples. If it halts, the origin topples, the [bomb lemma](sandpile-bomb-lemma.md) makes every vertex topple at least once, and then [every vertex topples infinitely often](everywhere-toppling-odometer-is-infinite.md). So the origin topples infinitely often exactly when the machine halts, which reduces the halting problem to p+f local halting.

## Remarks

The source's claims beyond the statement above. After Theorem 4 the source writes: "A Turing machine can directly simulate the sandpile, and halt if the origin topples or if the sandpile globally halts, so p+f vertex and global halting problems are reducible to the halting problem for Turing machines." It then asks: "Is p+f local halting reducible to the halting problem for Turing machines? A priori, we only know that it's reducible to $\Pi^0_2$ in the arithmetical hierarchy" (the open problem after Theorem 4).

## Sources

- H. Cairns, "Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three", *SIAM Journal on Discrete Mathematics* 32(4):2636–2666, 2018, doi:[10.1137/16M1091964](https://doi.org/10.1137/16M1091964); numbering of arXiv:1508.00161v2: Theorem 4 (p+f local halting) with its proof, Lemma 5 (the bomb lemma), Lemma 10 of Appendix A.3 and the open problem after Theorem 4.
