# Separations between Cutting Planes and algebraic proof systems

Cutting Planes refutes the standard CNF encoding of the functional pigeonhole principle in polynomial size where Polynomial Calculus and $\mathrm{PCR}(\mathbb{F})$ require exponential size, while Nullstellensatz degree over any field can be exponentially smaller than the logarithm of Cutting Planes proof length.

Compare the Cutting Planes proof system $\mathrm{CP}$ with Hilbert's Nullstellensatz and Polynomial Calculus / Polynomial Calculus with Resolution ($\mathrm{PC}$ and $\mathrm{PCR}(\mathbb{F})$) over any field $\mathbb{F}$.

**Theorem (Cook–Coullard–Turán; Mikša–Nordström; Göös–Kamath–Robere–Sokolov).**

1. *Functional pigeonhole principle separation (Cook–Coullard–Turán 1987, Section 2; Buss 1999, Theorem 32; Mikša–Nordström 2015, Section 1 and Theorems 4.9–4.10):* Cutting Planes refutes the standard CNF encoding of $\mathrm{PHP}^{n+1}_n$ (and hence of $\mathrm{FPHP}^{n+1}_n$) in polynomial size, whereas over every field $\mathbb{F}$, every $\mathrm{PC}$ or $\mathrm{PCR}(\mathbb{F})$ refutation of the standard CNF encoding of $\mathrm{FPHP}^{n+1}_n$ requires size $\exp(\Omega(n))$ (see [Functional pigeonhole principle formulas are hard for polynomial calculus](../../algebraic-and-semialgebraic-proof-systems/polynomial-calculus-lower-bounds/functional-pigeonhole-principle-pc-lower-bound.md)).
2. *Nullstellensatz versus Cutting Planes (Göös–Kamath–Robere–Sokolov 2019, Sections 4.1–4.2, pp. 38:11–38:12):* Fix any field $\mathbb{F}$. Let $G = (V, E)$ be an $n$-vertex constant-degree regular expander graph (for sufficiently large constant degree $k$) and let $F = F_{G,\mathbb{F}}$ be the unsatisfiable $\mathbb{F}$-linear flow system over $\{z_e : e \in E\}$ whose natural booleanized $k$-CNF encoding $F_{\mathrm{bool}}$ has resolution width $w = \Omega(n)$ and constant-degree $\mathbb{F}$-Nullstellensatz refutations. Composing $F_{\mathrm{bool}}$ with the indexing gadget $\mathrm{Ind}^n_m$ ($m = n^{O(1)}$) yields an $n^{O(1)}$-variate constant-arity Boolean CSP (CNF) family $F' = F_{\mathrm{bool}} \circ \mathrm{Ind}^n_m$ admitting $\mathbb{F}$-Nullstellensatz refutations of degree $O(\log n)$ while requiring Cutting Planes refutations of length $n^{\Omega(w)} = 2^{\Omega(n \log n)}$, witnessing that $\mathbb{F}$-Nullstellensatz degree can be exponentially smaller than the logarithm of Cutting Planes refutation length.

## Depends on

- [Polynomial calculus](../../algebraic-and-semialgebraic-proof-systems/polynomial-calculus.md)
- [Functional pigeonhole principle formulas are hard for polynomial calculus](../../algebraic-and-semialgebraic-proof-systems/polynomial-calculus-lower-bounds/functional-pigeonhole-principle-pc-lower-bound.md)
- [Nullstellensatz proof system](../../algebraic-and-semialgebraic-proof-systems/nullstellensatz-proof-system.md)
- [Cutting planes equals facelike stabbing planes](../../resolution-tradeoffs-lifting-and-qbf/lifting-and-branch-and-cut/cutting-planes-equal-facelike-stabbing-planes.md)
- [Polynomial-time translation of proofs](../../../../propositional-logic/propositional-proof-complexity/polynomial-time-translation-of-proofs.md)

## Proof depends on

- [Polynomial calculus](../../algebraic-and-semialgebraic-proof-systems/polynomial-calculus.md)
- [Functional pigeonhole principle formulas are hard for polynomial calculus](../../algebraic-and-semialgebraic-proof-systems/polynomial-calculus-lower-bounds/functional-pigeonhole-principle-pc-lower-bound.md)
- [Nullstellensatz proof system](../../algebraic-and-semialgebraic-proof-systems/nullstellensatz-proof-system.md)

## Sources

- W. Cook, C. R. Coullard, and G. Turán, "On the complexity of cutting-plane proofs", *Discrete Applied Mathematics* 18(1):25–38, 1987, [doi:10.1016/0166-218X(87)90039-4](https://doi.org/10.1016/0166-218X(87)90039-4) (Section 2: polynomial-size $\mathrm{CP}$ refutation of $\mathrm{PHP}^{n+1}_n$).
- S. R. Buss, "Propositional proof complexity: an introduction", in *Computational Logic*, NATO ASI Series F 165, Springer, 1999, pp. 127–178, author's copy [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf97/paper.pdf](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf97/paper.pdf) (Section 15.2, Theorem 32: polynomial-size Cutting Planes refutation of $\mathrm{PHP}_n$).
- M. Mikša and J. Nordström, "A generalized method for proving polynomial calculus degree lower bounds", in *CCC 2015*, LIPIcs 33, Schloss Dagstuhl, 2015, pp. 467–487, [doi:10.4230/LIPIcs.CCC.2015.467](https://doi.org/10.4230/LIPIcs.CCC.2015.467) (Section 1 and Theorems 4.9–4.10: exponential $\mathrm{PC}$ and $\mathrm{PCR}(\mathbb{F})$ size lower bound on the standard CNF encoding of $\mathrm{FPHP}^{n+1}_n$ and boundary-expander $\mathrm{FPHP}_G$).
- M. Göös, P. Kamath, R. Robere, and D. Sokolov, "Adventures in monotone complexity and TFNP", in *ITCS 2019*, LIPIcs 124, Schloss Dagstuhl, 2019, pp. 38:1–38:19, [doi:10.4230/LIPIcs.ITCS.2019.38](https://doi.org/10.4230/LIPIcs.ITCS.2019.38) (Sections 4.1–4.2, pp. 38:11–38:12, *Nullstellensatz vs. Cutting Planes*: $w = \Omega(n)$ resolution width for $F_{\mathrm{bool}}$, $\mathbb{F}$-Nullstellensatz degree $O(\log n)$ vs. Cutting Planes length $n^{\Omega(w)}$ for $F_{\mathrm{bool}} \circ \mathrm{Ind}^n_m$).
