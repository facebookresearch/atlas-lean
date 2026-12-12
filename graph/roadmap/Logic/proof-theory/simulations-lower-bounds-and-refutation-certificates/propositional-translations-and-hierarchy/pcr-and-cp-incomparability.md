# Separations between Cutting Planes and algebraic proof systems

Cutting Planes refutes $\mathrm{PHP}^{n+1}_n$ in polynomial size where Polynomial Calculus requires linear degree $\Omega(n)$ (and exponential size on sparse graph $\mathrm{PHP}$), while Nullstellensatz degree over any field can be exponentially smaller than the logarithm of Cutting Planes proof length.

Compare the Cutting Planes proof system $\mathrm{CP}$ with Hilbert's Nullstellensatz and Polynomial Calculus with Resolution $\mathrm{PCR}(\mathbb{F})$ over any field $\mathbb{F}$.

**Theorem (Cook–Coullard–Turán; Razborov; Mikša–Nordström; Göös–Kamath–Robere–Sokolov).**

1. *Pigeonhole principle bounds:* Cutting Planes refutes $\mathrm{PHP}^{n+1}_n$ in polynomial size (Cook–Coullard–Turán 1987, Section 2; Buss 1999, Theorem 32), whereas every Polynomial Calculus refutation of $\mathrm{PHP}^{n+1}_n$ requires degree $\Omega(n)$ over any field $\mathbb{F}$ (Razborov 1998, Theorem 4.1), and over sparse graph functional pigeonhole formulas on bounded-degree expanders, $\mathrm{PCR}(\mathbb{F})$ requires exponential size (Mikša–Nordström 2015, Section 1).
2. *Nullstellensatz versus Cutting Planes (Göös–Kamath–Robere–Sokolov 2019, Section 4.2):* Over every field $\mathbb{F}$, there exist lifted unsatisfiable CNF formulas admitting $\mathbb{F}$-Nullstellensatz refutations of degree $O(\log n)$ while requiring Cutting Planes refutations of length $n^{\Omega(w)}$ (where $w$ is the resolution width of the unlifted formula), showing that $\mathbb{F}$-Nullstellensatz can be exponentially more powerful than the logarithm of Cutting Planes proof length.

## Depends on

- [Polynomial Calculus proof system](../../bounded-depth-frege-and-resk/linear-algebra-in-proof-complexity/polynomial-calculus-resolution.md)
- [Nullstellensatz proof system](../../algebraic-and-semialgebraic-proof-systems/nullstellensatz-proof-system.md)
- [Cutting planes equals facelike stabbing planes](../../resolution-tradeoffs-lifting-and-qbf/lifting-and-branch-and-cut/cutting-planes-equal-facelike-stabbing-planes.md)
- [Polynomial-time translation of proofs](../../../propositional-logic/propositional-proof-complexity/polynomial-time-translation-of-proofs.md)

## Proof depends on

- [Polynomial Calculus proof system](../../bounded-depth-frege-and-resk/linear-algebra-in-proof-complexity/polynomial-calculus-resolution.md)
- [Nullstellensatz proof system](../../algebraic-and-semialgebraic-proof-systems/nullstellensatz-proof-system.md)

## Sources

- W. Cook, C. R. Coullard, and G. Turán, "On the complexity of cutting-plane proofs", *Discrete Applied Mathematics* 18(1):25–38, 1987, [doi:10.1016/0166-218X(87)90039-4](https://doi.org/10.1016/0166-218X(87)90039-4) (Section 2: polynomial-size $\mathrm{CP}$ refutation of $\mathrm{PHP}^{n+1}_n$).
- S. R. Buss, "Propositional proof complexity: an introduction", in *Computational Logic*, NATO ASI Series F 165, Springer, 1999, pp. 127–178, author's copy [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf97/paper.pdf](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf97/paper.pdf) (Section 15.2, Theorem 32: polynomial-size Cutting Planes refutation of $\mathrm{PHP}_n$).
- A. A. Razborov, "Lower bounds for the polynomial calculus", *Computational Complexity* 7(4):291–324, 1998, [doi:10.1007/s000370050013](https://doi.org/10.1007/s000370050013) (Theorem 4.1: $\Omega(n)$ degree lower bound for $\mathrm{PC}$ on $\mathrm{PHP}$).
- M. Mikša and J. Nordström, "A generalized method for proving polynomial calculus degree lower bounds", in *CCC 2015*, LIPIcs 33, Schloss Dagstuhl, 2015, pp. 467–487, [doi:10.4230/LIPIcs.CCC.2015.467](https://doi.org/10.4230/LIPIcs.CCC.2015.467) (exponential $\mathrm{PCR}(\mathbb{F})$ size lower bound on sparse graph-restricted $\mathrm{PHP}$).
- M. Göös, P. Kamath, R. Robere, and D. Sokolov, "Adventures in monotone complexity and TFNP", in *ITCS 2019*, LIPIcs 124, Schloss Dagstuhl, 2019, pp. 38:1–38:19, [doi:10.4230/LIPIcs.ITCS.2019.38](https://doi.org/10.4230/LIPIcs.ITCS.2019.38) (Section 4.2, paragraph "Nullstellensatz vs. Cutting Planes": $\mathbb{F}$-Nullstellensatz degree $O(\log n)$ vs. Cutting Planes length $n^{\Omega(w)}$).
