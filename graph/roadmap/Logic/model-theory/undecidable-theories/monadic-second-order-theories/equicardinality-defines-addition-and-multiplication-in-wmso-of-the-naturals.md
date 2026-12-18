# Equicardinality defines addition and multiplication in WMSO of the naturals

Let $\mathcal F$ be the set of finite subsets of $\mathbb N$. Weak monadic second-order (WMSO) formulas over $(\mathbb N, <)$ and its expansions have first-order variables ranging over $\mathbb N$ and set variables ranging over $\mathcal F$; a relation $R \subseteq \mathbb N^m \times \mathcal F^n$ is *definable* in a structure if some WMSO formula defines it there. Let $\mathrm{EqCard}(X, Y)$ be the relation $|X| = |Y|$ on $\mathcal F$. Then the graphs of addition and multiplication on $\mathbb N$ are definable in $(\mathbb N, <, \mathrm{EqCard})$, and the WMSO theory of $(\mathbb N, <, \mathrm{EqCard})$ is [undecidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

- Prove that $z = x + y$ if and only if $x \le z$ and $|(x, z]| = |[0, y)|$ (stated without proof in Bès, 2013, arXiv:1310.8182v2, proof of Proposition 3.1).
- Prove that for $x, y, z \ge 1$, $z = xy$ if and only if some finite $A \subseteq [0, z]$ containing $0$ and $z$ has $|A| = |[0, x]|$ and $|[a_1, a_2)| = |[0, y)|$ for all consecutive elements $a_1 < a_2$ of $A$ (stated without proof in Bès, 2013, arXiv:1310.8182v2, proof of Proposition 3.1).
- Find a source for the case of a zero factor, $z = xy$ with $x = 0$ or $y = 0$.
- Find a source for the undecidability of the first-order theory of $(\mathbb N, +, \times)$, which the proof of Proposition 3.1 applies as known.

## Sources

- Alexis Bès, "Expansions of MSO by cardinality relations", *Logical Methods in Computer Science* 9(4):18, 2013, doi:10.2168/LMCS-9(4:18)2013; read as arXiv:1310.8182v2, <https://arxiv.org/abs/1310.8182v2>: Proposition 3.1 and its proof.
