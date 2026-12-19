# Satisfiability of an equation in finite-dimensional Hilbert space ortholattices is undecidable

No algorithm decides, for a term in five variables in the language of ortholattices, whether it takes the value 1 for some assignment in the lattice of subspaces of some nonzero finite-dimensional real, complex or quaternionic Hilbert space.

**Setting (Herrmann, Tsukamoto and Ziegler).** An *ortholattice* is a bounded lattice with an order-reversing involution $x \mapsto x^\perp$ such that $x \vee x^\perp = 1$ and $x \wedge x^\perp = 0$. If $V$ is a finite-dimensional vector space over a division ring $F$ with involution, with an anisotropic hermitian form $\Phi$, then $U \mapsto U^\perp = \{v \in V : \Phi(v, u) = 0 \text{ for all } u \in U\}$ turns the [subspace lattice](../../../Algebra/modules/submodule.md) $\mathrm L(V)$ into an ortholattice $\mathrm L^\perp(V)$.

**Theorem (Herrmann, Tsukamoto and Ziegler).** Let $\mathcal V$ be a class of such spaces whose underlying vector spaces consist of finite-dimensional spaces over division rings finite-dimensional over their centers and contain, for every $0 < d < \aleph_0$, a space of dimension $4d$ whose characteristic does not divide $d + 1$. There is no algorithm that, given a $5$-variable term $t(\bar x)$ in the language of ortholattices, decides whether $\exists \bar x\, t(\bar x) = 1$ holds in $\mathrm L^\perp(V)$ for some $V \in \mathcal V$ with $\dim V > 0$ (Corollary 25 of the source).

The result applies separately to the class of all finite-dimensional Hilbert spaces over each of $\mathbb R$, $\mathbb C$ and the quaternions, not to a Hilbert space of one fixed dimension. This answers negatively the question of deciding "quantum satisfiability in indefinite (yet finite) dimension". For these Hilbert-space classes, in contrast, deciding whether $\exists \bar x\, t(\bar x) > 0$ holds in some $\mathrm L^\perp(V)$ ("weak satisfiability") is decidable, as the source notes, citing J. Harding, *Decidability of the equational theory of the continuous geometry* $CG(\mathbb F)$, J. Philosophical Logic 42 (2013), 461–465.

## Proof sketch

By Corollaries 9 and 24, consistency for conjunctions in at most five variables is undecidable for the bounded subspace lattices of the indicated class. Each such conjunction is also an input in the ortholattice language. Its truth under a tuple of subspaces is unchanged by adding orthocomplementation. Since the constants $0$ and $1$ already belong to the bounded-lattice language, a satisfying assignment is nontrivial precisely when the ambient lattice is nontrivial, which here is equivalent to $\dim V>0$. Thus only positive-dimensional spaces count as witnesses. Fact 26 compiles the same conjunction into one equation $t=1$ without introducing variables, preserving its satisfying assignments. A decision algorithm for the latter would decide the bounded-lattice consistency problem.

## Depends on

- [Modular lattice](../modular-lattice.md)
- [Submodule](../../../Algebra/modules/submodule.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

- [In modular ortholattices a conjunction of equations is equivalent to one equation t = 1](conjunctions-of-equations-in-modular-ortholattices-reduce-to-one-equation.md)

## Proof depends on

- [The consistency problem for modular lattices is unsolvable](consistency-problem-for-modular-lattices.md)

## Sources

- Christian Herrmann, Yasuyuki Tsukamoto and Martin Ziegler, "On the consistency problem for modular lattices and related structures", *International Journal of Algebra and Computation* 26(8), 2016, pp. 1573–1595, doi:[10.1142/S0218196716500697](https://doi.org/10.1142/S0218196716500697); read as arXiv:1607.03315v1, <https://arxiv.org/abs/1607.03315v1>, whose numbering is used: Section 8 ("Complemented modular lattices"), Corollaries 24–25 and Fact 26, with condition (III), Theorem 8 and Corollary 9 in §4.
