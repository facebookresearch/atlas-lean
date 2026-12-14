# Lachlan's non-diamond theorem

No minimal pair of computably enumerable degrees, both nonzero, joins to the degree of the halting problem, so the four-element diamond lattice does not embed in the c.e. degrees preserving both bottom and top.

**Theorem (Lachlan, 1966).** Turing degrees are the $\equiv_T$-classes, ordered by $\le_T$, with least element $\mathbf{0}$ (the computable sets), join $\mathbf{a} \vee \mathbf{b}$ the degree of $A \oplus B = \{2n : n \in A\} \cup \{2n+1 : n \in B\}$, and $\mathbf{0}'$ the degree of the halting set $K$; a degree is c.e. if it contains a c.e. set. If $\mathbf{a}$ and $\mathbf{b}$ are c.e. degrees with $\mathbf{0} < \mathbf{a}$, $\mathbf{0} < \mathbf{b}$ and $\mathbf{a} \wedge \mathbf{b} = \mathbf{0}$ (every degree below both is $\mathbf{0}$, so that $\mathbf{a}, \mathbf{b}$ form a minimal pair), then $\mathbf{a} \vee \mathbf{b} < \mathbf{0}'$. In fact the proof gives the stronger form: if $\mathbf{a}, \mathbf{b}$ are nonzero c.e. degrees with $\mathbf{a} \vee \mathbf{b} = \mathbf{0}'$, then there is a c.e. degree $\mathbf{c}$ with $\mathbf{0} < \mathbf{c} \le \mathbf{a}$ and $\mathbf{c} \le \mathbf{b}$. The nonzero hypotheses are necessary: $\mathbf{a} = \mathbf{0}$ and $\mathbf{b} = \mathbf{0}'$ have meet $\mathbf{0}$ and join $\mathbf{0}'$.

## Expansion

Suppose $A$ and $B$ are c.e. with $A \oplus B \equiv_T K$ and both noncomputable (the case excluded by the hypotheses $\mathbf{0} < \mathbf{a}, \mathbf{b}$). Using a reduction $\Gamma$ with $K = \Gamma^{A \oplus B}$, one builds a noncomputable c.e. set $C$ that is computable both from $A$ and from $B$, which contradicts $\mathbf{a} \wedge \mathbf{b} = \mathbf{0}$: whenever $K$ changes, the computation $\Gamma^{A \oplus B}$ must change, so $A$ or $B$ changes below its use, and the construction exploits that each enumeration into $K$ can be made to force changes alternately on both sides.

The diagonalization uses a priority argument in which elements are enumerated into a set built by the construction (hence into $K$), and the resulting forced changes in $A$ and $B$ are used to code a noncomputable set into both.

Key unstated prerequisites needed before this node is ready for formalization:

- The halting set $K$ is many-one complete for c.e. sets
- The use principle for Turing functionals
- Priority constructions with enumeration into an auxiliary c.e. set whose index is fixed in advance by the recursion theorem, so that enumerations into it force changes of $A \oplus B$ below the use of $\Gamma$
- Permitting: a c.e. set built so that an element enters only when both $A$ and $B$ change below the relevant use is computable from each of $A$ and $B$

## Depends on

- [The Friedberg–Muchnik theorem](../friedberg-muchnik.md)
- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)
- [Halting set](../turing-reducibility/halting-set.md)

## Proof depends on

- [The Friedberg–Muchnik theorem](../friedberg-muchnik.md)
- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)
- [Halting set](../turing-reducibility/halting-set.md)

## Sources

- A. H. Lachlan, "Lower bounds for pairs of recursively enumerable degrees", *Proceedings of the London Mathematical Society* (3) 16 (1966), 537–569, [https://doi.org/10.1112/plms/s3-16.1.537](https://doi.org/10.1112/plms/s3-16.1.537) (the non-diamond theorem).
