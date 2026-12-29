# Σ⁰ₙ-Boolean algebras, their Σ⁰ₙ-ideals and effective density

Let $n\ge1$. A *$\Sigma^0_n$-Boolean algebra* is a structure $\mathcal B=(\mathbb N;\vee,\wedge,\overline{\,\cdot\,};\approx)$ such that the operations $\vee$, $\wedge$ and $\overline{\,\cdot\,}$ are computable, the relation $\approx$ is [$\Sigma^0_n$](../arithmetical-hierarchy/is-sigma.md) and is a congruence of $(\mathbb N;\vee,\wedge,\overline{\,\cdot\,})$, and the quotient of $(\mathbb N;\vee,\wedge,\overline{\,\cdot\,})$ by $\approx$ is a [Boolean algebra](../../../Order/lattices-boolean-algebras/boolean-and-heyting-algebras/boolean-algebra.md). Write $x\preceq y$ for $x\vee y\approx y$, so that $x\approx y$ exactly when $x\preceq y$ and $y\preceq x$; write $x\prec y$ for $x\preceq y$ and $y\not\preceq x$; and let $0_{\mathcal B}$ be a number in the class of the least element. Write $\emptyset^{(k)}$ for the $k$-fold [Turing jump](../turing-degrees-and-the-turing-jump/jump.md) of the empty set, with $\emptyset^{(0)}=\emptyset$. The algebra is called *effectively dense* when some total function $F$, computable relative to $\emptyset^{(n-1)}$ (that is, [Turing reducible](../turing-degrees-and-the-turing-jump/turing-reducible-pred.md) to it), satisfies $0_{\mathcal B}\prec F(x)\prec x$ for every $x\not\approx0_{\mathcal B}$.

An *ideal* of a Boolean algebra is a nonempty subset closed under joins and under passing to smaller elements. A set $J\subseteq\mathbb N$ is a *$\Sigma^0_n$-ideal* of $\mathcal B$ if $J$ is $\Sigma^0_n$ and $J=\{x:[x]_\approx\in I\}$ for some ideal $I$ of the quotient Boolean algebra. $I(\mathcal B)$ denotes the set of $\Sigma^0_n$-ideals of $\mathcal B$, ordered by inclusion.

## Remarks

The source's claims beyond the statement above. Kalmurzayev, Bazhenov and Iskakov note that $I(\mathcal B)$ is a distributive lattice with meet $J\cap K$ (Section 2); its join is $\{z:z\approx x\vee y\text{ for some }x\in J,\ y\in K\}$, as Nies gives it for c.e. ideals (p. 686).

## Depends on

- [Boolean algebra](../../../Order/lattices-boolean-algebras/boolean-and-heyting-algebras/boolean-algebra.md)
- [The arithmetical class $\Sigma_n$](../arithmetical-hierarchy/is-sigma.md)
- [Quotient set: the set of equivalence classes](../../../SetTheory/sets-functions-relations/quotient-set.md)
- [The Turing jump](../turing-degrees-and-the-turing-jump/jump.md)
- [Turing reducibility of predicates](../turing-degrees-and-the-turing-jump/turing-reducible-pred.md)

## Proof depends on

None.

## Sources

- B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, "Undecidability of the degree structure of primitive recursive $m$-reducibility", *Journal of Logic and Computation* 35(4), article exae074, 2025, doi:10.1093/logcom/exae074; read in arXiv:2311.15253v1, titled "A note on the degree structure of primitive recursive m-reducibility", <https://arxiv.org/abs/2311.15253v1>: Section 2, with Definition 2.1 and Notation 2.2.
- A. Nies, "Intervals of the lattice of computably enumerable sets and effective Boolean algebras", *Bulletin of the London Mathematical Society* 29(6), 683–692, 1997, doi:10.1112/S0024609397003548; read in the author's copy at <https://www.cs.auckland.ac.nz/~nies/papers_till_09/NiesIntervalsCEsets.pdf>: Section 2, pp. 685–686, for c.e. Boolean algebras (the case $n=1$, where the top element gets the index $1$ and $0\not\equiv1$), effective density (6), the c.e. ideals and their lattice (the join closed under the equivalence), and relativization to an oracle for larger $n$.
