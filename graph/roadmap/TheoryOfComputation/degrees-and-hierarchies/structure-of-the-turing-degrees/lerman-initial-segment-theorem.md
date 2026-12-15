# Lerman's initial segment theorem for finite lattices

Every finite lattice is isomorphic to an initial segment of the Turing degrees.

**Theorem (Lerman, 1971).** Turing degrees are the $\equiv_T$-classes, ordered by $\le_T$, with least element $\mathbf{0}$ (the computable sets), join $\mathbf{a} \vee \mathbf{b}$ the degree of $A \oplus B = \{2n : n \in A\} \cup \{2n+1 : n \in B\}$, and $\mathbf{0}'$ the degree of the halting set $K$; a degree is c.e. if it contains a c.e. set. For every finite lattice $L$ there is a degree $\mathbf{a}$ such that the set $\{\mathbf{d} : \mathbf{d} \le \mathbf{a}\}$, ordered by $\le$, is isomorphic to $L$.

## Expansion

Represent $L$ by a finite lattice table, a uniformly computable family of equivalence relations on a finite set with suitable homogeneity properties (Lerman's sequential representations). Build a set $A$ as a path through a sequence of computable trees whose nodes are labelled by elements of the representing set, using splitting trees for each congruence so that for every functional $\Phi_e$, either $\Phi_e^A$ is partial or computable, or $\Phi_e^A \equiv_T$ the join of the coordinates of $A$ modulo one of the congruences. The degrees below $\mathbf{a}$ are then exactly the degrees of these quotients, ordered as in $L$.

Key unstated prerequisites needed before this node is ready for formalization:

- Lattice tables and sequential representations of finite lattices
- Uniform splitting trees generalizing Spector's minimal degree method
- Homogeneity properties ensuring the initial segment is exactly $L$

## Depends on

- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)
- [Turing reducibility of predicates](../turing-degrees-and-the-turing-jump/turing-reducible-pred.md)

## Proof depends on

- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)
- [Turing reducibility of predicates](../turing-degrees-and-the-turing-jump/turing-reducible-pred.md)

## Sources

- M. Lerman, "Initial segments of the degrees of unsolvability", *Annals of Mathematics* (2) 93 (1971), 365–389, [https://doi.org/10.2307/1970779](https://doi.org/10.2307/1970779) (main theorem).
