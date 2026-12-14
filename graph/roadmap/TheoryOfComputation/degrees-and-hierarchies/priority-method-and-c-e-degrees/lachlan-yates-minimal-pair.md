# Lachlan–Yates minimal pair theorem

There are two noncomputable computably enumerable degrees whose only common lower bound is the degree of the computable sets.

**Theorem (Lachlan, 1966; Yates, 1966).** Turing degrees are the $\equiv_T$-classes, ordered by $\le_T$, with least element $\mathbf{0}$ (the computable sets), join $\mathbf{a} \vee \mathbf{b}$ the degree of $A \oplus B = \{2n : n \in A\} \cup \{2n+1 : n \in B\}$, and $\mathbf{0}'$ the degree of the halting set $K$; a degree is c.e. if it contains a c.e. set. There are c.e. degrees $\mathbf{a}, \mathbf{b} > \mathbf{0}$ such that for every Turing degree $\mathbf{c}$, if $\mathbf{c} \le \mathbf{a}$ and $\mathbf{c} \le \mathbf{b}$ then $\mathbf{c} = \mathbf{0}$; that is, $\mathbf{a} \wedge \mathbf{b} = \mathbf{0}$ (a minimal pair).

## Expansion

One builds c.e. sets $A$ and $B$ meeting noncomputability requirements $A \ne \overline{W_e}$, $B \ne \overline{W_e}$ and, for each pair $i, j$, the minimal-pair requirement: if $\Phi_i^{A} = \Phi_j^{B} = f$ is total then $f$ is computable. The latter is met by the minimal-pair strategy on a priority tree: whenever the length of agreement between $\Phi_i^A$ and $\Phi_j^B$ expands, at most one of $A$, $B$ may change below the relevant uses before the next expansion, so every computation is preserved on one side and $f(x)$ equals the first value seen at an expansionary stage.

This is an infinite-injury argument organized on a tree of strategies; the true path exists and every requirement on it is satisfied. The same conclusion is the instance of Thomason's embedding of finite distributive lattices into the c.e. degrees for the four-element Boolean algebra; that later theorem uses the present minimal-pair strategy as its basic module, so this node is its historical and methodological base case rather than independent coverage of a stronger result.

Key unstated prerequisites needed before this node is ready for formalization:

- The use principle for oracle computations
- Lengths of agreement and expansionary stages
- Priority trees and the true path for infinite-injury constructions

## Depends on

- [The Friedberg–Muchnik theorem](../friedberg-muchnik.md)
- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)

## Proof depends on

- [The Friedberg–Muchnik theorem](../friedberg-muchnik.md)
- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)

## Sources

- A. H. Lachlan, "Lower bounds for pairs of recursively enumerable degrees", *Proceedings of the London Mathematical Society* (3) 16 (1966), 537–569, [https://doi.org/10.1112/plms/s3-16.1.537](https://doi.org/10.1112/plms/s3-16.1.537) (minimal pair theorem).
- C. E. M. Yates, "A minimal pair of recursively enumerable degrees", *Journal of Symbolic Logic* 31 (1966), 159–168, [https://doi.org/10.2307/2269807](https://doi.org/10.2307/2269807) (main theorem).
