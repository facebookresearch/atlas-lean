# A permutation character counts fixed points

Let a finite group $G$ act on a finite set $X$. In the complex permutation representation $\mathbb C[X]$, an element $g$ sends the basis vector $e_x$ to $e_{g\cdot x}$. Its character $\pi_X$ satisfies

$$
\pi_X(g)=\bigl|\{x\in X:g\cdot x=x\}\bigr|\qquad(g\in G).
$$

## Depends on

- [Action of a monoid or a group on a set](../../../permutation-groups/group-actions/group-action.md)
- [Action of a group on functions on a permutation set](../../../../RepresentationTheory/finite-group-representations/loewy-series-of-permutation-modules/perm-act.md)
- [Character of a representation](../../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md)
- [Basis of a vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md)
- [Number of elements of a type, with ∞ for infinite types](../../../../SetTheory/finite-sets/group-order.md)

## Expansion

Prerequisite to attach: the trace of a permutation matrix in terms of the fixed points of its permutation (Webb, Example 4.3.4).

## Sources

- P. J. Cameron, [*Notes on ordinary representation theory*](https://cameroncounts.wordpress.com/wp-content/uploads/2020/01/rep_thy.pdf), January 2020, §5, construction preceding Proposition 5.1, p. 7.
- P. Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), author’s text of 23 February 2016, §4.3, Example 4.3.4, p. 56.
- For the matrix trace used here: [`Matrix.trace_permutation`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Permutation.lean#L67 "Matrix.trace_permutation"), mathlib4 at the pinned revision.
