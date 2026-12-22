# A permutation character counts fixed points

Let a finite group $G$ act on a finite set $X$. In the complex permutation representation $\mathbb C[X]$, an element $g$ sends the basis vector $e_x$ to $e_{g\cdot x}$. Its character $\pi_X$ satisfies

$$
\pi_X(g)=\bigl|\{x\in X:g\cdot x=x\}\bigr|\qquad(g\in G).
$$

## Depends on

- [Action of a monoid or a group on a set](../../../permutation-groups/group-actions/group-action.md)
- [Action of a group on functions on a permutation set](../../../../RepresentationTheory/finite-group-representations/loewy-series-of-permutation-modules/perm-act.md)
- [Character of a representation](../../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Number of elements of a type, with ∞ for infinite types](../../../../SetTheory/finite-sets/group-order.md)

## Expansion

- Prove that in the standard basis $\{e_x : x \in X\}$ of $\mathbb{C}[X]$, the action of each $g \in G$ is represented by the permutation matrix $P_g$ whose $(x, x)$ diagonal entry is $1$ if $g \cdot x = x$ and $0$ otherwise (Webb, 2016, Section 4.3, Example 4.3.4, p. 56).
- Prove that the trace of a permutation matrix $P_\sigma$ on a finite index set $X$ equals the number of entries $1$ on its diagonal, namely $|\{x \in X : \sigma(x) = x\}|$ (Webb, 2016, Section 4.3, Example 4.3.4, p. 56).

## Sources

- P. J. Cameron, [*Notes on ordinary representation theory*](https://cameroncounts.wordpress.com/wp-content/uploads/2020/01/rep_thy.pdf), January 2020, §5, construction preceding Proposition 5.1, p. 7.
- P. Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), author’s text of 23 February 2016, §4.3, Example 4.3.4, p. 56.
- For the matrix trace used here: [`Matrix.trace_permutation`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Permutation.lean#L67 "Matrix.trace_permutation"), mathlib4 at the pinned revision.
