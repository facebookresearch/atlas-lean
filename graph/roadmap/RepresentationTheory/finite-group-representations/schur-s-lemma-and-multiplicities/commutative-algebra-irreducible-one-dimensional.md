# Finite-dimensional irreducible representations of a commutative algebra over an algebraically closed field are one-dimensional

Let $k$ be an algebraically closed field and $A$ a $k$-algebra (a ring with a $k$-algebra
structure) whose multiplication is commutative. Let $V$ be a $k$-vector space that is also a left
$A$-module, compatibly with $k$: $(c a) v = c (a v)$ for all $c \in k$, $a \in A$ and $v \in V$.
If $V$ is finite-dimensional over $k$ and simple as an $A$-module ($V \neq 0$ and its only
$A$-submodules are $0$ and $V$), then $\dim_k V = 1$.

In the language of representations: every finite-dimensional irreducible representation of a
commutative algebra over an algebraically closed field is one-dimensional.

## Remarks

For representations of a commutative monoid, see
[Simple finite-dimensional representations of commutative monoids are one-dimensional](../representations-of-finite-abelian-groups/finrank-eq-one-of-is-mul-commutative.md).

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, <https://arxiv.org/abs/0901.0827v5>: Corollary 1.18, p. 9, under the standing assumption of §1.2 (p. 7) that $k$ is algebraically closed. Published as Student Mathematical Library 59, American Mathematical Society, 2011; numbering and pages here are those of the arXiv version. (not read; unverified)
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [one-dimensionality of simple modules over a commutative algebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/AlgebraRepresentation/Basic.lean#L38 "IsSimpleModule.finrank_eq_one_of_isMulCommutative").
