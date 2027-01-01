# Canny: the existential theory of the reals is in PSPACE

The existential theory of the reals, which asks whether a Boolean combination of polynomial equations and inequalities with integer coefficients has a real solution, is decidable in polynomial space.

**Theorem (Canny, 1988).** There is an algorithm that, given a Boolean combination of polynomial equations and strict and non-strict inequalities $p_j(x_1, \dots, x_n) \bowtie 0$ with $p_j \in \mathbb Z[x_1, \dots, x_n]$ and coefficients written in binary, decides whether it has a solution in $\mathbb R^n$ using space polynomial in the input length. Consequently the existential first-order theory of the field of real numbers is in $\mathrm{PSPACE}$.

## Expansion

Solvability is reduced to deciding whether a single polynomial, obtained by a sum-of-squares combination with perturbation, has a real zero on a bounded region. Canny uses the generalized characteristic polynomial and the $u$-resultant to compute the isolated points of a perturbed algebraic set as roots of univariate polynomials, and determines signs at these points by Sturm sequences; all determinants are evaluated by parallel algorithms of polylogarithmic depth, which yields polynomial space. Decision bounds for sentences with several quantifier alternations are a different result and are not claimed here.

Key unstated prerequisites needed before this node is ready for formalization:

- Generalized characteristic polynomials and the $u$-resultant
- Sturm sequences for sign determination at real algebraic points
- Polynomial space from parallel determinant computation

## Depends on

- [Quantifier elimination over the reals](../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/qe.md)

## Proof depends on

None.

## Sources

- J. Canny, "Some algebraic and geometric computations in PSPACE", in *Proceedings of the 20th Annual ACM Symposium on Theory of Computing* (1988), 460–469, [doi:10.1145/62212.62257](https://doi.org/10.1145/62212.62257) (main theorem on the existential theory of the reals).
