# Matrix-exponential equations

Given real algebraic square matrices $A_1,\ldots,A_k,C$, can nonnegative real times $t_1,\ldots,t_k$ make the ordered product $\exp(A_1t_1)\cdots\exp(A_kt_k)$ equal to $C$? The problem is decidable when the $A_i$ pairwise commute, but undecidable in general.

- [The matrix-exponential problem](the-matrix-exponential-problem.md)
- [Undecidability of ordered matrix-exponential equations](undecidability-of-ordered-matrix-exponential-equations.md)

## How the reduction works

A rotation selects times in a prescribed coset of $\pi\beta\mathbb Z$; upper unitriangular blocks express linear equations and products of times. Block diagonals impose these conditions on the same ordered product. This lets nonnegative real times represent the nonnegative integer zeros of a polynomial.

- [Arithmetic constraints on exponential times](arithmetic-constraints-on-times.md)
- [The matrix-exponential problem with constraints](constrained-matrix-exponential-problem.md)
- [Combining two matrix-exponential equations by blocks](block-conjunction.md)
- [Eliminating periodic constraints by rotations](eliminate-periodic-constraints.md)
- [The five-factor multiplication block](five-factor-multiplication-block.md)
- [Eliminating multiplication constraints on times](eliminate-multiplication-constraints.md)
- [Eliminating linear constraints by shears](eliminate-linear-constraints.md)
- [Eliminating all three classes of time constraints](eliminate-all-time-constraints.md)
- [Expressing polynomial constraints on nonnegative times](expressing-polynomial-constraints.md)
- [Encoding a Diophantine zero by exponential times](encoding-diophantine-zeros.md)

## A different membership problem

In the semigroup variant, the factors $\exp(A_i t)$ with $t\ge0$ can occur in any order and be repeated. The question is whether $C$ belongs to the semigroup they generate. The conference paper announces undecidability of this variant without proof (Definition 10 and Theorem 16); this is distinct from its proof for one prescribed order.

## Sources

- Joël Ouaknine, Amaury Pouly, João Sousa-Pinto and James Worrell, [*Solvability of Matrix-Exponential Equations*](https://doi.org/10.1145/2933575.2934538), LICS 2016, pp. 798–806; [arXiv:1601.05002v2](https://arxiv.org/abs/1601.05002v2), §§4–6, especially §5.1, Definitions 8–9 and Propositions 2–6, §5.2, Theorem 15, and §6, Definition 10 and Theorem 16.
