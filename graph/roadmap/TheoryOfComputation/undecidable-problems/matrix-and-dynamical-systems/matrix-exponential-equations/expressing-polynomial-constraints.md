# Expressing polynomial constraints on nonnegative times

Given a polynomial $P\in\mathbb Z[X_1,\ldots,X_n]$, one can compute a finite system of linear and multiplication constraints in $t_1,\ldots,t_n,t$ and auxiliary nonnegative real variables. For each choice of nonnegative real $t_1,\ldots,t_n,t$, the system admits auxiliary values if and only if $P(t_1,\ldots,t_n)=t$.

## Example

In Example 1 of the source the extra conditions are $t_1^2-1=t_2$ and $t_2\ne0$. With all times nonnegative these are expressed by the following equations with three auxiliary times:

$$
t_1t_1=t_3,\qquad t_3-1=t_2,\qquad t_2t_4=t_5,\qquad t_5=1.
$$

The auxiliary coefficient matrices in the original product $\exp(A_1t_1)\exp(A_2t_2)=C$ are zero, so they do not change that equation.

## Depends on

- [Arithmetic constraints on exponential times](arithmetic-constraints-on-times.md)

## Proof depends on

None.

## Sources

- Joël Ouaknine, Amaury Pouly, João Sousa-Pinto and James Worrell, [*Solvability of Matrix-Exponential Equations*](https://doi.org/10.1145/2933575.2934538), LICS 2016, pp. 798–806; [arXiv:1601.05002v2](https://arxiv.org/abs/1601.05002v2), §5.1, second observation after Definition 9 and Example 1; §5.2, construction of the finite constraint set for a polynomial in the proof of Theorem 15.
