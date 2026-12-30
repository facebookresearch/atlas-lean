# Monomial basis of the Weyl algebra

Let $U$ be a finite-dimensional complex vector space with linear coordinates $x_1, \dots, x_d$, and let
$\partial_1, \dots, \partial_d$ be the partial derivatives in these coordinates. The monomials

$$
x^\alpha \partial^\beta = x_1^{\alpha_1} \cdots x_d^{\alpha_d} \, \partial_1^{\beta_1} \cdots \partial_d^{\beta_d},
\qquad \alpha, \beta \in \mathbb{N}^d,
$$

form a basis of the Weyl algebra $\mathcal{W}(U)$ as a complex vector space. Equivalently, every element of
$\mathcal{W}(U)$ is $\sum_\beta p_\beta \, \partial^\beta$ for exactly one family $(p_\beta)$ of polynomial functions on $U$,
indexed by $\beta \in \mathbb{N}^d$, with $p_\beta = 0$ for all but finitely many $\beta$.

## Depends on

- [Weyl algebra of polynomial differential operators](../../../../Algebra/associative-algebras/weyl-algebra.md)

## Proof depends on

Its proof uses the input listed under Expansion.

## Expansion

A good expansion links a page stating the values of the derivatives on monomials: for $\beta, \gamma \in \mathbb{N}^d$,
$\partial^\beta x^\gamma = \frac{\gamma!}{(\gamma - \beta)!} \, x^{\gamma - \beta}$ when $\beta_i \le \gamma_i$ for every $i$,
and $\partial^\beta x^\gamma = 0$ otherwise, where $\gamma! = \gamma_1! \cdots \gamma_d!$.

## Sources

The main result is derived here. The definition of $\mathcal{W}(U)$ and its credits are on the page of the
[Weyl algebra](../../../../Algebra/associative-algebras/weyl-algebra.md).
