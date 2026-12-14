# Polynomial interpretation

Let $\Sigma$ be a [ranked signature](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md) with set of function symbols $\Omega$. A *polynomial interpretation* of $\Sigma$ interprets the function symbols over the universe $U = \{ n \in \mathbb N \mid n \ge 1 \}$ by assigning to each $f \in \Omega$ of arity $n$ a polynomial $P_f(X_1, \dots, X_n) \in \mathbb N[X_1, \dots, X_n]$ with natural-number coefficients and setting $f_{\mathcal A}(a_1, \dots, a_n) = P_f(a_1, \dots, a_n)$ for $a_i \in U$, subject to:

- if $n = 0$, then $P_f$ is a constant $\ge 1$;
- if $n \ge 1$, then every $X_i$ occurs in some monomial of $P_f$ with exponent at least $1$ and nonzero coefficient.

Associate an indeterminate $X_x$ to each variable $x$. Extend the interpretation recursively: $P_x=X_x$ and

$$P_{f(t_1,\ldots,t_n)}=P_f(P_{t_1},\ldots,P_{t_n}).$$

Write the polynomials of two terms in the indeterminates corresponding to the union of their variable sets. Then $P_s>P_t$ means that $P_s(\alpha)>P_t(\alpha)$ for **every** assignment $\alpha$ of positive integers to those indeterminates. For ground terms this compares their constant values.

## Remarks

On this positive carrier, a nonzero monomial with positive exponent of $X_i$ strictly increases if just its $i$-th argument increases. All other monomials are nondecreasing. This gives strict monotonicity in every argument and shows why nonnegative coefficients alone are not enough. For $P_b=3$, $P_f(X)=X^2$, and $P_g(X,Y,Z)=X+YZ$, the term $g(f(b),f(x),y)$ gives $9+X^2Y$. The [reduction-order theorem for monotone interpretations](../monotone-interpretations-give-reduction-orderings.md) is a separate claim.

## Expansion

Statement prerequisites:

- [Terms and the arities of their function symbols](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md)

Proof prerequisites:

None. This page defines the interpretation.

## Sources

- U. Waldmann, [*Automated Reasoning*](https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf), winter semester 2019/20, §4.5, pp. 116–117: the positive-integer carrier, closure and monotonicity requirements, extension to terms, pointwise strict comparison on all positive assignments, and the displayed example.
