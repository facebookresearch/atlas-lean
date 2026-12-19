# Polynomial-time Turing (Cook) reduction

A [decision problem](../../../complexity-classes/the-classes-p-np-and-conp/decision-problem.md) $L$ on bitstrings is *polynomial-time Turing reducible* (Cook reducible) to a decision problem $K$, written $L \le_T^p K$, when $L$ belongs to the class [$\mathsf{P}^K$ of polynomial time with oracle $K$](../../../complexity-classes/time-and-space-complexity-classes/pwith-oracle.md): there are polynomials $p$ and $q$ with natural-number coefficients and polynomial-time functions $\mathrm{next}$ and $\mathrm{final}$ such that, for every bitstring $x$, $L(x)$ is true exactly when the following oracle computation outputs true on $x$. Starting from the empty history $h$, it runs $p(|x|)$ rounds; in each round it computes the query $y = \mathrm{next}(x, h)$ from $x$ and the history $h$ of queries and answers so far, and if $|y| \le q(|x|)$ it appends $(y, K(y))$ to $h$, while otherwise it skips all remaining rounds. Finally it outputs $\mathrm{final}(x, h)$.

So the queries may be adaptive: each may depend on the input and on all earlier queries and answers, and their number and lengths are bounded by polynomials in the length of $x$.

## Related topics

- [Polynomial-time many-one reduction](../../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md): $L_1$ reduces to $L_2$ when there is a polynomial-time computable function $f$ on bitstrings with $L_1(x) = L_2(f(x))$ for every bitstring $x$.

## Sources

- O. Goldreich, "Computational Complexity: A Conceptual Perspective", Cambridge University Press, 2008.
- S. Arora and B. Barak, "Computational Complexity: A Modern Approach", Cambridge University Press, 2009; web draft (2007), Chapter 2, Exercise 12 (definition of Cook reducibility).
