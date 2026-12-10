# Division algorithm for multivariate polynomials

Let $R$ be a commutative ring, $\preceq$ a [monomial order](monomial-order.md) and
$(b_i)_{i \in \iota}$ a family of polynomials in $R[x_j : j \in \sigma]$ whose leading
coefficients are units. For every polynomial $f$ there are polynomials $g_i$, only finitely many
nonzero, and a remainder $r$ such that

1. $f = \sum_i g_i b_i + r$;
2. the leading monomial of each $b_i g_i$ is $\preceq$ that of $f$;
3. no monomial occurring in $r$ is divisible by the leading monomial of any $b_i$.

Division by a [Gröbner basis](is-groebner-basis.md) then decides
[ideal membership](mem-iff-remainder-eq-zero.md).

## Sources

- Background: B. Hassett, *Math 465 Lecture Notes*, spring 2002, Lecture 3 (18 January 2002), Algorithms 3.1 and 3.7
  and Proposition 3.8 (<https://www.math.brown.edu/bhassett/teaching/465spring02/465lec3.pdf>), which divide by leading terms over a field.
- Background: H. Sterk, *Algebra 3: algorithms in algebra*, lecture notes, 2003–2004, Section 1.4, 1.4.1, pp. 5–6
  (<https://sterk.win.tue.nl/algebra3/hoofd.pdf>): over a field, division by $f_1, \ldots, f_s$ gives quotients and a remainder none of whose terms is
  divisible by a leading term of the $f_i$.
