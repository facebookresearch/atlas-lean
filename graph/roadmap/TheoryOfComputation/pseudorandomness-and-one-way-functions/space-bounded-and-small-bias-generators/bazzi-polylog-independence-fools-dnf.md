# Bazzi: polylogarithmic independence fools DNF formulas

Bazzi proved that every k-wise independent distribution with k of order the square of log(m/epsilon) fools every DNF formula with m terms within error epsilon.

**Theorem (Bazzi, 2009).** A distribution $\mu$ on $\{0,1\}^n$ is $k$-wise independent if its projection to every set of at most $\min(k, n)$ coordinates is uniform; in particular, for $k \ge n$ it is the uniform distribution. There is a constant $C$ such that for all integers $m, n \ge 1$, every $\varepsilon \in (0, 1/2]$, every DNF formula $f$ on $n$ variables with at most $m$ terms, and every $k$-wise independent distribution $\mu$ with $k \ge C \log^2(m/\varepsilon)$,

$$
\bigl| \Pr_{x \sim \mu}[f(x) = 1] - \Pr_{x \sim U}[f(x) = 1] \bigr| \le \varepsilon,
$$

where $U$ is the uniform distribution on $\{0,1\}^n$.

## Expansion

Two ingredients are combined. First, sandwiching polynomials: if there are real polynomials $p_\ell, p_u$ of degree at most $k$ with $p_\ell \le f \le p_u$ pointwise on $\{0,1\}^n$ and $E_U[p_u - p_\ell] \le \varepsilon$, then every $k$-wise independent distribution fools $f$ within $\varepsilon$, because $k$-wise independent distributions agree with $U$ on the expectations of polynomials of degree at most $k$; only this direction is used. By linear programming duality the exact characterization is one-sided: every $k$-wise independent distribution $\mu$ satisfies $E_\mu f \le E_U f + \varepsilon$ if and only if some degree-$k$ upper polynomial $p_u \ge f$ has $E_U[p_u] - E_U[f] \le \varepsilon$, and similarly for the lower side, so individual deviations at most $\varepsilon$ correspond to a combined gap $E_U[p_u - p_\ell]$ of at most $2\varepsilon$, not $\varepsilon$. (For parity on two bits and $k = 1$, every $1$-wise independent distribution fools parity within $1/2$, while any upper sandwich has uniform expectation at least $1$ and any lower one at most $0$, so the combined gap is at least $1$.) Second, Bazzi shows that such sandwiching polynomials exist for an $m$-term DNF once one has, for suitable DNFs derived from $f$, one-sided $L_2$ approximations: polynomials $g$ of low degree with $g(x) = 0$ whenever the DNF is false and $E_U[(\mathrm{DNF} - g)^2]$ small. He constructs these approximations with degree $O(\log^2(m/\varepsilon))$ in total, using the structure of the terms (approximating each term's contribution by low-degree polynomials that vanish where the formula is false) and an $L_2$ bound for the combination. The resulting threshold $C \log^2(m/\varepsilon)$ is specific to DNF formulas and much smaller than the general Braverman bound for depth-$d$ circuits, which, specialized to depth $2$, gives a larger power of $\log(m/\varepsilon)$. Small-bias distributions play no role in the argument.

Key unstated prerequisites needed before this node is ready for formalization:

- Bounded independence (with the convention for $k \ge n$) and sandwiching polynomial approximations.
- Linear programming duality between fooling by $k$-wise independence and sandwiching polynomials.
- Bazzi's reduction from sandwiching to one-sided $L_2$ approximation of DNF formulas, and the construction of these approximations.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. M. J. Bazzi, "Polylogarithmic independence can fool DNF formulas", SIAM Journal on Computing 38(6) (2009), 2220–2272, [doi:10.1137/070691954](https://doi.org/10.1137/070691954) (main theorem, the sandwiching characterization of fooling by bounded independence, and the reduction to one-sided $L_2$ approximation).
