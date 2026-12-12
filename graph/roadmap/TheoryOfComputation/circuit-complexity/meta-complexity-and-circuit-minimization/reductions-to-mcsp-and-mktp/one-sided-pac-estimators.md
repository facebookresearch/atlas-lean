# One-sided probably-approximately-correct estimators

Let $g$ assign a real number to each encoded input $u$, and let $M(u)$ be a randomized real-valued estimate. For a deviation $\Delta\ge 0$, a probably-approximately-correct (PAC) **overestimator** satisfies, for some polynomial $p$ and every $u$,

$$
\Pr[|M(u)-g(u)|\le\Delta]\ge 1/p(|u|).
$$

Whenever the estimate is outside this interval it must be **greater** than $g(u)$. A PAC **underestimator** has the same success requirement, but every estimate outside the interval must be **less** than $g(u)$. Within the interval an estimate may lie on either side.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Allender, J. A. Grochow, D. van Melkebeek, C. Moore and A. Morgan, [“Minimum Circuit Size, Graph Isomorphism, and Related Problems”](https://doi.org/10.1137/17M1157970), *SIAM Journal on Computing* 47(4), 2018, Definition 4.4.
