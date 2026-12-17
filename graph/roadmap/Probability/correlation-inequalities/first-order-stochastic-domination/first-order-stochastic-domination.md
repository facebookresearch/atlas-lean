# First-order stochastic domination

Let $\alpha$ be a preordered set with a $\sigma$-algebra. A measure $\mu$ on $\alpha$ *stochastically dominates* a
measure $\nu$ on $\alpha$, written $\nu \preceq_{\mathrm{st}} \mu$, if $\nu(U) \le \mu(U)$ for every measurable upper
set $U$ (a set with $x \in U$, $x \le y \Rightarrow y \in U$); the masses are compared in $[0, \infty]$, and neither
measure has to be finite or normalized.

## Remarks

The source's claims beyond the statement above. Levin and Peres (Section 22.2.2, p. 307) carry stochastic domination over
to partially ordered sets. With $\preceq$ a partial order on $\mathcal{X}$, they call $f : \mathcal{X} \to \mathbb{R}$
*increasing* if $x \preceq y$ implies $f(x) \le f(y)$, and, for probability measures $\mu$ and $\nu$ on $\mathcal{X}$,
say that $\nu$ *stochastically dominates* $\mu$, written $\mu \preceq \nu$, if every increasing $f$ has
$E_\mu(f) \le E_\nu(f)$.

## Sources

- D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*, American Mathematical
  Society, 2nd ed., 2017, <https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf>, Section 22.2.2 (p. 307).
