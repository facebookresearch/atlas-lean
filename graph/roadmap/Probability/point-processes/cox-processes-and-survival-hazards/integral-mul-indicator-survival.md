# Cox survival, weighted by a function of the path

Let $\mu$ be a measure on a measurable space $\Omega$, $Y$ a measurable path variable taking
values in a measurable space $\mathcal Y$, and $E$ a measurable real clock independent of $Y$.
Assume $\mu\{E > a\} = e^{-a}$ for all $a \ge 0$. Let $r(y,u)$ be jointly measurable in $(y,u)$,
with $0 \le r(y,u) \le c$ for a real constant $c$. Put $m_y(t) = \int_0^t r(y,u)\,du$, and let $T$
be the first time $s \ge 0$ for which $m_Y(s) \ge E$, with $T = \infty$ if no such time exists.
For every bounded measurable $f:\mathcal Y \to \mathbb R$ and every $t \ge 0$,

$$
\int_\Omega f(Y)\,\mathbf{1}_{\{T > t\}}\,d\mu =
\int_\Omega f(Y)\,e^{-m_Y(t)}\,d\mu.
$$

The whole space has measure one: independence gives
$\mu\{E > 0\} = \mu(\Omega)\,\mu\{E > 0\}$, and the clock tail at zero is one.

## Sources

- D. R. Cox, "Some statistical methods connected with series of events", Journal of the Royal Statistical Society, Series B 17 (1955), 129–157, doi:10.1111/j.2517-6161.1955.tb00188.x; J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28, doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1), Section 3.2, Eq. (23).
