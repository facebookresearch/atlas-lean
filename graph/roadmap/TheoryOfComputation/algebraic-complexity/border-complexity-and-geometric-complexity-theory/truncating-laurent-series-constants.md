# Truncating Laurent-series constants

Let $K$ be a field, let $\iota$ and $V$ be finite sets, and let $c_a \in K((\varepsilon))$ be a Laurent series for each $a \in \iota$. There are Laurent polynomials $q_a \in K[\varepsilon, \varepsilon^{-1}]$, $a \in \iota$, such that for every map $w : V \to \iota$ and every integer $i \le 0$ the coefficient of $\varepsilon^i$ in $\prod_{v \in V} q_{w(v)}$ equals the coefficient of $\varepsilon^i$ in $\prod_{v \in V} c_{w(v)}$.

## Sources

- Anthropic, [`Paper.exists_cut_off`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Approximate.lean#L96-L139), at commit `11b6c7e3c927` of the anthropics/formal-math repository. The proof of `Solution.mainTheoremApprox` uses it, through `flat_rate_approximating` and `approx_rate_closed`. The repository's [README](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/README.md) documents the check: `lake build`, an axiom printout that should name only `propext`, `Classical.choice` and `Quot.sound`, and a Comparator run against [`Challenge.lean`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Challenge.lean) re-checked by a second kernel.
