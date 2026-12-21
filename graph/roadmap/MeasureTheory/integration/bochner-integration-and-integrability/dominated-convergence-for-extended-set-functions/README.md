# Dominated convergence for extended set functions

Fix a measure $μ$. Let $T$ map sets to continuous real-linear operators between real normed spaces. On measurable sets of finite $μ$-mass suppose $T$ is additive on disjoint pairs and its norm is bounded by a constant times mass. Let $f_n$ be almost everywhere strongly measurable functions into its domain and let $b$ be an integrable real function such that for each $n$, $‖f_n(x)‖≤b(x)$ almost everywhere. If $f_n(x)→f(x)$ almost everywhere, the extended values of $T$ on $f_n$ converge to its extended value on $f$. Here almost everywhere strongly measurable means agreeing almost everywhere with a pointwise limit of measurable simple functions.

## Idea

For the operator that multiplies each vector by the mass of its set, the extension is the Bochner integral. The convergence statement then becomes dominated convergence for that integral; the same majorant also works for the more general operator-valued construction.

## Statements

- [A common majorant controls passage to a pointwise limit](a-common-majorant-controls-passage-to-a-pointwis.md) — `MeasureTheory.tendsto_setToFun_of_dominated_convergence`.
