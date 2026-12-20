# The lattice sums of `(1, τ)` as Eisenstein sums

For $\tau$ in the upper half-plane and
$k \in \mathbb{N}$, the lattice sum $G_k = \sum_{\omega} \omega^{-k}$ of the period pair
$(1, \tau)$ (`PeriodPair.G`, a `tsum` over the lattice) equals
$\sum_{v \in \mathbb{Z}^2} (v_0 \tau + v_1)^{-k}$ (`EisensteinSeries.eisSummand`, a `tsum` over
`Fin 2 → ℤ`; for $k \geq 1$ the term at $v = 0$ is $0$ in both sums, and for $k = 0$ it is $1$
in both). This is `PeriodPair.G_ofTau_eq_tsum`
written with `EisensteinSeries.eisSummand`.

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Spring 2022, Lecture 15, proof of Theorem 15.8, p. 5 (the series for $g_2(\tau)$ and $g_3(\tau)$ over $(m, n) \ne (0, 0)$).
