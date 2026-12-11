# Lemma 20, inequality (E1), for buyers given by revenue curves

The other buyers `i ∈ s`
have revenue curves `ρ i` with `virtualCDF (ρ i) 1 = 1 - q_i°`, `q_i° ≤ q_i* ≤ 1`, and
`κ ≤ ∏_{i ∈ s} (1 - q_i*)` (a lower bound on the product). Buyer `k` has curves `r` before and `r̄`
after the process, continuous and concave on `[0, 1]` with `r(0) = r̄(0) = 0`, maximized on `[0, 1]`
at `q ∈ [0, 1)` and `q̄ ∈ [0, 1]`, with `r(q) = v q` and `r̄(q̄) = v q̄`, right slopes at least `1`
on `(0, q)` and on `(0, q̄)` and at most `γ` on `(0, 1)`, and `1 - q̄ = diminishCDF ∆ v (1 - q)`.
With the iteration data of `lemma20_E1_integrated` and the Lemma 21 tails for `D = virtualCDF r` and
`D̄ = virtualCDF r̄`, (E1) holds for `d = ∏_{i ∈ s} virtualCDF (ρ i)`:

`∫_{γ̄}^{γ} (e^{-Q(x)} - e^{-Q(γ̄)}) dx ≤ ∫₁^{γ} d(x) (D(x) e^{-Q(γ)} - D̄(x) e^{-Q(γ̄)}) dx`.

The Main Lemma 4 integrals (`integral_virtualLaw_real_Iio_eq`), the monotonicity of `d` and
`κ ≤ d(1)` are proved.

## Sources

- Jin, Lu, Qi, Tang and Xiao, *Tight approximation ratio of anonymous pricing*, arXiv:1811.00763v1, §5.5, proof of Lemma 20, inequality (E1). In the paper `r̄` is constructed by DIMINISH and its concavity, constraint (C1) and monopoly price are Lemmas 18, 19 and 16.2; here they, and the Lemma 21 tails, are hypotheses. This is (E1) for one process of one iteration. The paper's reduction of Lemma 20 (the objective of Program (P1) does not decrease) to (E1), and the other processes, are not formalized here.
