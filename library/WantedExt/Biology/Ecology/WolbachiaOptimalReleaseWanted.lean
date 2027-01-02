/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.WolbachiaOptimalRelease

/-!
# The optimal release protocol for Wolbachia population replacement

The page's results for the reduced problem `inf (1 - p(T))²` over the admissible releases
`𝒰_{T,C,M}`, when the horizon is long enough (`T > C/M`): every optimum uses the whole stock
and is bang-bang, and it is a single release phase, at the end of the window when the stock
cannot carry the infection frequency over the invasion threshold `θ`, at the start when it
can, with a continuum of optima at the critical stock `C*(M)`. Also stated: the high-fecundity
limit, in which the infection frequency of the two-population model converges to the solution
of the reduced equation and minimizers of the full problem converge in `L¹` to minimizers of
the reduced one.

## References

* L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet, "Optimal releases for population
  replacement strategies, application to *Wolbachia*", arXiv:1909.02727 (2019),
  <https://doi.org/10.48550/arXiv.1909.02727>, Section 2 (Proposition 1, the high-fecundity
  limit) and Section 3 (Proposition 2, the Γ-convergence of the costs, and Theorem 1, the
  structure of the optimal release). Published as *SIAM Journal on Mathematical Analysis*
  51(4) (2019), 3170–3194.
-/

open Filter MeasureTheory Set
open scoped Topology

open Domains.Biology.Ecology.WolbachiaOptimalRelease

@[expose] public section

namespace WantedExt.Biology.Ecology.WolbachiaOptimalReleaseWanted

/-- **Every optimal release spends the whole stock and is bang-bang.** For a long enough
horizon, an optimum of the reduced problem releases the total stock `C` and takes only the
values `0` and `M`.

Source: L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet, "Optimal releases for population
replacement strategies, application to Wolbachia", arXiv:1909.02727 (2019),
https://doi.org/10.48550/arXiv.1909.02727, Section 3, Theorem 1 (first part). -/
theorem_wanted bangBang_of_isOptimalRelease {P : Parameters} (hP : Hypotheses P)
    {T C M : ℝ} (hC : 0 < C) (hM : 0 < M) (hT : C / M < T) {u p : ℝ → ℝ}
    (hopt : IsOptimalRelease P T C M u p) :
    (∫ t in (0 : ℝ)..T, u t) = C ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), u t = 0 ∨ u t = M

/-- **A small release flux postpones the release to the end of the window.** If the maximal
flux `M` is at most the largest decay rate `-f/g` below the threshold, an optimum exists and a
release is optimal exactly when it releases at full rate on `[T - C/M, T]`.

Source: L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet, "Optimal releases for population
replacement strategies, application to Wolbachia", arXiv:1909.02727 (2019),
https://doi.org/10.48550/arXiv.1909.02727, Section 3, Theorem 1 (the case
`M ≤ max_{[0,θ]} (-f/g)`). -/
theorem_wanted isOptimalRelease_iff_of_small_flux {P : Parameters} (hP : Hypotheses P)
    {T C M : ℝ} (hC : 0 < C) (hM : 0 < M) (hT : C / M < T)
    (hsmall :
      M ≤ sSup ((fun q => -(P.freqDrift q / P.releaseGain q)) '' Icc 0 P.invasionThreshold)) :
    (∃ p : ℝ → ℝ,
        IsOptimalRelease P T C M ((Icc (T - C / M) T).indicator fun _ => M) p) ∧
      ∀ u p : ℝ → ℝ, IsOptimalRelease P T C M u p →
        u =ᵐ[volume.restrict (Icc 0 T)] (Icc (T - C / M) T).indicator fun _ => M

/-- **Below the critical stock, release at the end.** When the stock is smaller than
`C*(M)`, the unique optimum releases at full rate on `[T - C/M, T]` and the infection
frequency ends below the threshold.

Source: L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet, "Optimal releases for population
replacement strategies, application to Wolbachia", arXiv:1909.02727 (2019),
https://doi.org/10.48550/arXiv.1909.02727, Section 3, Theorem 1 (the case `C < C*(M)`). -/
theorem_wanted isOptimalRelease_late_of_lt_criticalStock {P : Parameters} (hP : Hypotheses P)
    {T C M : ℝ} (hC : 0 < C) (hM : 0 < M) (hT : C / M < T)
    (hlarge :
      sSup ((fun q => -(P.freqDrift q / P.releaseGain q)) '' Icc 0 P.invasionThreshold) < M)
    (hlt : C < P.criticalStock M) :
    (∃ p : ℝ → ℝ, IsOptimalRelease P T C M ((Icc (T - C / M) T).indicator fun _ => M) p) ∧
      ∀ u p : ℝ → ℝ, IsOptimalRelease P T C M u p →
        u =ᵐ[volume.restrict (Icc 0 T)] ((Icc (T - C / M) T).indicator fun _ => M) ∧
          p T < P.invasionThreshold

/-- **Above the critical stock, release at the start.** When the stock exceeds `C*(M)`, the
unique optimum releases at full rate on `[0, C/M]` and the infection frequency ends above the
threshold, so the replacement succeeds.

Source: L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet, "Optimal releases for population
replacement strategies, application to Wolbachia", arXiv:1909.02727 (2019),
https://doi.org/10.48550/arXiv.1909.02727, Section 3, Theorem 1 (the case `C > C*(M)`). -/
theorem_wanted isOptimalRelease_early_of_criticalStock_lt {P : Parameters} (hP : Hypotheses P)
    {T C M : ℝ} (hC : 0 < C) (hM : 0 < M) (hT : C / M < T)
    (hlarge :
      sSup ((fun q => -(P.freqDrift q / P.releaseGain q)) '' Icc 0 P.invasionThreshold) < M)
    (hgt : P.criticalStock M < C) :
    (∃ p : ℝ → ℝ, IsOptimalRelease P T C M ((Icc 0 (C / M)).indicator fun _ => M) p) ∧
      ∀ u p : ℝ → ℝ, IsOptimalRelease P T C M u p →
        u =ᵐ[volume.restrict (Icc 0 T)] ((Icc 0 (C / M)).indicator fun _ => M) ∧
          P.invasionThreshold < p T

/-- **At the critical stock every placement of the release phase is optimal.** When the stock
is exactly `C*(M)`, each `M 1_{[λ, λ + C/M]}` with `λ ∈ [0, T - C/M]` is optimal and brings the
frequency exactly to the threshold.

Source: L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet, "Optimal releases for population
replacement strategies, application to Wolbachia", arXiv:1909.02727 (2019),
https://doi.org/10.48550/arXiv.1909.02727, Section 3, Theorem 1 (the case `C = C*(M)`). -/
theorem_wanted isOptimalRelease_of_eq_criticalStock {P : Parameters} (hP : Hypotheses P)
    {T C M : ℝ} (hC : 0 < C) (hM : 0 < M) (hT : C / M < T)
    (hlarge :
      sSup ((fun q => -(P.freqDrift q / P.releaseGain q)) '' Icc 0 P.invasionThreshold) < M)
    (heq : C = P.criticalStock M)
    {lam : ℝ} (hlam : lam ∈ Icc 0 (T - C / M)) {p : ℝ → ℝ}
    (hp : IsFrequencySolution P T ((Icc lam (lam + C / M)).indicator fun _ => M) p) :
    IsOptimalRelease P T C M ((Icc lam (lam + C / M)).indicator fun _ => M) p ∧
      p T = P.invasionThreshold

/-- **The high-fecundity limit.** Along birth rates `b_i⁰/ε` with `ε → 0`, the infection
frequency `n₂/(n₁+n₂)` of the two-population model converges uniformly on `[0, T]`, up to a
subsequence, to the solution of the reduced equation driven by the same release.

Source: L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet, "Optimal releases for population
replacement strategies, application to Wolbachia", arXiv:1909.02727 (2019),
https://doi.org/10.48550/arXiv.1909.02727, Section 2, Proposition 1. -/
theorem_wanted tendstoUniformly_frequency_of_high_fecundity {P : Parameters}
    (hP : Hypotheses P) {T C M : ℝ} (hT : 0 < T) {u : ℝ → ℝ}
    (hu : IsAdmissibleRelease T C M u) {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k)
    (hsmall : ∀ k, ε k * P.d₁ < P.b₁ ∧ ε k * P.d₂ < P.b₂)
    (hε0 : Tendsto ε atTop (𝓝 0)) {n₁ n₂ : ℕ → ℝ → ℝ}
    (hsol : ∀ k, IsFullSolution P T (ε k) u (n₁ k) (n₂ k)) :
    ∃ φ : ℕ → ℕ, ∃ p : ℝ → ℝ, StrictMono φ ∧ IsFrequencySolution P T u p ∧
      TendstoUniformlyOn (fun k t => n₂ (φ k) t / (n₁ (φ k) t + n₂ (φ k) t)) p atTop (Icc 0 T)

/-- **Minimizers converge to minimizers.** Minimizers of the full problem converge in `L¹(0, T)`,
up to a subsequence, to a minimizer of the reduced problem.

Source: L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet, "Optimal releases for population
replacement strategies, application to Wolbachia", arXiv:1909.02727 (2019),
https://doi.org/10.48550/arXiv.1909.02727, Section 3, Corollary 1. -/
theorem_wanted tendsto_minimizers_of_high_fecundity {P : Parameters} (hP : Hypotheses P)
    {T C M : ℝ} (hT : 0 < T) (hC : 0 < C) (hM : 0 < M)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k)
    (hsmall : ∀ k, ε k * P.d₁ < P.b₁ ∧ ε k * P.d₂ < P.b₂)
    (hε0 : Tendsto ε atTop (𝓝 0)) {w : ℕ → ℝ → ℝ} {m₁ m₂ : ℕ → ℝ → ℝ}
    (hopt : ∀ k, IsOptimalFullRelease P T C M (ε k) (w k) (m₁ k) (m₂ k)) :
    ∃ φ : ℕ → ℕ, ∃ u p : ℝ → ℝ, StrictMono φ ∧ IsOptimalRelease P T C M u p ∧
      Tendsto (fun k => ∫ t in (0 : ℝ)..T, |w (φ k) t - u t|) atTop (𝓝 0)

/-- **The values converge.** The costs of the full problem Γ-converge to the limit cost
`K² (1 - p(T))²`, so the value of the full problem at fecundity `1/ε` converges to `K²` times
the value of the reduced problem.

Source: L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet, "Optimal releases for population
replacement strategies, application to Wolbachia", arXiv:1909.02727 (2019),
https://doi.org/10.48550/arXiv.1909.02727, Section 3, Proposition 2. -/
theorem_wanted tendsto_fullValue_of_high_fecundity {P : Parameters} (hP : Hypotheses P)
    {T C M : ℝ} (hT : 0 < T) (hC : 0 < C) (hM : 0 < M)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k)
    (hsmall : ∀ k, ε k * P.d₁ < P.b₁ ∧ ε k * P.d₂ < P.b₂)
    (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k => fullValue P T C M (ε k)) atTop (𝓝 (P.K ^ 2 * reducedValue P T C M))

end WantedExt.Biology.Ecology.WolbachiaOptimalReleaseWanted
