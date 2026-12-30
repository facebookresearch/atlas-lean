/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Optimal releases for Wolbachia population replacement

Wild mosquitoes of density `n₁` and *Wolbachia*-infected mosquitoes of density `n₂`, released at
rate `u(t) ≥ 0`, follow

`ṅ₁ = b₁ n₁ (1 - s_h n₂/(n₁+n₂))(1 - (n₁+n₂)/K) - d₁ n₁`,
`ṅ₂ = b₂ n₂ (1 - (n₁+n₂)/K) - d₂ n₂ + u`,

with cytoplasmic-incompatibility rate `s_h`, carrying capacity `K` and the wild equilibrium as
the initial state. Releases are admissible when `0 ≤ u ≤ M` almost everywhere and the total
stock `∫₀^T u` is at most `C`.

In the high-fecundity limit `b_i = b_i⁰/ε`, `ε → 0`, the total population is slaved to the
carrying capacity and the infection frequency `p = n₂/(n₁+n₂)` solves

`ṗ = f(p) + u g(p)`, `p(0) = 0`,

with `f` bistable and `g > 0` on `[0, 1)`. L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet
solve the reduced problem completely: the optimum uses the whole stock, is bang-bang, and is a
single release phase placed at the end of the window when the stock cannot carry the frequency
over the invasion threshold `θ`, and at the start when it can.

## Main definitions

* `Parameters`: `b₁⁰`, `b₂⁰`, `d₁`, `d₂`, `s_h`, `K`.
* `freqDrift P p` and `releaseGain P p`: the functions `f` and `g` of the reduced equation.
* `invasionThreshold P = (1/s_h)(1 - d₁ b₂⁰ / (d₂ b₁⁰))`, the bistability threshold `θ`.
* `criticalStock P M = ∫₀^θ M / (f + M g)`, the stock `C*(M)` a full-rate release spends to
  carry the frequency from `0` to `θ`.
* `IsAdmissibleRelease T C M u`, `IsFrequencySolution`, `reducedCost` and `IsOptimalRelease`:
  the admissible set `𝒰_{T,C,M}`, the reduced dynamics in Carathéodory form, the limit cost
  `(1 - p(T))²` and its minimizers.
* `IsFullSolution`, `fullCost`, `IsOptimalFullRelease`: the two-population dynamics at
  fecundity `1/ε`, started at the wild equilibrium `wildEquilibrium P ε` of that fecundity,
  the cost `½ n₁(T)² + ½ ((n₂* - n₂(T))₊)²` against `infectedEquilibrium P ε`, and its
  minimizers.
* `reducedValue` and `fullValue`: the values of the two problems, for the Γ-convergence
  clause.

## Main results

* `freqDrift_eq_threshold_form`: `f(p) = p(1-p) d₂ b₁⁰ s_h (p - θ) / a(p)` with
  `a(p) = b₁⁰(1-p)(1-s_h p) + b₂⁰ p`, which exhibits `θ` as the only interior zero of `f`.
* `invasionThreshold_mem_Ioo`: under the source's condition `1 - s_h < d₁b₂⁰/(d₂b₁⁰) < 1`,
  `θ ∈ (0, 1)`.
* `freqDrift_neg_of_lt_threshold`, `freqDrift_pos_of_threshold_lt`, `freqDrift_threshold`: the
  bistability of `f` on `(0, 1)`.
* `releaseGain_pos`: `g > 0` on `[0, 1)`.

The optimality of the bang-bang releases and the high-fecundity limit are stated in
`WantedExt.Biology.Ecology.WolbachiaOptimalReleaseWanted`.

## References

* L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet, "Optimal releases for population
  replacement strategies, application to *Wolbachia*", arXiv:1909.02727 (2019),
  <https://doi.org/10.48550/arXiv.1909.02727>, Section 2 (the model (1), the admissible set
  (8), the cost (7), Proposition 1 and the reduced equation (15)–(16)) and Section 3
  (Proposition 2, Theorem 1 and its critical stock (22), Corollary 1). Published as *SIAM
  Journal on Mathematical Analysis* 51(4) (2019), 3170–3194,
  <https://doi.org/10.1137/18m1189841>; the locators are those of the arXiv version.
-/

open MeasureTheory Set

@[expose] public section

namespace Domains.Biology.Ecology.WolbachiaOptimalRelease

/-- **Parameters of the mosquito model**: the birth rates `b₁⁰`, `b₂⁰` of the wild and the
infected population in the high-fecundity scaling, their death rates `d₁`, `d₂`, the
cytoplasmic-incompatibility rate `s_h` and the carrying capacity `K`.

Source: L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet, arXiv:1909.02727 (2019),
Section 2 (the system (1)). -/
structure Parameters where
  /-- Birth rate of the wild population. -/
  b₁ : ℝ
  /-- Birth rate of the infected population. -/
  b₂ : ℝ
  /-- Death rate of the wild population. -/
  d₁ : ℝ
  /-- Death rate of the infected population. -/
  d₂ : ℝ
  /-- Cytoplasmic-incompatibility rate. -/
  sh : ℝ
  /-- Carrying capacity. -/
  K : ℝ

namespace Parameters

variable (P : Parameters)

/-- **The denominator `a(p) = b₁⁰(1-p)(1-s_h p) + b₂⁰ p`** of the reduced equation.

Source: L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet, arXiv:1909.02727 (2019),
Section 2, the function `a` of (12). -/
noncomputable def meanFecundity (p : ℝ) : ℝ := P.b₁ * (1 - p) * (1 - P.sh * p) + P.b₂ * p

/-- **Drift of the infection frequency**, the function `f` of the reduced equation.

Source: L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet, arXiv:1909.02727 (2019),
Section 2, equation (16). -/
noncomputable def freqDrift (p : ℝ) : ℝ :=
  p * (1 - p) * ((P.d₁ * P.b₂ - P.d₂ * P.b₁ * (1 - P.sh * p)) / P.meanFecundity p)

/-- **Release gain**, the function `g` of the reduced equation: the rate at which a release
raises the infection frequency.

Source: L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet, arXiv:1909.02727 (2019),
Section 2, equation (16). -/
noncomputable def releaseGain (p : ℝ) : ℝ :=
  (1 / P.K) * (P.b₁ * (1 - p) * (1 - P.sh * p) / P.meanFecundity p)

/-- **Invasion threshold** `θ = (1/s_h)(1 - d₁ b₂⁰ / (d₂ b₁⁰))`: the interior zero of `f`,
above which the infection spreads without releases.

Source: L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet, arXiv:1909.02727 (2019),
Section 3, equation (21). -/
noncomputable def invasionThreshold : ℝ := (1 / P.sh) * (1 - P.d₁ * P.b₂ / (P.d₂ * P.b₁))

/-- **Critical stock** `C*(M) = ∫₀^θ M / (f + M g)`: the stock a release at full rate `M`
spends to carry the frequency from `0` to the threshold `θ`.

Source: L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet, arXiv:1909.02727 (2019),
Section 3, equation (22). -/
noncomputable def criticalStock (M : ℝ) : ℝ :=
  ∫ p in (0 : ℝ)..P.invasionThreshold, M / (P.freqDrift p + M * P.releaseGain p)

end Parameters

/-- **The source's standing assumptions**: positive rates and carrying capacity, a
cytoplasmic-incompatibility rate in `(0, 1]`, and condition (6),
`1 - s_h < d₁ b₂⁰ / (d₂ b₁⁰) < 1`, under which a coexistence equilibrium exists and `f` is
bistable.

Source: L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet, arXiv:1909.02727 (2019),
Section 2, condition (6) and the standing positivity assumptions. -/
structure Hypotheses (P : Parameters) : Prop where
  /-- The wild birth rate is positive. -/
  b₁_pos : 0 < P.b₁
  /-- The infected birth rate is positive. -/
  b₂_pos : 0 < P.b₂
  /-- The wild death rate is positive. -/
  d₁_pos : 0 < P.d₁
  /-- The infected death rate is positive. -/
  d₂_pos : 0 < P.d₂
  /-- Cytoplasmic incompatibility is positive and at most complete. -/
  sh_mem : P.sh ∈ Ioc (0 : ℝ) 1
  /-- The carrying capacity is positive. -/
  K_pos : 0 < P.K
  /-- Condition (6), lower bound. -/
  cond_lower : 1 - P.sh < P.d₁ * P.b₂ / (P.d₂ * P.b₁)
  /-- Condition (6), upper bound. -/
  cond_upper : P.d₁ * P.b₂ / (P.d₂ * P.b₁) < 1

namespace Hypotheses

variable {P : Parameters} (hP : Hypotheses P)
include hP

/-- The denominator `a(p)` is positive on `[0, 1]`. -/
theorem meanFecundity_pos {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : 0 < P.meanFecundity p := by
  obtain ⟨hp0, hp1⟩ := hp
  have hsh := hP.sh_mem
  have hb₁ := hP.b₁_pos
  have hb₂ := hP.b₂_pos
  have h1 : 0 ≤ 1 - p := by linarith
  have h2 : 0 ≤ 1 - P.sh * p := by nlinarith [hsh.1, hsh.2]
  have hA : 0 ≤ P.b₁ * (1 - p) * (1 - P.sh * p) :=
    mul_nonneg (mul_nonneg hb₁.le h1) h2
  rcases lt_or_eq_of_le hp0 with h0 | h0
  · have hB : 0 < P.b₂ * p := mul_pos hb₂ h0
    simpa [Parameters.meanFecundity] using add_pos_of_nonneg_of_pos hA hB
  · rw [Parameters.meanFecundity, ← h0]
    simpa using hb₁

/-- **The threshold is interior**: `θ ∈ (0, 1)` under condition (6). -/
theorem invasionThreshold_mem_Ioo : P.invasionThreshold ∈ Ioo (0 : ℝ) 1 := by
  have hsh := hP.sh_mem
  have hq := hP.cond_upper
  have hq' := hP.cond_lower
  constructor
  · have h1 : 0 < 1 - P.d₁ * P.b₂ / (P.d₂ * P.b₁) := by linarith
    rw [Parameters.invasionThreshold]
    exact mul_pos (one_div_pos.mpr hsh.1) h1
  · rw [Parameters.invasionThreshold, div_mul_eq_mul_div, one_mul, div_lt_one hsh.1]
    linarith

/-- **The drift through the threshold**: `f(p) = p(1-p) d₂ b₁⁰ s_h (p - θ) / a(p)`, so `θ` is
the only zero of `f` in `(0, 1)` and `f` changes sign there.

Source: L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet, arXiv:1909.02727 (2019),
Section 3 (the bistability of `f` and its zero (21)); the factorisation is derived here. -/
theorem freqDrift_eq_threshold_form (p : ℝ) :
    P.freqDrift p =
      p * (1 - p) * (P.d₂ * P.b₁ * P.sh * (p - P.invasionThreshold) / P.meanFecundity p) := by
  have hb₁ : P.b₁ ≠ 0 := hP.b₁_pos.ne'
  have hd₂ : P.d₂ ≠ 0 := hP.d₂_pos.ne'
  have hsh : P.sh ≠ 0 := hP.sh_mem.1.ne'
  rw [Parameters.freqDrift, Parameters.invasionThreshold]
  congr 2
  field_simp
  ring

/-- **The drift vanishes at the threshold.** -/
theorem freqDrift_threshold : P.freqDrift P.invasionThreshold = 0 := by
  rw [freqDrift_eq_threshold_form hP]
  simp

/-- **Below the threshold the infection decays**: `f < 0` on `(0, θ)`. -/
theorem freqDrift_neg_of_lt_threshold {p : ℝ} (hp0 : 0 < p) (hp : p < P.invasionThreshold) :
    P.freqDrift p < 0 := by
  have hθ := invasionThreshold_mem_Ioo hP
  have hp1 : p < 1 := lt_trans hp hθ.2
  have hden : 0 < P.meanFecundity p := meanFecundity_pos hP ⟨hp0.le, hp1.le⟩
  rw [freqDrift_eq_threshold_form hP]
  have hnum : P.d₂ * P.b₁ * P.sh * (p - P.invasionThreshold) < 0 := by
    have : 0 < P.d₂ * P.b₁ * P.sh := by
      have := hP.d₂_pos; have := hP.b₁_pos; have := hP.sh_mem.1; positivity
    nlinarith
  have hfrac : P.d₂ * P.b₁ * P.sh * (p - P.invasionThreshold) / P.meanFecundity p < 0 :=
    div_neg_of_neg_of_pos hnum hden
  have hpp : 0 < p * (1 - p) := by nlinarith
  exact mul_neg_of_pos_of_neg hpp hfrac

/-- **Above the threshold the infection spreads**: `f > 0` on `(θ, 1)`. -/
theorem freqDrift_pos_of_threshold_lt {p : ℝ} (hp : P.invasionThreshold < p) (hp1 : p < 1) :
    0 < P.freqDrift p := by
  have hθ := invasionThreshold_mem_Ioo hP
  have hp0 : 0 < p := lt_trans hθ.1 hp
  have hden : 0 < P.meanFecundity p := meanFecundity_pos hP ⟨hp0.le, hp1.le⟩
  rw [freqDrift_eq_threshold_form hP]
  have hpos : 0 < P.d₂ * P.b₁ * P.sh := by
    have := hP.d₂_pos; have := hP.b₁_pos; have := hP.sh_mem.1; positivity
  have hnum : 0 < P.d₂ * P.b₁ * P.sh * (p - P.invasionThreshold) := by nlinarith
  have hpp : 0 < p * (1 - p) := by nlinarith
  exact mul_pos hpp (div_pos hnum hden)

/-- **Releases always help**: `g > 0` on `[0, 1)`. -/
theorem releaseGain_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) : 0 < P.releaseGain p := by
  have hsh := hP.sh_mem
  have hden : 0 < P.meanFecundity p := meanFecundity_pos hP ⟨hp0, hp1.le⟩
  have h1 : 0 < 1 - p := by linarith
  have h2 : 0 < 1 - P.sh * p := by nlinarith [hsh.1, hsh.2]
  have hK := hP.K_pos
  have hb₁ := hP.b₁_pos
  rw [Parameters.releaseGain]
  have hnum : 0 < P.b₁ * (1 - p) * (1 - P.sh * p) := mul_pos (mul_pos hb₁ h1) h2
  exact mul_pos (one_div_pos.mpr hK) (div_pos hnum hden)

end Hypotheses

/-- **Admissible releases** `𝒰_{T,C,M}`: nonnegative, at most `M` at almost every time of
`[0, T]`, and of total stock at most `C`.

Source: L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet, arXiv:1909.02727 (2019),
Section 2, the set (8). -/
def IsAdmissibleRelease (T C M : ℝ) (u : ℝ → ℝ) : Prop :=
  (∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ Icc (0 : ℝ) M) ∧
    IntegrableOn u (Icc 0 T) ∧ (∫ t in (0 : ℝ)..T, u t) ≤ C

/-- **A solution of the reduced frequency equation** `ṗ = f(p) + u g(p)`, `p(0) = 0`, in the
Carathéodory sense: `p` is continuous and equal to the integral of the right-hand side, so it
solves the equation at almost every time. A bang-bang release has no two-sided derivative at
its switching times, which is why the integral form is the right one.

Source: L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet, arXiv:1909.02727 (2019),
Section 2, equation (15) (its solutions are Lipschitz and solve the equation almost
everywhere). -/
def IsFrequencySolution (P : Parameters) (T : ℝ) (u p : ℝ → ℝ) : Prop :=
  ContinuousOn p (Icc 0 T) ∧
    ∀ t ∈ Icc (0 : ℝ) T,
      p t = ∫ τ in (0 : ℝ)..t, (P.freqDrift (p τ) + u τ * P.releaseGain (p τ))

/-- **The limit cost** `(1 - p(T))²`: the squared shortfall of the infection frequency at the
end of the window.

Source: L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet, arXiv:1909.02727 (2019),
Section 3, the problem `(P_reduced)` after Proposition 2. -/
noncomputable def reducedCost (T : ℝ) (p : ℝ → ℝ) : ℝ := (1 - p T) ^ 2

/-- **An optimal release for the reduced problem**: admissible, and of cost at most that of
every admissible release.

Source: L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet, arXiv:1909.02727 (2019),
Section 3, the problem `(P_reduced)`. -/
def IsOptimalRelease (P : Parameters) (T C M : ℝ) (u p : ℝ → ℝ) : Prop :=
  IsAdmissibleRelease T C M u ∧ IsFrequencySolution P T u p ∧
    ∀ w q : ℝ → ℝ, IsAdmissibleRelease T C M w → IsFrequencySolution P T w q →
      reducedCost T p ≤ reducedCost T q

/-- **The wild equilibrium at fecundity `b₁⁰/ε`**, `K (1 - ε d₁ / b₁⁰)`: the positive rest
point of the uninfected logistic equation.

Source: L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet, arXiv:1909.02727 (2019),
Section 2, the initial state of the system (1). -/
noncomputable def wildEquilibrium (P : Parameters) (ε : ℝ) : ℝ := P.K * (1 - ε * P.d₁ / P.b₁)

/-- **The infected equilibrium at fecundity `b₂⁰/ε`**, `K (1 - ε d₂ / b₂⁰)`: the target of the
replacement, and the reference level of the cost.

Source: L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet, arXiv:1909.02727 (2019),
Section 2, the cost (7). -/
noncomputable def infectedEquilibrium (P : Parameters) (ε : ℝ) : ℝ :=
  P.K * (1 - ε * P.d₂ / P.b₂)

/-- **A solution of the two-population model at fecundity `1/ε`**, in the Carathéodory sense:
the wild and infected densities of the source's system (1) with the birth rates `b_i⁰/ε`,
started at the wild equilibrium of that fecundity with no infection.

Source: L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet, arXiv:1909.02727 (2019),
Section 2, the system (1) and its initial condition. -/
def IsFullSolution (P : Parameters) (T ε : ℝ) (u n₁ n₂ : ℝ → ℝ) : Prop :=
  ContinuousOn n₁ (Icc 0 T) ∧ ContinuousOn n₂ (Icc 0 T) ∧
    n₁ 0 = wildEquilibrium P ε ∧ n₂ 0 = 0 ∧
    (∀ t ∈ Icc (0 : ℝ) T, n₁ t = wildEquilibrium P ε +
      ∫ τ in (0 : ℝ)..t, (P.b₁ / ε * n₁ τ * (1 - P.sh * (n₂ τ / (n₁ τ + n₂ τ))) *
        (1 - (n₁ τ + n₂ τ) / P.K) - P.d₁ * n₁ τ)) ∧
    ∀ t ∈ Icc (0 : ℝ) T, n₂ t =
      ∫ τ in (0 : ℝ)..t, (P.b₂ / ε * n₂ τ * (1 - (n₁ τ + n₂ τ) / P.K) - P.d₂ * n₂ τ + u τ)

/-- **The cost of the full problem** `½ n₁(T)² + ½ ((n₂* - n₂(T))₊)²`: the squared residual
wild population plus the squared shortfall of the infected population against its own
equilibrium.

Source: L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet, arXiv:1909.02727 (2019),
Section 2, the cost (7). -/
noncomputable def fullCost (P : Parameters) (T ε : ℝ) (n₁ n₂ : ℝ → ℝ) : ℝ :=
  (n₁ T) ^ 2 / 2 + (max (infectedEquilibrium P ε - n₂ T) 0) ^ 2 / 2

/-- **An optimal release for the full problem**.

Source: L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet, arXiv:1909.02727 (2019),
Section 2, the problem `(P_full)`. -/
def IsOptimalFullRelease (P : Parameters) (T C M ε : ℝ) (u n₁ n₂ : ℝ → ℝ) : Prop :=
  IsAdmissibleRelease T C M u ∧ IsFullSolution P T ε u n₁ n₂ ∧
    ∀ w m₁ m₂ : ℝ → ℝ, IsAdmissibleRelease T C M w → IsFullSolution P T ε w m₁ m₂ →
      fullCost P T ε n₁ n₂ ≤ fullCost P T ε m₁ m₂

/-- **The value of the reduced problem**: the infimum of `(1 - p(T))²` over admissible
releases.

Source: L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet, arXiv:1909.02727 (2019),
Section 3, the problem `(P_reduced)`. -/
noncomputable def reducedValue (P : Parameters) (T C M : ℝ) : ℝ :=
  sInf {c | ∃ u p : ℝ → ℝ, IsAdmissibleRelease T C M u ∧ IsFrequencySolution P T u p ∧
    c = reducedCost T p}

/-- **The value of the full problem at fecundity `1/ε`**.

Source: L. Almeida, Y. Privat, M. Strugarek and N. Vauchelet, arXiv:1909.02727 (2019),
Section 2, the problem `(P_full)`. -/
noncomputable def fullValue (P : Parameters) (T C M ε : ℝ) : ℝ :=
  sInf {c | ∃ u n₁ n₂ : ℝ → ℝ, IsAdmissibleRelease T C M u ∧ IsFullSolution P T ε u n₁ n₂ ∧
    c = fullCost P T ε n₁ n₂}

end Domains.Biology.Ecology.WolbachiaOptimalRelease
