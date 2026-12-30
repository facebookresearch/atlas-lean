/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BinomialMoments
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-!
# Correcting a noisy judge

A judge grades $m$ answers of a model; it accepts a right answer with probability $T$ and a wrong
one with probability $F < T$. The accepted share $\hat a$ estimates the accuracy $\theta$ with a
bias, and the corrected estimate $\hat\theta = (\hat a - F)/(T - F)$ removes it. Is the correction
always better?

No. With $a = F + (T - F)\theta$, the corrected estimate has the larger mean squared error exactly
when $m(a - \theta)^2 < a(1 - a)(1/(T - F)^2 - 1)$: for $a \ne \theta$, the correction loses below a
threshold number of answers and wins above it. It never changes which of two models is ranked first.
When $T$ and $F$ are themselves estimated from labelled answers, the estimated rates agree, so that
the plug-in estimate divides by zero, with probability at least $(1 - T)^{n_1}(1 - F)^{n_0}$; the
estimating equation stays unbiased, with an exact variance.

* `integral_sq_sub_share_and_corrected`: the mean squared errors $a(1 - a)/m + (a - \theta)^2$ of
  the share and $a(1 - a)/(m(T - F)^2)$ of the unbiased corrected estimate.
* `corrected_worse_iff`: the correction is worse exactly when
  $m(a - \theta)^2 < a(1 - a)(1/(T - F)^2 - 1)$, and equal exactly at equality.
* `setOf_corrected_lt_eq`: the correction keeps the order of two shares and their ties.
* `estimated_rates`: with estimated rates, the rates agree with probability at least
  $(1 - T)^{n_1}(1 - F)^{n_0}$, and the numerator has mean $0$ and an exact variance.

**Example.** For $T = 9/10$, $F = 1/5$ and $\theta = 1/2$, $a = 11/20$: the correction is worse with
$103$ answers and better with $104$ (see the tests).

## References

* W. J. Rogan and B. Gladen, *Estimating prevalence from the results of a screening test*, American
  Journal of Epidemiology 107 (1978).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace MathlibExt.Probability.Statistics.Measurement.NoisyJudgeCorrection

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Mean squared errors -/

-- The integral of a polynomial of degree two under the binomial law.
private theorem integral_quadratic_binomial (m : ℕ) (a : I) (c₂ c₁ c₀ : ℝ) :
    ∫ x, (c₂ * x ^ 2 + c₁ * x + c₀) ∂Bin(ℝ, m, a) =
      c₂ * ((m : ℝ) * a * (1 - (a : ℝ)) + ((m : ℝ) * a) ^ 2) + c₁ * (a * m) + c₀ := by
  have hI := fun f : ℝ → ℝ ↦ integrable_map_cast_binomial (n := m) (p := a) f
  have h1 := integral_add (μ := Bin(ℝ, m, a)) (hI fun x ↦ c₂ * x ^ 2 + c₁ * x) (hI fun _ ↦ c₀)
  have h2 := integral_add (μ := Bin(ℝ, m, a)) (hI fun x ↦ c₂ * x ^ 2) (hI fun x ↦ c₁ * x)
  rw [h1, h2, integral_const_mul, integral_const_mul, integral_sq_map_cast_binomial,
    (integral_of_hasLaw_binomial HasLaw.id : ∫ x, x ∂Bin(ℝ, m, a) = (a : ℝ) * m),
    integral_const, probReal_univ, one_smul]

-- The integral of a polynomial of degree two of a binomial count.
private theorem integral_quadratic {A : Ω → ℝ} {m : ℕ} {a : I} (hA : HasLaw A Bin(ℝ, m, a) P)
    (c₂ c₁ c₀ : ℝ) :
    P[fun ω ↦ c₂ * A ω ^ 2 + c₁ * A ω + c₀] =
      c₂ * ((m : ℝ) * a * (1 - (a : ℝ)) + ((m : ℝ) * a) ^ 2) + c₁ * (a * m) + c₀ := by
  have h := hA.integral_comp (f := fun x : ℝ ↦ c₂ * x ^ 2 + c₁ * x + c₀) (by fun_prop)
  rw [← integral_quadratic_binomial, ← h]
  rfl

/-- **For $m \ge 1$ answers graded by a judge with acceptance rates $T \ne F$, the accepted share
has mean squared error $a(1 - a)/m + (a - \theta)^2$ and the corrected estimate has mean $\theta$
and mean squared error $a(1 - a)/(m(T - F)^2)$, with $a = F + (T - F)\theta$.** Let $m \ge 1$, let
$a = F + (T - F)\theta$ lie in $[0, 1]$ for real numbers $T \ne F$ and $\theta$, and let $A$ have
the binomial law $\operatorname{Bin}(m, a)$. When $m$ answers are each right with probability
$\theta$, independently, and a judge accepts a right answer with probability $T$ and a wrong one
with probability $F$, $A$ stands for the number of accepted answers. Write $\hat a = A/m$ for the
accepted share and $\hat\theta = (\hat a - F)/(T - F)$ for the corrected estimate. Then

1. $\mathbb{E}(\hat a - \theta)^2 = a(1 - a)/m + (a - \theta)^2$;
2. $\mathbb{E}\hat\theta = \theta$;
3. $\mathbb{E}(\hat\theta - \theta)^2 = a(1 - a)/(m(T - F)^2)$.

Source: in substance, the corrected estimate, its unbiasedness and its variance are those of W. J.
Rogan and B. Gladen, *Estimating prevalence from the results of a screening test*, American Journal
of Epidemiology 107 (1978). Derived here: the mean squared error of the accepted share, and the
proof. -/
theorem integral_sq_sub_share_and_corrected {A : Ω → ℝ} {m : ℕ} (hm : 1 ≤ m) {a : I}
    (hA : HasLaw A Bin(ℝ, m, a) P) {T F θ : ℝ} (hTF : T ≠ F) (ha : (a : ℝ) = F + (T - F) * θ) :
    P[fun ω ↦ (A ω / m - θ) ^ 2] = (a : ℝ) * (1 - (a : ℝ)) / m + ((a : ℝ) - θ) ^ 2 ∧
    P[fun ω ↦ (A ω / m - F) / (T - F)] = θ ∧
    P[fun ω ↦ ((A ω / m - F) / (T - F) - θ) ^ 2] =
      (a : ℝ) * (1 - (a : ℝ)) / (m * (T - F) ^ 2) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hd : T - F ≠ 0 := sub_ne_zero.mpr hTF
  have hθ : θ = ((a : ℝ) - F) / (T - F) := by rw [ha]; field_simp; ring
  subst hθ
  refine ⟨?_, ?_, ?_⟩
  · rw [show (fun ω ↦ (A ω / m - ((a : ℝ) - F) / (T - F)) ^ 2) = fun ω ↦
        (1 / (m : ℝ) ^ 2) * A ω ^ 2 + (-2 * (((a : ℝ) - F) / (T - F)) / m) * A ω +
          (((a : ℝ) - F) / (T - F)) ^ 2 by funext ω; field_simp; ring,
      integral_quadratic hA]
    field_simp
    ring
  · rw [show (fun ω ↦ (A ω / m - F) / (T - F)) = fun ω ↦
        0 * A ω ^ 2 + (1 / (m * (T - F))) * A ω + (-F / (T - F)) by funext ω; field_simp; ring,
      integral_quadratic hA]
    field_simp
    ring
  · rw [show (fun ω ↦ ((A ω / m - F) / (T - F) - ((a : ℝ) - F) / (T - F)) ^ 2) = fun ω ↦
        (1 / (m * (T - F)) ^ 2) * A ω ^ 2 + (-2 * (a : ℝ) / (m * (T - F) ^ 2)) * A ω +
          ((a : ℝ) / (T - F)) ^ 2 by funext ω; field_simp; ring,
      integral_quadratic hA]
    field_simp
    ring

/-- **For $m \ge 1$ answers and acceptance rates $T \ne F$, the corrected estimate has a larger mean
squared error than the accepted share exactly when $m(a - \theta)^2 < a(1 - a)(1/(T - F)^2 - 1)$,
with $a = F + (T - F)\theta$.** Let $m \ge 1$, let $a = F + (T - F)\theta$ lie in $[0, 1]$ for real
numbers $T \ne F$ and $\theta$, and let $A$ have the binomial law $\operatorname{Bin}(m, a)$. When
$m$ answers are each right with probability $\theta$, independently, and a judge accepts a right
answer with probability $T$ and a wrong one with probability $F$, $A$ stands for the number of
accepted answers. Write $\hat a = A/m$ for the accepted share and
$\hat\theta = (\hat a - F)/(T - F)$ for the corrected estimate. Then

1. $\mathbb{E}(\hat a - \theta)^2 < \mathbb{E}(\hat\theta - \theta)^2$ exactly when
   $m(a - \theta)^2 < a(1 - a)(1/(T - F)^2 - 1)$;
2. the two mean squared errors are equal exactly when $m(a - \theta)^2 = a(1 - a)(1/(T - F)^2 - 1)$.

When $a = \theta$, where the share itself is unbiased, the left side of item 1 is $0$: for
$0 < a < 1$ and $0 < |T - F| < 1$ the corrected estimate is then worse for every $m \ge 1$.

Source: derived here, with its proof. -/
theorem corrected_worse_iff {A : Ω → ℝ} {m : ℕ} (hm : 1 ≤ m) {a : I}
    (hA : HasLaw A Bin(ℝ, m, a) P) {T F θ : ℝ} (hTF : T ≠ F) (ha : (a : ℝ) = F + (T - F) * θ) :
    (P[fun ω ↦ (A ω / m - θ) ^ 2] < P[fun ω ↦ ((A ω / m - F) / (T - F) - θ) ^ 2] ↔
      m * ((a : ℝ) - θ) ^ 2 < (a : ℝ) * (1 - (a : ℝ)) * (1 / (T - F) ^ 2 - 1)) ∧
    (P[fun ω ↦ (A ω / m - θ) ^ 2] = P[fun ω ↦ ((A ω / m - F) / (T - F) - θ) ^ 2] ↔
      m * ((a : ℝ) - θ) ^ 2 = (a : ℝ) * (1 - (a : ℝ)) * (1 / (T - F) ^ 2 - 1)) := by
  obtain ⟨h1, -, h3⟩ := integral_sq_sub_share_and_corrected hm hA hTF ha
  rw [h1, h3]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hd : (T - F) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hTF)
  set U := (a : ℝ) * (1 - (a : ℝ)) / m + ((a : ℝ) - θ) ^ 2
  set C := (a : ℝ) * (1 - (a : ℝ)) / (m * (T - F) ^ 2)
  set R := (a : ℝ) * (1 - (a : ℝ)) * (1 / (T - F) ^ 2 - 1)
  have key : (m : ℝ) * (C - U) = R - m * ((a : ℝ) - θ) ^ 2 := by
    simp only [C, U, R]
    field_simp
    ring
  constructor
  · constructor
    · intro h
      have : 0 < (m : ℝ) * (C - U) := mul_pos hm0 (by linarith)
      linarith
    · intro h
      have : 0 < (m : ℝ) * (C - U) := by linarith
      have := (pos_iff_pos_of_mul_pos this).mp hm0
      linarith
  · constructor
    · intro h
      have : (m : ℝ) * (C - U) = 0 := by rw [← h, sub_self, mul_zero]
      linarith
    · intro h
      have : (m : ℝ) * (C - U) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hm0.ne'
      · linarith

/-! ### Ranking -/

/-- **For acceptance rates $F < T$, correcting two accepted shares keeps their order and their
ties.** Let $F < T$, let $A_1, A_2$ be real functions on a set $\Omega$ of outcomes, $m_1, m_2$
natural numbers, and $\hat\theta_i = (A_i/m_i - F)/(T - F)$. Then

1. the outcomes with $\hat\theta_1 < \hat\theta_2$ are those with $A_1/m_1 < A_2/m_2$;
2. the outcomes with $\hat\theta_1 = \hat\theta_2$ are those with $A_1/m_1 = A_2/m_2$.

For two models graded by the same judge, the correction never changes which model is ranked first,
whatever their numbers of answers.

Source: derived here, with its proof. -/
theorem setOf_corrected_lt_eq {A₁ A₂ : Ω → ℝ} {m₁ m₂ : ℕ} {T F : ℝ} (hTF : F < T) :
    {ω | (A₁ ω / m₁ - F) / (T - F) < (A₂ ω / m₂ - F) / (T - F)} =
        {ω | A₁ ω / m₁ < A₂ ω / m₂} ∧
      {ω | (A₁ ω / m₁ - F) / (T - F) = (A₂ ω / m₂ - F) / (T - F)} =
        {ω | A₁ ω / m₁ = A₂ ω / m₂} := by
  have hd : 0 < T - F := sub_pos.mpr hTF
  refine ⟨Set.ext fun ω ↦ ?_, Set.ext fun ω ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, div_lt_div_iff_of_pos_right hd, sub_lt_sub_iff_right]
  · simp only [Set.mem_ofPred_eq, div_left_inj₀ hd.ne', sub_left_inj]

/-! ### Estimated rates -/

-- A binomial count has a finite second moment.
private theorem memLp_two_of_hasLaw {X : Ω → ℝ} {n : ℕ} {p : I} (hX : HasLaw X Bin(ℝ, n, p) P) :
    MemLp X 2 P :=
  hX.memLp ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
    (by simpa using integrable_map_cast_binomial (n := n) (p := p) (fun x : ℝ ↦ x ^ 2)))

/-- **When the acceptance rates are estimated from $n_1 \ge 1$ right and $n_0 \ge 1$ wrong labelled
answers, the two estimates agree with probability at least $(1 - T)^{n_1}(1 - F)^{n_0}$, and the
numerator of the corrected estimate has mean $0$ and variance
$a(1 - a)/m + (1 - \theta)^2 F(1 - F)/n_0 + \theta^2 T(1 - T)/n_1$.** Let $m, n_1, n_0 \ge 1$, let
$a, T, F \in [0, 1]$ and $\theta$ be real with $a = F + (T - F)\theta$, and let $A$, $R$ and $W$ be
pairwise independent with the binomial laws $\operatorname{Bin}(m, a)$, $\operatorname{Bin}(n_1, T)$
and $\operatorname{Bin}(n_0, F)$. Here $R$ stands for the number of accepted answers among $n_1$
labelled right answers, $W$ for that among $n_0$ labelled wrong answers, and $\hat T = R/n_1$,
$\hat F = W/n_0$ for the estimated rates. Then

1. the probability that $\hat T = \hat F$ is at least $(1 - T)^{n_1}(1 - F)^{n_0}$;
2. $\hat a - \hat F - \theta(\hat T - \hat F)$ has mean $0$;
3. its variance is $a(1 - a)/m + (1 - \theta)^2 F(1 - F)/n_0 + \theta^2 T(1 - T)/n_1$.

On the event of item 1 the estimate $(\hat a - \hat F)/(\hat T - \hat F)$ divides by zero. Item 2
says that $\theta$ solves the estimating equation $\hat a - \hat F = \theta(\hat T - \hat F)$ on
average.

Source: in substance, the variance of the corrected estimate when the two rates are estimated is
treated, to first order, in W. J. Rogan and B. Gladen, *Estimating prevalence from the results of a
screening test*, American Journal of Epidemiology 107 (1978). Derived here: the bound of item 1 and
the exact mean and variance of the numerator, with their proof. -/
theorem estimated_rates {A R W : Ω → ℝ} {m n₁ n₀ : ℕ} (hm : 1 ≤ m) (hn₁ : 1 ≤ n₁)
    (hn₀ : 1 ≤ n₀) {a T F : I} {θ : ℝ} (ha : (a : ℝ) = F + (T - F) * θ)
    (hA : HasLaw A Bin(ℝ, m, a) P) (hR : HasLaw R Bin(ℝ, n₁, T) P)
    (hW : HasLaw W Bin(ℝ, n₀, F) P) (hAR : A ⟂ᵢ[P] R) (hAW : A ⟂ᵢ[P] W) (hRW : R ⟂ᵢ[P] W) :
    (1 - (T : ℝ)) ^ n₁ * (1 - (F : ℝ)) ^ n₀ ≤ P.real {ω | R ω / n₁ = W ω / n₀} ∧
    P[fun ω ↦ A ω / m - W ω / n₀ - θ * (R ω / n₁ - W ω / n₀)] = 0 ∧
    Var[fun ω ↦ A ω / m - W ω / n₀ - θ * (R ω / n₁ - W ω / n₀); P] =
      (a : ℝ) * (1 - (a : ℝ)) / m + (1 - θ) ^ 2 * ((F : ℝ) * (1 - (F : ℝ))) / n₀ +
        θ ^ 2 * ((T : ℝ) * (1 - (T : ℝ))) / n₁ := by
  have := hA.isProbabilityMeasure
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hn₁0 : (n₁ : ℝ) ≠ 0 := by exact_mod_cast (show n₁ ≠ 0 by omega)
  have hn₀0 : (n₀ : ℝ) ≠ 0 := by exact_mod_cast (show n₀ ≠ 0 by omega)
  -- the numerator as a sum of three scaled counts
  set cA := 1 / (m : ℝ)
  set cR := -θ / (n₁ : ℝ)
  set cW := -(1 - θ) / (n₀ : ℝ)
  have hN : (fun ω ↦ A ω / m - W ω / n₀ - θ * (R ω / n₁ - W ω / n₀)) =
      (fun ω ↦ cA * A ω) + (fun ω ↦ cR * R ω) + (fun ω ↦ cW * W ω) := by
    funext ω
    simp only [Pi.add_apply, cA, cR, cW]
    field_simp
    ring
  have hAm := memLp_two_of_hasLaw hA
  have hRm := memLp_two_of_hasLaw hR
  have hWm := memLp_two_of_hasLaw hW
  have hX := hAm.const_mul cA
  have hY := hRm.const_mul cR
  have hZ := hWm.const_mul cW
  refine ⟨?_, ?_, ?_⟩
  · -- no right and no wrong labelled answer accepted
    have hsub : R ⁻¹' {0} ∩ W ⁻¹' {0} ⊆ {ω | R ω / n₁ = W ω / n₀} := by
      intro ω ⟨h1, h2⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
      simp [h1, h2]
    have hmul := hRW.measure_inter_preimage_eq_mul {0} {0} (measurableSet_singleton 0)
      (measurableSet_singleton 0)
    have hzero : ∀ {X : Ω → ℝ} {n : ℕ} {p : I}, HasLaw X Bin(ℝ, n, p) P →
        P.real (X ⁻¹' {0}) = (1 - (p : ℝ)) ^ n := by
      intro X n p hX
      have h := map_cast_binomial_real_singleton (R := ℝ) n 0 p
      rw [Nat.cast_zero, ← hX.map_eq,
        map_measureReal_apply_of_aemeasurable hX.aemeasurable (measurableSet_singleton 0)] at h
      rw [h]
      simp
    have hmulR : P.real (R ⁻¹' {0} ∩ W ⁻¹' {0}) =
        P.real (R ⁻¹' {0}) * P.real (W ⁻¹' {0}) := by
      rw [measureReal_def, measureReal_def, measureReal_def, hmul, ENNReal.toReal_mul]
    rw [← hzero hR, ← hzero hW, ← hmulR]
    exact measureReal_mono hsub (measure_ne_top _ _)
  · rw [hN, integral_add' ((hX.integrable one_le_two).add (hY.integrable one_le_two))
        (hZ.integrable one_le_two),
      integral_add' (hX.integrable one_le_two) (hY.integrable one_le_two),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_of_hasLaw_binomial hA, integral_of_hasLaw_binomial hR,
      integral_of_hasLaw_binomial hW]
    simp only [cA, cR, cW]
    field_simp
    linear_combination ha
  · have cXY := (hAR.comp (measurable_const_mul cA) (measurable_const_mul cR)).covariance_eq_zero
      hX hY
    have cXZ := (hAW.comp (measurable_const_mul cA) (measurable_const_mul cW)).covariance_eq_zero
      hX hZ
    have cYZ := (hRW.comp (measurable_const_mul cR) (measurable_const_mul cW)).covariance_eq_zero
      hY hZ
    rw [hN, variance_add (hX.add hY) hZ, variance_add hX hY, covariance_add_left hX hY hZ]
    change (Var[fun ω ↦ cA * A ω; P] + 2 * cov[fun ω ↦ cA * A ω, fun ω ↦ cR * R ω; P] +
        Var[fun ω ↦ cR * R ω; P]) + 2 * (cov[fun ω ↦ cA * A ω, fun ω ↦ cW * W ω; P] +
          cov[fun ω ↦ cR * R ω, fun ω ↦ cW * W ω; P]) + Var[fun ω ↦ cW * W ω; P] = _
    rw [show (fun ω ↦ cA * A ω) = (fun x ↦ cA * x) ∘ A from rfl,
      show (fun ω ↦ cR * R ω) = (fun x ↦ cR * x) ∘ R from rfl,
      show (fun ω ↦ cW * W ω) = (fun x ↦ cW * x) ∘ W from rfl, cXY, cXZ, cYZ]
    rw [show (fun x ↦ cA * x) ∘ A = (fun ω ↦ cA * A ω) from rfl,
      show (fun x ↦ cR * x) ∘ R = (fun ω ↦ cR * R ω) from rfl,
      show (fun x ↦ cW * x) ∘ W = (fun ω ↦ cW * W ω) from rfl,
      variance_const_mul, variance_const_mul, variance_const_mul,
      variance_of_hasLaw_binomial hA, variance_of_hasLaw_binomial hR,
      variance_of_hasLaw_binomial hW]
    simp only [cA, cR, cW]
    field_simp
    ring

end MathlibExt.Probability.Statistics.Measurement.NoisyJudgeCorrection
