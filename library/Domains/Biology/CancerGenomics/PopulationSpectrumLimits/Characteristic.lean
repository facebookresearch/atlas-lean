/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Centering
public import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Generations

/-!
# Centering a subtree characteristic

The root contribution may inspect the entire subtree. Its mean determines a
deterministic residual. The centered term adds one shifted residual per child,
so summing over depths leaves the residual of the final generation.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.PopulationSpectrumLimits

noncomputable section

/-- A jointly measurable contribution vanishing at negative ages with a
square integrable envelope valid at every age and on every tree. -/
public structure Characteristic (u : PMF ℕ) where
  /-- Value seen at a given age in the entire rooted tree. -/
  value : ℝ → Noise → ℝ
  /-- Envelope independent of age. -/
  bound : Noise → ℝ
  measurable : Measurable (Function.uncurry value)
  before : ∀ s < 0, ∀ ω, value s ω = 0
  dominated : ∀ s ω, |value s ω| ≤ bound ω
  square : MemLp bound 2 (noiseLaw u)

variable {u : PMF ℕ} {a r q : ℝ}

namespace Characteristic

variable (χ : Characteristic u)

/-- The expected root contribution as a function of age. -/
@[expose] public def profile (s : ℝ) : ℝ := ∫ ω, χ.value s ω ∂noiseLaw u

/-- The profile is measurable by integration over the tree law. -/
public theorem measurable_profile : Measurable χ.profile :=
  χ.measurable.stronglyMeasurable.integral_prod_right.measurable

/-- At each fixed age the root contribution is integrable by its envelope. -/
public theorem integrable (s : ℝ) : Integrable (χ.value s) (noiseLaw u) :=
  (χ.square.integrable (by norm_num)).mono' χ.measurable.of_uncurry_left.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by simpa using χ.dominated s ω)

/-- The profile vanishes at each strictly negative age. -/
public theorem profile_neg (s : ℝ) (hs : s < 0) : χ.profile s = 0 := by
  simp [profile, χ.before s hs]

/-- The absolute mean at each age is at most the mean envelope. -/
public theorem abs_profile (s : ℝ) : |χ.profile s| ≤ ∫ ω, χ.bound ω ∂noiseLaw u := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (χ.square.integrable (by norm_num))
    (ae_of_all _ fun ω ↦ by simpa using χ.dominated s ω)

/-- Root contribution minus its residual, plus a residual at the remaining
age for each child. -/
@[expose] public def centered (a r s : ℝ) (ω : Noise) : ℝ :=
  χ.value s ω - residual a r χ.profile s +
    offspring ω [] * residual a r χ.profile (s - lifetime a ω [])

/-- The centered term is jointly measurable in age and tree for any fixed rates. -/
public theorem measurable_centered (a r : ℝ) : Measurable (Function.uncurry (χ.centered a r)) := by
  have hm := measurable_residual χ.measurable_profile a r
  refine (χ.measurable.sub (hm.comp measurable_fst)).add (Measurable.mul ?_ (hm.comp ?_))
  · change Measurable (fun p : ℝ × Noise ↦ (offspring p.2 [] : ℝ))
    unfold offspring
    fun_prop
  · change Measurable (fun p : ℝ × Noise ↦ p.1 - lifetime a p.2 [])
    unfold lifetime
    fun_prop

private theorem residual_bound (ha : 0 < a) (hr : 0 < r) (hq : 0 ≤ q) (hqr : q ≤ 2 * r) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ s, |residual a r χ.profile s| ≤ B) ∧
      ∀ s, |residual a r χ.profile s| ≤ B * exp (q * s / 2) := by
  let b := ∫ ω, χ.bound ω ∂noiseLaw u
  let B := max (b + (a + r) * b / r) |coefficient a r χ.profile|
  have hB : 0 ≤ B := (abs_nonneg _).trans (le_max_right _ _)
  have h₁ (s : ℝ) : |residual a r χ.profile s| ≤ B :=
    (abs_residual_le ha hr χ.abs_profile s).trans (le_max_left _ _)
  refine ⟨B, hB, h₁, fun s ↦ ?_⟩
  rcases lt_or_ge s 0 with hs | hs
  · rw [residual_neg χ.profile_neg a r hs, abs_mul, abs_neg, abs_of_pos (exp_pos _)]
    exact mul_le_mul (le_max_right _ _) (exp_le_exp.mpr
      (by nlinarith [mul_le_mul_of_nonpos_right hqr hs.le])) (exp_pos _).le hB
  · exact (h₁ s).trans (le_mul_of_one_le_right hB (one_le_exp_iff.mpr (by positivity)))

/-- At positive lifetime and growth rates with `offspringMean u * a = a + r`,
square integrable offspring count gives zero expectation of the centered term
at every real age, without independence of the contribution and the offspring. -/
public theorem centered_integral (ha : 0 < a) (hr : 0 < r) (hm : offspringMean u * a = a + r)
    (hk : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 u.toMeasure) (s : ℝ) :
    (∫ ω, χ.centered a r s ω ∂noiseLaw u) = 0 := by
  obtain ⟨B, _, hb, _⟩ := χ.residual_bound ha hr (q := 0) le_rfl (by positivity)
  have hg : Measurable (fun x ↦ residual a r χ.profile (s - x)) :=
    (measurable_residual χ.measurable_profile a r).comp (by fun_prop)
  have hi : Integrable (fun ω ↦ (offspring ω [] : ℝ) *
      residual a r χ.profile (s - lifetime a ω [])) (noiseLaw u) := by
    apply ((count_memLp ha hk).integrable (by norm_num)).mul_bdd (c := B)
    · exact (hg.comp (show Measurable (fun ω ↦ lifetime a ω []) by
        unfold lifetime; fun_prop)).aestronglyMeasurable
    · exact ae_of_all _ fun ω ↦ by simpa using hb (s - lifetime a ω [])
  unfold centered
  have hsub : Integrable (fun ω ↦ χ.value s ω - residual a r χ.profile s) (noiseLaw u) :=
    (χ.integrable s).sub (integrable_const _)
  rw [integral_add hsub hi,
    integral_sub (χ.integrable s) (integrable_const _), integral_const, probReal_univ, one_smul,
    reproduction_integral ha hk hg]
  exact residual_centered ha hr hm χ.measurable_profile χ.abs_profile χ.profile_neg s

/-- For positive lifetime and growth rates, square integrable offspring and
`0 ≤ q ≤ 2 * r`, the centered term is square integrable at each real age `s`.
Its second moment is bounded by `A * exp (q * s)` with one nonnegative `A`. -/
public theorem centered_second (ha : 0 < a) (hr : 0 < r) (hq : 0 ≤ q) (hqr : q ≤ 2 * r)
    (hk : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 u.toMeasure) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s, MemLp (χ.centered a r s) 2 (noiseLaw u) ∧
      (∫ ω, χ.centered a r s ω ^ 2 ∂noiseLaw u) ≤ A * exp (q * s) := by
  obtain ⟨B, hB, _, hb⟩ := χ.residual_bound ha hr hq hqr
  let D (ω : Noise) := χ.bound ω + B + (offspring ω [] : ℝ) * B
  have hi : MemLp D 2 (noiseLaw u) :=
    (χ.square.add (memLp_const B)).add ((count_memLp ha hk).mul_const B)
  refine ⟨∫ ω, D ω ^ 2 ∂noiseLaw u, integral_nonneg fun _ ↦ sq_nonneg _, fun s ↦ ?_⟩
  have h (ω : Noise) : |χ.centered a r s ω| ≤ D ω * exp (q * s / 2) := by
    have h₁ : |χ.value s ω| ≤ χ.bound ω * exp (q * s / 2) := by
      have h₀ := (abs_nonneg _).trans (χ.dominated s ω)
      rcases lt_or_ge s 0 with hs | hs
      · rw [χ.before s hs, abs_zero]
        positivity
      · exact (χ.dominated s ω).trans
          (le_mul_of_one_le_right h₀ (one_le_exp_iff.mpr (by positivity)))
    unfold centered D
    rw [add_mul, add_mul, mul_assoc (offspring ω [] : ℝ)]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h₁ (hb s))) ?_)
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left ((hb _).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by gcongr; exact sub_le_self _ (lifetime_nonneg ha ω []))) hB))
        (Nat.cast_nonneg _)
  have hl : MemLp (χ.centered a r s) 2 (noiseLaw u) :=
    (hi.mul_const (exp (q * s / 2))).mono
      (χ.measurable_centered a r).of_uncurry_left.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using (h ω).trans (le_abs_self _))
  refine ⟨hl, ?_⟩
  rw [← integral_mul_const]
  apply integral_mono hl.integrable_sq (hi.integrable_sq.mul_const _)
  intro ω
  have he := pow_le_pow_left₀ (abs_nonneg _) (h ω) 2
  rwa [sq_abs, mul_pow, pow_two (exp _), ← exp_add, add_halves] at he

/-- With positive lifetime and growth rates satisfying `offspringMean u * a = a + r`,
square integrable offspring and `0 ≤ q ≤ 2 * r`, centered generation totals are
square integrable with zero mean. A single nonnegative `A` gives the second
moment bound `A * ratio a q u ^ n * exp (q * t)` at every depth and time. -/
public theorem centered_generations (ha : 0 < a) (hr : 0 < r)
    (hm : offspringMean u * a = a + r) (hq : 0 ≤ q) (hqr : q ≤ 2 * r)
    (hk : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 u.toMeasure) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n t,
      MemLp (generation a (χ.centered a r) n t) 2 (noiseLaw u) ∧
      (∫ ω, generation a (χ.centered a r) n t ω ∂noiseLaw u) = 0 ∧
      (∫ ω, (generation a (χ.centered a r) n t ω) ^ 2 ∂noiseLaw u) ≤
        A * ratio a q u ^ n * exp (q * t) := by
  obtain ⟨A, hA, h⟩ := χ.centered_second ha hr hq hqr hk
  exact ⟨A, hA, second_generation ha hq hk (χ.measurable_centered a r)
    (fun s ↦ ⟨(h s).1, χ.centered_integral ha hr hm hk s, (h s).2⟩)⟩

end Characteristic

/-- Total birth discount at depth `n`, evaluated at observation time zero. -/
@[expose] public def weight (a r : ℝ) (n : ℕ) (ω : Noise) : ℝ :=
  generation a (fun s _ ↦ exp (r * s)) n 0 ω

/-- Translating the observation time multiplies the generation sum of
exponential age weights by the corresponding exponential factor. -/
public theorem generation_exp (a r : ℝ) (n : ℕ) (t : ℝ) (ω : Noise) :
    generation a (fun s _ ↦ exp (r * s)) n t ω = exp (r * t) * weight a r n ω := by
  induction n generalizing t ω with
  | zero => simp [weight, generation]
  | succ n ih =>
    simp only [weight, generation, childSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih, ih, zero_sub, mul_sub, sub_eq_add_neg, mul_neg, exp_add, mul_assoc]

/-- Every generation weight is nonnegative for arbitrary real parameters. -/
public theorem weight_nonneg (a r : ℝ) (n : ℕ) (ω : Noise) : 0 ≤ weight a r n ω := by
  induction n generalizing ω with
  | zero => exact (exp_pos _).le
  | succ n ih =>
    simp only [weight, generation, childSum]
    apply Finset.sum_nonneg
    intro i _
    rw [generation_exp]
    exact mul_nonneg (exp_pos _).le (ih _)

namespace Characteristic

variable (χ : Characteristic u)

private theorem difference (a r : ℝ) (n : ℕ) (t : ℝ) (ω : Noise) :
    generation a (χ.centered a r) n t ω = generation a χ.value n t ω -
      generation a (fun s _ ↦ residual a r χ.profile s) n t ω +
      generation a (fun s _ ↦ residual a r χ.profile s) (n + 1) t ω := by
  induction n generalizing t ω with
  | zero => simp [generation, centered, childSum]
  | succ n ih =>
    rw [generation, generation, generation, generation]
    unfold childSum
    simp_rw [ih, Finset.sum_add_distrib, Finset.sum_sub_distrib]

private theorem terminal (a r : ℝ) (hq : 0 ≤ q) (n : ℕ) (t : ℝ) (ω : Noise)
    (h : exp (q * t) * weight a q n ω < 1) :
    generation a (fun s _ ↦ residual a r χ.profile s) n t ω =
      -coefficient a r χ.profile * (exp (r * t) * weight a r n ω) := by
  rw [← generation_exp]
  induction n generalizing t ω with
  | zero =>
    simp only [weight, generation, mul_zero, exp_zero, mul_one, exp_lt_one_iff] at h
    exact residual_neg χ.profile_neg a r (lt_of_not_ge fun ht ↦
      h.not_ge (mul_nonneg hq ht))
  | succ n ih =>
    rw [← generation_exp] at h
    simp only [generation, childSum, Finset.mul_sum] at h ⊢
    apply Finset.sum_congr rfl
    intro i hi
    apply ih
    rw [← generation_exp]
    refine lt_of_le_of_lt (Finset.single_le_sum (f := fun j ↦
      generation a (fun s _ ↦ exp (q * s)) n (t - lifetime a ω []) (below [j] ω))
      (fun j _ ↦ ?_) hi) h
    rw [generation_exp]
    exact mul_nonneg (exp_pos _).le (weight_nonneg ..)

/-- If `q ≥ 0` and the generation-`n` sum of exponential age weights at rate
`q` is below one, the sum of contributions over depths less than `n` equals
the sum of centered terms plus the root residual and the coefficient times
the generation-`n` sum of exponential age weights at rate `r`. -/
public theorem telescope (a r : ℝ) (hq : 0 ≤ q) (n : ℕ) (t : ℝ) (ω : Noise)
    (h : exp (q * t) * weight a q n ω < 1) :
    (∑ k ∈ Finset.range n, generation a χ.value k t ω) -
      coefficient a r χ.profile * (exp (r * t) * weight a r n ω) =
      residual a r χ.profile t +
        ∑ k ∈ Finset.range n, generation a (χ.centered a r) k t ω := by
  let R (k : ℕ) := generation a (fun s _ ↦ residual a r χ.profile s) k t ω
  have he (k : ℕ) : generation a (χ.centered a r) k t ω =
      generation a χ.value k t ω + (R (k + 1) - R k) := by
    rw [χ.difference]
    unfold R
    ring
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_range_sub]
  rw [show R n = _ from χ.terminal a r hq n t ω h, show R 0 = residual a r χ.profile t by rfl]
  ring

end Characteristic

end

end Domains.Biology.CancerGenomics.PopulationSpectrumLimits
