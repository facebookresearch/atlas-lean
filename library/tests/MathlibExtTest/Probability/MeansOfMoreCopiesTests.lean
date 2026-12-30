/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.MeansOfMoreCopies
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
open MathlibExt.Probability.MeansOfMoreCopies

namespace MathlibExtTest.Probability.MeansOfMoreCopies

/-! ## Two actions with independent fair signs: `N = 1` and `N = 2` -/

-- With one copy the mean of the larger estimate is `1/2`.
example : ((4 : ℝ) ^ 1)⁻¹ * ∑ s : Fin 1 → Bool, ∑ t : Fin 1 → Bool,
    max (((1 : ℕ) : ℝ)⁻¹ * ∑ i, (if s i then (1 : ℝ) else -1))
      (((1 : ℕ) : ℝ)⁻¹ * ∑ i, (if t i then (1 : ℝ) else -1)) = 1 / 2 := by
  rw [(average_max_signs one_pos).1]
  norm_num [Nat.centralBinom, Nat.choose]

-- With two copies it is `3/8`.
example : ((4 : ℝ) ^ 2)⁻¹ * ∑ s : Fin 2 → Bool, ∑ t : Fin 2 → Bool,
    max (((2 : ℕ) : ℝ)⁻¹ * ∑ i, (if s i then (1 : ℝ) else -1))
      (((2 : ℕ) : ℝ)⁻¹ * ∑ i, (if t i then (1 : ℝ) else -1)) = 3 / 8 := by
  rw [(average_max_signs two_pos).1]
  norm_num [Nat.centralBinom, Nat.choose]

-- The lower bound at `N = 4`: `35/128 ≥ 1/4`.
example : (1 : ℝ) / 4 ≤ (Nat.centralBinom 4 : ℝ) / 4 ^ 4 := by
  have h := (average_max_signs (N := 4) (by norm_num)).2
  have hs : √((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc (1 : ℝ) / 4 = 1 / (2 * √((4 : ℕ) : ℝ)) := by rw [hs]; norm_num
    _ ≤ _ := h

/-! ## Copies that are all equal: no gain -/

-- The average of copies that are all equal is the copy itself.
example {Ω ι : Type*} (Y : Ω → ι → ℝ) {N : ℕ} (hN : 0 < N) :
    copyAverage (fun _ ↦ Y) N = Y := by
  funext ω
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [copyAverage, sum_const, card_range, smul_smul, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [inv_mul_cancel₀ hN', one_smul]

-- So with a pair of signs repeated in every copy, the mean of the larger average stays `1/2`.
example {N : ℕ} (hN : 0 < N) : (4 : ℝ)⁻¹ * ∑ s : Fin 1 → Bool, ∑ t : Fin 1 → Bool,
    max ((N : ℝ)⁻¹ * ∑ _k ∈ range N, (if s 0 then (1 : ℝ) else -1))
      ((N : ℝ)⁻¹ * ∑ _k ∈ range N, (if t 0 then (1 : ℝ) else -1)) = 1 / 2 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h := (average_max_signs one_pos).1
  simp only [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN', one_mul]
  simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul, pow_one] at h
  rw [h]
  norm_num [Nat.centralBinom, Nat.choose]

/-! ## A probability model: independent copies of uniform sign patterns -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- The uniform law on the sign patterns `ι → Bool`.
noncomputable def signLaw : Measure (ι → Bool) :=
  (PMF.ofFintype (fun _ ↦ ((2 : ENNReal) ^ Fintype.card ι)⁻¹) (by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    exact ENNReal.mul_inv_cancel (by positivity) (by simp))).toMeasure

instance isProbabilityMeasure_signLaw : IsProbabilityMeasure (signLaw (ι := ι)) := by
  unfold signLaw
  infer_instance

omit [DecidableEq ι] in
-- The estimates of a pattern: `1` for `true`, `-1` for `false`.
def signVec (b : ι → Bool) : ι → ℝ := fun a ↦ if b a then 1 else -1

omit [DecidableEq ι] in
-- The sign map is measurable.
theorem measurable_signVec : Measurable (signVec (ι := ι)) := measurable_of_countable _

-- Independent copies: the `k`-th copy is the sign vector of the `k`-th pattern.
noncomputable def model : Measure (ℕ → ι → Bool) := Measure.infinitePi fun _ ↦ signLaw

instance isProbabilityMeasure_model : IsProbabilityMeasure (model (ι := ι)) := by
  unfold model
  infer_instance

omit [DecidableEq ι] in
-- The copies of the model.
def copies (k : ℕ) (ω : ℕ → ι → Bool) : ι → ℝ := signVec (ω k)

-- The copies are independent.
theorem iIndepFun_copies : iIndepFun (copies (ι := ι)) model :=
  iIndepFun_infinitePi (X := fun _ ↦ signVec) fun _ ↦ measurable_signVec

-- The copies have the same law.
theorem identDistrib_copies (k : ℕ) :
    IdentDistrib (copies (ι := ι) k) (copies 0) model model := by
  have hk : Measurable (copies (ι := ι) k) := measurable_signVec.comp (measurable_pi_apply k)
  have h0 : Measurable (copies (ι := ι) 0) := measurable_signVec.comp (measurable_pi_apply 0)
  refine ⟨hk.aemeasurable, h0.aemeasurable, ?_⟩
  rw [show copies (ι := ι) k = signVec ∘ fun ω ↦ ω k from rfl,
    show copies (ι := ι) 0 = signVec ∘ fun ω ↦ ω 0 from rfl,
    ← Measure.map_map measurable_signVec (measurable_pi_apply k),
    ← Measure.map_map measurable_signVec (measurable_pi_apply 0), model,
    Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

omit [Fintype ι] [DecidableEq ι] in
-- Every coordinate of a copy lies in `[-1, 1]`.
theorem copies_mem_Icc (k : ℕ) (ω : ℕ → ι → Bool) (a : ι) :
    copies k ω a ∈ Set.Icc (-1 : ℝ) 1 := by
  simp only [copies, signVec]
  split_ifs <;> norm_num

-- The first copy is integrable.
theorem integrable_copies : Integrable (copies (ι := ι) 0) model := by
  refine Integrable.of_bound
    (measurable_signVec.comp (measurable_pi_apply 0)).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ ?_)
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a ↦ ?_
  have h := copies_mem_Icc 0 ω a
  rw [Real.norm_eq_abs, abs_le]
  exact h

-- Every centered coordinate of the first copy is sub-Gaussian with parameter `1`.
theorem hasSubgaussianMGF_copies (a : ι) :
    HasSubgaussianMGF (fun ω ↦ copies 0 ω a - ∫ ω', copies 0 ω' a ∂model)
      ((‖(1 : ℝ) - -1‖₊ / 2) ^ 2) model :=
  hasSubgaussianMGF_of_mem_Icc
    ((measurable_pi_apply a).comp (measurable_signVec.comp (measurable_pi_apply 0))).aemeasurable
    (ae_of_all _ fun ω ↦ copies_mem_Icc 0 ω a)

-- The parameter is `1`.
theorem param_eq_one : ((‖(1 : ℝ) - -1‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by
  ext
  norm_num

-- Every coordinate has mean `0`.
theorem integral_copies (a : ι) : ∫ ω, copies 0 ω a ∂(model (ι := ι)) = 0 := by
  have hmap : ∫ ω, copies 0 ω a ∂(model (ι := ι)) = ∫ b, signVec b a ∂signLaw := by
    have h := integral_map (μ := model (ι := ι)) (φ := fun ω ↦ ω 0) (f := fun b ↦ signVec b a)
      (measurable_pi_apply 0).aemeasurable
      ((measurable_pi_apply a).comp measurable_signVec).aestronglyMeasurable
    rw [model, Measure.infinitePi_map_eval] at h
    exact h.symm
  rw [hmap, signLaw, PMF.integral_eq_sum]
  simp only [PMF.ofFintype_apply, smul_eq_mul, ← mul_sum]
  -- Flipping the coordinate `a` changes the sign of every term.
  have hinv : Function.Involutive (fun (b : ι → Bool) ↦ Function.update b a (!b a)) := by
    intro b
    funext i
    by_cases hi : i = a
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  have h := Fintype.sum_equiv hinv.toPerm (fun b ↦ signVec (Function.update b a (!b a)) a)
    (fun b ↦ signVec b a) (fun _ ↦ rfl)
  have hflip : ∀ b : ι → Bool, signVec (Function.update b a (!b a)) a = -signVec b a := by
    intro b
    simp only [signVec, Function.update_self]
    cases b a <;> simp
  simp only [hflip, sum_neg_distrib] at h
  have h0 : ∑ b : ι → Bool, signVec b a = 0 := by linarith
  rw [h0, mul_zero]

-- With one action there is no overestimation: the mean of the average is `0` for every `N ≥ 1`.
example {N : ℕ} (hN : 0 < N) :
    ∫ ω, univ.sup' univ_nonempty (copyAverage (copies (ι := Fin 1)) N ω) ∂model = 0 := by
  have h := integral_sup_copyAverage (P := model (ι := Fin 1)) iIndepFun_copies
    identDistrib_copies
  have h1 := (h.1 integrable_copies N hN).1
  have h2 := h.2 _ hasSubgaussianMGF_copies N hN
  simp only [integral_copies, Fintype.card_fin, Nat.cast_one, Real.log_one, mul_zero, zero_div,
    Real.sqrt_zero, add_zero] at h1 h2
  have hs : univ.sup' univ_nonempty (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 := sup'_const _ _
  rw [hs] at h1 h2
  linarith

-- For `N ≥ 1` and two actions the overestimation lies between `0` and `√(2 log 2 / N)` and does not
-- increase with `N`.
example {N : ℕ} (hN : 0 < N) :
    0 ≤ ∫ ω, univ.sup' univ_nonempty (copyAverage (copies (ι := Fin 2)) N ω) ∂model ∧
    ∫ ω, univ.sup' univ_nonempty (copyAverage (copies (ι := Fin 2)) (N + 1) ω) ∂model ≤
      ∫ ω, univ.sup' univ_nonempty (copyAverage (copies (ι := Fin 2)) N ω) ∂model ∧
    ∫ ω, univ.sup' univ_nonempty (copyAverage (copies (ι := Fin 2)) N ω) ∂model ≤
      √(2 * Real.log 2 / N) := by
  have h := integral_sup_copyAverage (P := model (ι := Fin 2)) iIndepFun_copies
    identDistrib_copies
  have h1 := h.1 integrable_copies N hN
  have h2 := h.2 _ hasSubgaussianMGF_copies N hN
  simp only [integral_copies, param_eq_one, NNReal.coe_one, mul_one, Fintype.card_fin,
    Nat.cast_ofNat] at h1 h2
  have hs : univ.sup' univ_nonempty (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 := sup'_const _ _
  rw [hs] at h1 h2
  exact ⟨h1.1, h1.2, by linarith⟩

-- The convex form, for the square of the first coordinate.
example {N : ℕ} (hN : 0 < N) :
    ∫ ω, (copyAverage (copies (ι := Fin 2)) (N + 1) ω 0) ^ 2 ∂model ≤
      ∫ ω, (copyAverage (copies (ι := Fin 2)) N ω 0) ^ 2 ∂model := by
  have hconv : ConvexOn ℝ Set.univ (fun v : Fin 2 → ℝ ↦ v 0 ^ 2) := by
    have h := (Even.convexOn_pow (𝕜 := ℝ) (n := 2) even_two).comp_linearMap
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)
    rwa [Set.preimage_univ] at h
  have hbound : ∀ M ω, |copyAverage (copies (ι := Fin 2)) M ω 0| ≤ 1 := by
    intro M ω
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp [copyAverage]
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    simp only [copyAverage, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, abs_mul,
      abs_inv, Nat.abs_cast]
    rw [inv_mul_le_iff₀ hM']
    calc |∑ k ∈ range M, copies k ω 0| ≤ ∑ k ∈ range M, |copies k ω 0| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ range M, (1 : ℝ) := sum_le_sum fun k _ ↦ abs_le.mpr (copies_mem_Icc k ω 0)
      _ = M * 1 := by rw [sum_const, card_range, nsmul_eq_mul]
  have hint : ∀ M, Integrable (fun ω ↦ copyAverage (copies (ι := Fin 2)) M ω 0 ^ 2) model := by
    intro M
    have hmeas : Measurable (fun ω ↦ copyAverage (copies (ι := Fin 2)) M ω 0 ^ 2) := by
      have hk : ∀ k, Measurable (copies (ι := Fin 2) k) := fun k ↦
        measurable_signVec.comp (measurable_pi_apply k)
      unfold copyAverage
      fun_prop
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    have := hbound M ω
    nlinarith [abs_nonneg (copyAverage (copies (ι := Fin 2)) M ω 0)]
  exact integral_convex_copyAverage_succ_le iIndepFun_copies identDistrib_copies hconv hN
    (hint N) (hint (N + 1))

end MathlibExtTest.Probability.MeansOfMoreCopies
