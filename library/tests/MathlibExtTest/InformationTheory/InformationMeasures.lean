/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.InformationMeasures
public import MathlibExt.InformationTheory.ChannelCapacity
import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy

@[expose] public section

/-!
# Tests for finite information measures
-/

set_option autoImplicit false

open MeasureTheory Real InformationTheory
open scoped ENNReal NNReal

namespace MathlibExtTest.InformationTheory.InformationMeasures
#print axioms shannonEntropy_eq_binEntropy_div_log_two
#print axioms shannonEntropy_eq_qaryEntropy_div_log_two
#print axioms shannonEntropy_le_logb_card
#print axioms shannonEntropy_eq_logb_card_iff
#print axioms shannonEntropy_eq_zero_iff
#print axioms klDiv_toMeasure_eq_top_iff
#print axioms klDiv_toMeasure_eq_ofReal_sum
#print axioms klDiv_toMeasure_eq_zero_iff
#print axioms finiteMutualInformation_eq_toReal_klDiv_div_log_two
#print axioms finiteMutualInformation_eq_sub_finiteConditionalEntropy
#print axioms finiteMutualInformation_nonneg

open scoped BigOperators

/-- The natural log of two is positive. -/
theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- The natural log of two is nonzero. -/
theorem log_two_ne_zero : Real.log 2 ≠ 0 := ne_of_gt log_two_pos

/-- Log base two of the two element card is one. -/
theorem logb_two_card_bool : Real.logb 2 (Fintype.card Bool) = 1 := by
  rw [Fintype.card_bool, Nat.cast_ofNat]
  exact Real.logb_self_eq_one (by norm_num)

/-- Fair coin as the uniform law on two outcomes. -/
noncomputable def fair : PMF Bool := PMF.uniformFintype Bool

/-- Every fair coin outcome has real mass one half. -/
theorem fair_toReal (b : Bool) : (fair b).toReal = 1 / 2 := by
  unfold fair
  rw [PMF.uniformFintype_apply, Fintype.card_bool]
  simp

/-- Fair coin outcomes have nonzero mass. -/
theorem fair_ne_zero (b : Bool) : fair b ≠ 0 := by
  intro h
  have h2 := fair_toReal b
  rw [h] at h2
  have hz : (0 : ℝ≥0∞).toReal = 0 := by simp
  rw [hz] at h2
  norm_num at h2

/-- Fair coin entropy is one bit via binary entropy. -/
theorem fair_entropy_bin : shannonEntropy fair = 1 := by
  rw [shannonEntropy_eq_binEntropy_div_log_two, fair_toReal,
    show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
  exact div_self log_two_ne_zero

/-- Fair coin entropy is one bit via uniformity. -/
theorem fair_entropy_uniform : shannonEntropy fair = 1 := by
  have hU := (shannonEntropy_eq_logb_card_iff fair).mpr rfl
  rw [logb_two_card_bool] at hU
  exact hU

/-- Fair coin binary entropy in nats is log two. -/
theorem fair_nats_value : Real.binEntropy (fair true).toReal = Real.log 2 := by
  rw [fair_toReal, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]

/-- Biased coin with masses one quarter and three quarters. -/
noncomputable def biased : PMF Bool :=
  PMF.ofFintype (fun b => ↑(cond b (1 / 4 : ℝ≥0) (3 / 4 : ℝ≥0))) (by
    rw [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, ← ENNReal.coe_add]
    have hNN : (1 / 4 + 3 / 4 : ℝ≥0) = 1 := by norm_num
    rw [hNN]
    simp)

/-- Biased coin has real mass one quarter at true. -/
theorem biased_toReal_true : (biased true).toReal = 1 / 4 := by
  unfold biased
  rw [PMF.ofFintype_apply, Bool.cond_true]
  simp

/-- Biased coin entropy in bits via binary entropy. -/
theorem biased_entropy_value :
    shannonEntropy biased = Real.binEntropy (1 / 4) / Real.log 2 := by
  rw [shannonEntropy_eq_binEntropy_div_log_two, biased_toReal_true]

/-- Biased coin entropy is below one bit. -/
theorem biased_entropy_lt_one : shannonEntropy biased < 1 := by
  have hle : shannonEntropy biased ≤ 1 := by
    calc shannonEntropy biased ≤ Real.logb 2 (Fintype.card Bool) :=
        shannonEntropy_le_logb_card biased
      _ = 1 := logb_two_card_bool
  refine lt_of_le_of_ne hle ?_
  intro hcon
  have hEq : shannonEntropy biased = Real.logb 2 (Fintype.card Bool) := by
    rw [hcon, logb_two_card_bool]
  have hunif := (shannonEntropy_eq_logb_card_iff biased).mp hEq
  have hMass := congrArg (fun p => (p true).toReal) hunif
  rw [biased_toReal_true] at hMass
  have hU : ((PMF.uniformFintype Bool) true).toReal = 1 / 2 := fair_toReal true
  rw [hU] at hMass
  norm_num at hMass

/-- Three letter law with masses one half and one quarter. -/
noncomputable def tri : PMF (Fin 3) :=
  PMF.ofFintype (fun i => ↑(if i = 0 then (1 / 2 : ℝ≥0) else (1 / 4 : ℝ≥0))) (by
    rw [Fin.sum_univ_three, ite_eq_left rfl]
    rw [ite_eq_right (show (1 : Fin 3) ≠ 0 by decide)]
    rw [ite_eq_right (show (2 : Fin 3) ≠ 0 by decide)]
    rw [← ENNReal.coe_add, ← ENNReal.coe_add]
    have hNN : ((1 / 2 + 1 / 4 : ℝ≥0) + 1 / 4 : ℝ≥0) = 1 := by norm_num
    rw [hNN]
    simp)

/-- Three letter law has real mass one half at zero. -/
theorem tri_toReal_zero : (tri 0).toReal = 1 / 2 := by
  unfold tri
  rw [PMF.ofFintype_apply, ite_eq_left rfl]
  simp

/-- Three letter law has real mass one quarter off zero. -/
theorem tri_toReal_ne_zero {a : Fin 3} (ha : a ≠ 0) : (tri a).toReal = 1 / 4 := by
  unfold tri
  rw [PMF.ofFintype_apply, ite_eq_right ha]
  simp

/-- Three letter edge law with masses zero and one half. -/
noncomputable def triEdge : PMF (Fin 3) :=
  PMF.ofFintype (fun i => ↑(if i = 0 then (0 : ℝ≥0) else (1 / 2 : ℝ≥0))) (by
    rw [Fin.sum_univ_three, ite_eq_left rfl]
    rw [ite_eq_right (show (1 : Fin 3) ≠ 0 by decide)]
    rw [ite_eq_right (show (2 : Fin 3) ≠ 0 by decide)]
    rw [← ENNReal.coe_add, ← ENNReal.coe_add]
    have hNN : ((0 + 1 / 2 : ℝ≥0) + 1 / 2 : ℝ≥0) = 1 := by norm_num
    rw [hNN]
    simp)

/-- Edge law has real mass zero at zero. -/
theorem triEdge_toReal_zero : (triEdge 0).toReal = 0 := by
  unfold triEdge
  rw [PMF.ofFintype_apply, ite_eq_left rfl]
  simp

/-- Edge law has real mass one half off zero. -/
theorem triEdge_toReal_ne_zero {a : Fin 3} (ha : a ≠ 0) :
    (triEdge a).toReal = 1 / 2 := by
  unfold triEdge
  rw [PMF.ofFintype_apply, ite_eq_right ha]
  simp

/-- Qary entropy at three letters and one half in nats. -/
theorem qaryEntropy_three_half :
    Real.qaryEntropy 3 (1 / 2) = 3 / 2 * Real.log 2 := by
  unfold Real.qaryEntropy
  norm_num
  rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
  ring

/-- Three letter law entropy is three halves in bits. -/
theorem tri_entropy : shannonEntropy tri = 3 / 2 := by
  have h0 : (tri 0).toReal = 1 - 1 / 2 := by
    rw [tri_toReal_zero]
    norm_num
  have h1 : ∀ a, a ≠ 0 →
      (tri a).toReal = (1 / 2) / ((Fintype.card (Fin 3) : ℝ) - 1) := by
    intro a ha
    rw [tri_toReal_ne_zero ha, Fintype.card_fin]
    norm_num
  have hMain := shannonEntropy_eq_qaryEntropy_div_log_two tri 0 h0 h1
  rw [Fintype.card_fin] at hMain
  rw [hMain, qaryEntropy_three_half, div_eq_iff log_two_ne_zero]

/-- Edge law entropy is one bit. -/
theorem triEdge_entropy : shannonEntropy triEdge = 1 := by
  have h0 : (triEdge 0).toReal = 1 - 1 := by
    rw [triEdge_toReal_zero]
    norm_num
  have h1 : ∀ a, a ≠ 0 →
      (triEdge a).toReal = 1 / ((Fintype.card (Fin 3) : ℝ) - 1) := by
    intro a ha
    rw [triEdge_toReal_ne_zero ha, Fintype.card_fin]
    norm_num
  have hMain := shannonEntropy_eq_qaryEntropy_div_log_two triEdge 0 h0 h1
  rw [Fintype.card_fin] at hMain
  have hq1 : Real.qaryEntropy 3 1 = Real.log 2 := by
    rw [Real.qaryEntropy_one]
    norm_num
  rw [hMain, hq1]
  exact div_self log_two_ne_zero

/-- Real masses of a Bool law sum to one. -/
theorem bool_toReal_add (r : PMF Bool) :
    (r true).toReal + (r false).toReal = 1 := by
  have hsum : (∑ b, r b) = 1 := by
    have h := r.tsum_coe
    rwa [tsum_fintype] at h
  have hfin : ∀ b ∈ (Finset.univ : Finset Bool), r b ≠ ⊤ := by
    intro b _
    exact ne_of_lt (lt_of_le_of_lt (r.coe_le_one b) ENNReal.one_lt_top)
  have hreal := ENNReal.toReal_sum hfin
  rw [hsum, ENNReal.toReal_one, Fintype.sum_bool] at hreal
  exact hreal.symm

/-- Binary and two letter qary routes agree on Bool laws. -/
theorem bridge_entropy (r : PMF Bool) :
    Real.qaryEntropy (Fintype.card Bool) (r true).toReal / Real.log 2 =
      Real.binEntropy (r true).toReal / Real.log 2 := by
  have hTot := bool_toReal_add r
  have h0 : (r false).toReal = 1 - (r true).toReal := by
    rw [← hTot]
    ring
  have h1 : ∀ a, a ≠ false →
      (r a).toReal = (r true).toReal / ((Fintype.card Bool : ℝ) - 1) := by
    intro a ha
    cases a
    · exact absurd rfl ha
    · rw [Fintype.card_bool]
      norm_num
  have hBin := shannonEntropy_eq_binEntropy_div_log_two r
  have hQary := shannonEntropy_eq_qaryEntropy_div_log_two r false h0 h1
  rw [hBin] at hQary
  exact hQary.symm

/-- Point mass at true has real mass one at true. -/
theorem pure_true_toReal_true : ((PMF.pure true) true).toReal = 1 := by
  rw [PMF.pure_apply, ite_eq_left rfl]
  simp

/-- Point mass at true has real mass zero at false. -/
theorem pure_true_toReal_false : ((PMF.pure true) false).toReal = 0 := by
  rw [PMF.pure_apply, ite_eq_right (by decide : (false : Bool) ≠ true)]
  simp

/-- Point mass at true vanishes at false. -/
theorem pure_true_apply_false : (PMF.pure true) false = 0 := by
  rw [PMF.pure_apply, ite_eq_right (by decide : (false : Bool) ≠ true)]

/-- Divergence from point mass to fair coin in nats. -/
theorem klDiv_pure_fair :
    klDiv (PMF.pure true).toMeasure fair.toMeasure =
      ENNReal.ofReal (Real.log 2) := by
  have hpq : ∀ a, fair a = 0 → (PMF.pure true) a = 0 := by
    intro a ha
    exact absurd ha (fair_ne_zero a)
  rw [klDiv_toMeasure_eq_ofReal_sum hpq]
  congr 1
  simp only [Fintype.sum_bool, pure_true_toReal_true, pure_true_toReal_false,
    fair_toReal]
  norm_num

/-- Divergence from fair coin to point mass is infinite. -/
theorem klDiv_fair_pure_top :
    klDiv fair.toMeasure (PMF.pure true).toMeasure = ∞ := by
  rw [klDiv_toMeasure_eq_top_iff]
  exact ⟨false, pure_true_apply_false, fair_ne_zero false⟩

/-- Biased and fair coins have nonzero divergence. -/
theorem klDiv_biased_fair_ne_zero :
    klDiv biased.toMeasure fair.toMeasure ≠ 0 := by
  intro hcon
  rw [klDiv_toMeasure_eq_zero_iff] at hcon
  have hMass := congrArg (fun p => (p true).toReal) hcon
  rw [biased_toReal_true, fair_toReal] at hMass
  norm_num at hMass

/-- Fair coin has zero self divergence. -/
theorem klDiv_fair_fair : klDiv fair.toMeasure fair.toMeasure = 0 := by
  exact (klDiv_toMeasure_eq_zero_iff).mpr rfl

/-- Uniform three letter entropy is log base two of three. -/
theorem uniform_fin3_entropy :
    shannonEntropy (PMF.uniformFintype (Fin 3)) = Real.logb 2 3 := by
  have hU := (shannonEntropy_eq_logb_card_iff
    (PMF.uniformFintype (Fin 3))).mpr rfl
  simpa [Fintype.card_fin] using hU

/-- Zero entropy Bool laws are point masses. -/
theorem bool_zero_entropy_classify (p : PMF Bool) (h : shannonEntropy p = 0) :
    p = PMF.pure true ∨ p = PMF.pure false := by
  obtain ⟨a, rfl⟩ := (shannonEntropy_eq_zero_iff p).mp h
  cases a
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Fair coin entropy is nonzero. -/
theorem fair_entropy_ne_zero : shannonEntropy fair ≠ 0 := by
  rw [fair_entropy_bin]
  exact one_ne_zero

/-- Entropy bound restated for any finite alphabet. -/
theorem entropy_bound_restate {α : Type*} [Fintype α] (p : PMF α) :
    shannonEntropy p ≤ Real.logb 2 (Fintype.card α) :=
  shannonEntropy_le_logb_card p

/-- With uniform input, binary symmetric channel output marginal is uniform. -/
theorem bsc_snd_marginal {δ : ℝ≥0∞} (hδ : δ ≤ 1) :
    (bscJoint δ hδ (PMF.uniformFintype (Fin 2))).map Prod.snd =
      PMF.uniformFintype (Fin 2) := by
  apply PMF.ext
  rw [Fin.forall_fin_two]
  constructor
  · rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    simp
    simp only [bscJoint_apply_uniform]
    simp
    rw [← mul_add, tsub_add_cancel_of_le hδ, mul_one]
  · rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    simp
    simp only [bscJoint_apply_uniform]
    simp
    rw [← mul_add, add_comm δ (1 - δ), tsub_add_cancel_of_le hδ, mul_one]

/-- Divergence to product marginals for the symmetric channel with uniform input. -/
theorem bsc_klDiv_toReal {δ : ℝ≥0∞} (hδ : δ ≤ 1) :
    (klDiv (bscJoint δ hδ (PMF.uniformFintype (Fin 2))).toMeasure
      (((bscJoint δ hδ (PMF.uniformFintype (Fin 2))).map Prod.fst).toMeasure.prod
        ((bscJoint δ hδ (PMF.uniformFintype (Fin 2))).map Prod.snd).toMeasure)).toReal
      = Real.log 2 - Real.binEntropy δ.toReal := by
  have hMI := bsc_finiteMutualInformation_uniform hδ
  have hKL := finiteMutualInformation_eq_toReal_klDiv_div_log_two
    (bscJoint δ hδ (PMF.uniformFintype (Fin 2)))
  rw [hMI] at hKL
  have h2 := congrArg (fun x => x * Real.log 2) hKL
  simp only [sub_mul, one_mul, div_mul_cancel₀ _ log_two_ne_zero] at h2
  exact h2.symm

/-- Noiseless divergence to product with uniform input is log two in nats. -/
theorem bsc_noiseless_klDiv_toReal (hδ : (0 : ℝ≥0∞) ≤ 1) :
    (klDiv (bscJoint 0 hδ (PMF.uniformFintype (Fin 2))).toMeasure
      (((bscJoint 0 hδ (PMF.uniformFintype (Fin 2))).map Prod.fst).toMeasure.prod
        ((bscJoint 0 hδ (PMF.uniformFintype (Fin 2))).map Prod.snd).toMeasure)).toReal
      = Real.log 2 := by
  have hMain := bsc_klDiv_toReal hδ
  rw [hMain]
  simp

/-- Noiseless symmetric channel mutual information with uniform input is one bit. -/
theorem bsc_noiseless_mi (hδ : (0 : ℝ≥0∞) ≤ 1) :
    finiteMutualInformation (bscJoint 0 hδ (PMF.uniformFintype (Fin 2))) = 1 := by
  have hMI := bsc_finiteMutualInformation_uniform hδ
  rw [hMI]
  simp

/-- Symmetric channel conditional entropy in bits with uniform input. -/
theorem bsc_condEntropy {δ : ℝ≥0∞} (hδ : δ ≤ 1) :
    finiteConditionalEntropy (bscJoint δ hδ (PMF.uniformFintype (Fin 2))) =
      Real.binEntropy δ.toReal / Real.log 2 := by
  have hSub := finiteMutualInformation_eq_sub_finiteConditionalEntropy
    (bscJoint δ hδ (PMF.uniformFintype (Fin 2)))
  have hMI := bsc_finiteMutualInformation_uniform hδ
  have hSnd : shannonEntropy
      ((bscJoint δ hδ (PMF.uniformFintype (Fin 2))).map Prod.snd) = 1 := by
    rw [bsc_snd_marginal hδ]
    have hU := (shannonEntropy_eq_logb_card_iff
      (PMF.uniformFintype (Fin 2))).mpr rfl
    have hcard : ((Fintype.card (Fin 2) : ℕ) : ℝ) = 2 := by
      rw [Fintype.card_fin, Nat.cast_ofNat]
    have hlog : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
    rw [hcard, hlog] at hU
    exact hU
  rw [hMI, hSnd] at hSub
  have h4 := congrArg (fun x => (1 : ℝ) - x) hSub
  simp only [sub_sub_cancel] at h4
  exact h4.symm

/-- Symmetric channel conditional entropy at one half with uniform input is one. -/
theorem bsc_condEntropy_half (hδ : (1 / 2 : ℝ≥0∞) ≤ 1) :
    finiteConditionalEntropy
        (bscJoint (1 / 2 : ℝ≥0∞) hδ (PMF.uniformFintype (Fin 2))) = 1 := by
  have hMain := bsc_condEntropy hδ
  rw [hMain]
  have hToReal : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by simp
  rw [hToReal, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
  exact div_self log_two_ne_zero

/-- Fair bit paired with a constant second coordinate. -/
noncomputable def constY : PMF (Bool × Fin 1) :=
  (PMF.uniformFintype Bool).map fun b => (b, 0)

/-- First marginal of the paired law is the uniform bit. -/
theorem constY_map_fst : constY.map Prod.fst = PMF.uniformFintype Bool := by
  unfold constY
  rw [PMF.map_comp]
  have hComp : Prod.fst ∘ (fun b : Bool => (b, (0 : Fin 1))) = id := rfl
  rw [hComp, PMF.map_id]

/-- Second marginal of the paired law is the point mass. -/
theorem constY_map_snd : constY.map Prod.snd = PMF.pure 0 := by
  unfold constY
  rw [PMF.map_comp]
  have hComp : Prod.snd ∘ (fun b : Bool => (b, (0 : Fin 1)))
      = Function.const Bool (0 : Fin 1) := rfl
  rw [hComp]
  exact PMF.map_const _ _

/-- Paired law joint entropy is one bit. -/
theorem constY_joint_entropy : shannonEntropy constY = 1 := by
  have hmap : constY = (PMF.uniformFintype Bool).map fun a => (a, (0 : Fin 1)) := rfl
  rw [hmap, shannonEntropy_map_prod_singleton]
  have hU := (shannonEntropy_eq_logb_card_iff (PMF.uniformFintype Bool)).mpr rfl
  rw [logb_two_card_bool] at hU
  exact hU

/-- Paired law first marginal entropy is one bit. -/
theorem constY_fst_entropy : shannonEntropy (constY.map Prod.fst) = 1 := by
  rw [constY_map_fst]
  have hU := (shannonEntropy_eq_logb_card_iff
    (PMF.uniformFintype Bool)).mpr rfl
  rw [logb_two_card_bool] at hU
  exact hU

/-- Paired law second marginal entropy is zero bits. -/
theorem constY_snd_entropy : shannonEntropy (constY.map Prod.snd) = 0 := by
  rw [constY_map_snd]
  exact (shannonEntropy_eq_zero_iff (PMF.pure 0)).mpr ⟨0, rfl⟩

/-- Paired law mutual information vanishes. -/
theorem constY_mi : finiteMutualInformation constY = 0 := by
  rw [finiteMutualInformation_eq, constY_fst_entropy, constY_snd_entropy,
    constY_joint_entropy]
  norm_num

/-- Paired law conditional entropy vanishes. -/
theorem constY_cond_entropy : finiteConditionalEntropy constY = 0 := by
  have hSub := finiteMutualInformation_eq_sub_finiteConditionalEntropy constY
  rw [constY_mi, constY_snd_entropy] at hSub
  simpa using hSub.symm

/-- Swapped paired law conditional entropy is one bit. -/
theorem constY_swap_cond_entropy : finiteConditionalEntropy (constY.map Prod.swap) = 1 := by
  have hcard : Fintype.card (Fin 1 × Bool) = 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, one_mul]
  have hswapU : constY.map Prod.swap = PMF.uniformFintype (Fin 1 × Bool) := by
    apply PMF.ext
    intro x
    obtain ⟨i, b⟩ := x
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hLHS : ((PMF.uniformFintype Bool).map fun b => ((0 : Fin 1), b)) (0, b)
        = PMF.uniformFintype Bool b := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
      cases b <;> simp
    have hfun : Prod.swap ∘ (fun b : Bool => (b, (0 : Fin 1)))
        = fun b => ((0 : Fin 1), b) := rfl
    unfold constY
    rw [PMF.map_comp, hfun, hLHS, PMF.uniformFintype_apply,
      PMF.uniformFintype_apply, Fintype.card_bool, hcard]
  have hjoint : shannonEntropy (constY.map Prod.swap) = 1 := by
    rw [hswapU]
    have hU := (shannonEntropy_eq_logb_card_iff
      (PMF.uniformFintype (Fin 1 × Bool))).mpr rfl
    have hlog : Real.logb 2 (Fintype.card (Fin 1 × Bool)) = 1 := by
      rw [hcard, Nat.cast_ofNat]
      exact Real.logb_self_eq_one (by norm_num)
    rw [hlog] at hU
    exact hU
  have hfst : shannonEntropy ((constY.map Prod.swap).map Prod.fst) = 0 := by
    have hfst_eq : (constY.map Prod.swap).map Prod.fst = PMF.pure 0 := by
      rw [PMF.map_comp]
      exact constY_map_snd
    rw [hfst_eq]
    exact (shannonEntropy_eq_zero_iff (PMF.pure 0)).mpr ⟨0, rfl⟩
  have hchain := shannonEntropy_eq_add_finiteConditionalEntropy (constY.map Prod.swap)
  rw [hjoint, hfst] at hchain
  simpa using hchain.symm

/-- Mutual information is nonnegative at the paired law. -/
theorem constY_mi_nonneg : 0 ≤ finiteMutualInformation constY :=
  finiteMutualInformation_nonneg constY

end MathlibExtTest.InformationTheory.InformationMeasures
