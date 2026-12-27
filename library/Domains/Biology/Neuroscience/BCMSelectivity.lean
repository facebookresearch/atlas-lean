/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.BCMRule
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FinCases
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Selectivity fixed points of the adiabatic two-input BCM rule

`adiabatic_two_input_selectivity` gives the two-input response dynamics and Jacobian,
classifies the four nonnegative equilibria, and proves instability at the origin and the
non-selective response and local asymptotic stability at both selective responses.
-/

@[expose] public section

namespace WantedExt.Biology.BCMSelectivityWanted

open MeasureTheory Matrix Filter Topology
open scoped NNReal
open WantedExt.Biology.BCMRuleWanted

def IsForwardResponseSolution (F : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (a : Fin 2 → ℝ) (x : ℝ → Fin 2 → ℝ) : Prop :=
  x 0 = a ∧ ∀ t ∈ Set.Ici 0,
    HasDerivWithinAt x (F (x t)) (Set.Ici 0) t

def IsLocallyAsymptoticallyStable (F : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (e : Fin 2 → ℝ) : Prop :=
  (∃ r : ℝ, 0 < r ∧ ∀ a : Fin 2 → ℝ, ‖a - e‖ < r →
    (∃ x, IsForwardResponseSolution F a x) ∧
      ∀ x, IsForwardResponseSolution F a x → Tendsto x atTop (𝓝 e)) ∧
  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ a : Fin 2 → ℝ, ‖a - e‖ < δ →
      ∀ x, IsForwardResponseSolution F a x →
        ∀ t ∈ Set.Ici 0, ‖x t - e‖ < ε)

private abbrev Response := Fin 2 → ℝ

private noncomputable def threshold (p₁ p₂ v₀ : ℝ) (v : Response) : ℝ :=
  (p₁ * v 0 ^ 2 + p₂ * v 1 ^ 2) / v₀

private noncomputable def field (p₁ p₂ v₀ τw : ℝ) (v : Response) (k : Fin 2) : ℝ :=
  ![p₁, p₂] k * modification (v k) (threshold p₁ p₂ v₀ v) / τw

private noncomputable def jacobian (p₁ p₂ v₀ τw : ℝ) (v : Response) :
    Matrix (Fin 2) (Fin 2) ℝ := fun j k =>
  (if j = k then ![p₁, p₂] j * (2 * v j - threshold p₁ p₂ v₀ v) / τw else 0) -
    2 * ![p₁, p₂] j * ![p₁, p₂] k * v j * v k / (τw * v₀)

private theorem contDiff_field (p₁ p₂ v₀ τw : ℝ) :
    ContDiff ℝ 1 (field p₁ p₂ v₀ τw) := by
  unfold field modification threshold
  fun_prop

private theorem hasFDerivAt_field (p₁ p₂ v₀ τw : ℝ) (v : Response) :
    HasFDerivAt (field p₁ p₂ v₀ τw) (jacobian p₁ p₂ v₀ τw v).toLin'.toContinuousLinearMap v := by
  let d (i : Fin 2) := hasFDerivAt_apply (𝕜 := ℝ) i v
  have dθ := ((((d 0).pow 2).const_mul p₁).add (((d 1).pow 2).const_mul p₂)).mul_const v₀⁻¹
  apply hasFDerivAt_pi'.2
  intro j
  have dj := (((d j).mul ((d j).sub dθ)).const_mul (![p₁, p₂] j)).mul_const τw⁻¹
  simp only [field, modification, threshold, div_eq_mul_inv]
  convert dj using 1
  ext w
  change (jacobian p₁ p₂ v₀ τw v *ᵥ w) j = _
  fin_cases j <;>
    simp [jacobian, threshold, mulVec, dotProduct, Fin.sum_univ_two, div_eq_mul_inv] <;> ring

private theorem threshold_equilibria {p₁ p₂ v₀ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : p₁ + p₂ = 1) (hv₀ : 0 < v₀) :
    threshold p₁ p₂ v₀ ![v₀, v₀] = v₀ ∧
    threshold p₁ p₂ v₀ ![v₀ / p₁, 0] = v₀ / p₁ ∧
    threshold p₁ p₂ v₀ ![0, v₀ / p₂] = v₀ / p₂ := by
  have halg (p : ℝ) (h : p ≠ 0) : p * (v₀ / p) ^ 2 / v₀ = v₀ / p := by
    field_simp
  refine ⟨?_, by simpa [threshold] using halg p₁ hp₁.ne',
    by simpa [threshold] using halg p₂ hp₂.ne'⟩
  simp only [threshold, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← add_mul, hp, one_mul, pow_two, mul_div_cancel_right₀ _ hv₀.ne']

private theorem field_eq_zero_iff {p₁ p₂ v₀ τw : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : p₁ + p₂ = 1) (hv₀ : 0 < v₀) (hτw : 0 < τw)
    (v : Response) :
    field p₁ p₂ v₀ τw v = 0 ↔ v = 0 ∨ v = ![v₀, v₀] ∨
      v = ![v₀ / p₁, 0] ∨ v = ![0, v₀ / p₂] := by
  obtain ⟨hn, hs₁, hs₂⟩ := threshold_equilibria hp₁ hp₂ hp hv₀
  constructor
  · intro hz
    have hcoord (k : Fin 2) : v k = 0 ∨ v k = threshold p₁ p₂ v₀ v := by
      have hpk : ![p₁, p₂] k ≠ 0 := by fin_cases k <;> simp [hp₁.ne', hp₂.ne']
      have he := congrFun hz k
      simpa [field, modification, hτw.ne', hpk, mul_eq_zero, sub_eq_zero] using he
    have hroot (p a : ℝ) (hpa : p ≠ 0) (ha : a ≠ 0) (h : a = p * a ^ 2 / v₀) :
        a = v₀ / p := by
      have hh : a * (p * a - v₀) = 0 := by
        have h' := (eq_div_iff hv₀.ne').1 h
        linear_combination -h'
      exact (eq_div_iff hpa).2 (by linarith [(mul_eq_zero.1 hh).resolve_left ha])
    by_cases h₀ : v 0 = 0
    · by_cases h₁ : v 1 = 0
      · left
        funext k
        fin_cases k <;> assumption
      · right; right; right
        have hr := (hcoord 1).resolve_left h₁
        have he := hroot p₂ (v 1) hp₂.ne' h₁ (by simpa [threshold, h₀] using hr)
        funext k
        fin_cases k <;> simp [h₀, he]
    · by_cases h₁ : v 1 = 0
      · right; right; left
        have hr := (hcoord 0).resolve_left h₀
        have he := hroot p₁ (v 0) hp₁.ne' h₀ (by simpa [threshold, h₁] using hr)
        funext k
        fin_cases k <;> simp [h₁, he]
      · right; left
        have hr := (hcoord 0).resolve_left h₀
        have he : v 1 = v 0 := ((hcoord 1).resolve_left h₁).trans hr.symm
        have he₀ : v 0 = v₀ := by
          simp only [threshold, he, ← add_mul, hp, one_mul] at hr
          simpa using hroot 1 (v 0) one_ne_zero h₀ (by simpa using hr)
        funext k
        fin_cases k <;> simp [he, he₀]
  · rintro (rfl | rfl | rfl | rfl) <;>
      funext k <;> fin_cases k <;> simp [field, hn, hs₁, hs₂, modification]

private theorem response_threshold_field (μ : Measure (Fin 2)) [IsProbabilityMeasure μ]
    (u : Fin 2 → Response) (p₁ p₂ v₀ τw : ℝ) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hμ₁ : μ {0} = ENNReal.ofReal p₁) (hμ₂ : μ {1} = ENNReal.ofReal p₂)
    (horth : ∀ j k : Fin 2, response (u j) (u k) = if j = k then 1 else 0)
    (w : Response) :
    quasiSteadyThreshold μ u v₀ w = threshold p₁ p₂ v₀ (fun k => response w (u k)) ∧
      (fun k => response (weightField μ u τw w (quasiSteadyThreshold μ u v₀ w)) (u k)) =
        field p₁ p₂ v₀ τw (fun k => response w (u k)) := by
  have havg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : Fin 2 → E) :
      ∫ k, f k ∂μ = p₁ • f 0 + p₂ • f 1 := by
    rw [integral_fintype (Integrable.of_finite), Fin.sum_univ_two]
    simp [Measure.real, hμ₁, hμ₂, hp₁.le, hp₂.le]
  have hθ : quasiSteadyThreshold μ u v₀ w = threshold p₁ p₂ v₀ (fun k => response w (u k)) := by
    rw [quasiSteadyThreshold, havg (fun k => response w (u k) ^ 2)]
    rfl
  refine ⟨hθ, ?_⟩
  funext k
  rw [weightField, havg]
  have horth' (j k : Fin 2) : u j ⬝ᵥ u k = if j = k then 1 else 0 := horth j k
  simp only [hθ, smul_smul, response, smul_dotProduct, add_dotProduct, horth']
  fin_cases k <;> simp [field, div_eq_mul_inv] <;> ring

private theorem bounded_lipschitz_forward {F : Response → Response} {K B : ℝ≥0}
    (hF : LipschitzWith K F) (hB : ∀ v, ‖F v‖ ≤ B) (a : Response) :
    ∃ x, IsForwardResponseSolution F a x := by
  -- Solve on bounded time intervals and use uniqueness to glue the solutions.
  have hex (T : ℝ) (hT : 0 ≤ T) :
      ∃ x : ℝ → Response, x 0 = a ∧ ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt x (F (x t)) (Set.Icc 0 T) t := by
    let t₀ : Set.Icc 0 T := ⟨0, le_rfl, hT⟩
    let r : ℝ≥0 := ⟨(B : ℝ) * T, mul_nonneg B.coe_nonneg hT⟩
    have hp : IsPicardLindelof (fun _ => F) t₀ a r 0 B K := by
      apply IsPicardLindelof.of_time_independent (fun v _ => hB v) hF.lipschitzOnWith
      simp only [t₀, sub_zero, sub_self, max_eq_left hT, NNReal.coe_zero]
      exact le_of_eq rfl
    exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose y hy₀ hy using hex
  have agree {T U : ℝ} (hT : 0 ≤ T) (hU : 0 ≤ U) :
      Set.EqOn (y T hT) (y U hU) (Set.Icc 0 (min T U)) := by
    have hleft : Set.Icc 0 (min T U) ⊆ Set.Icc 0 T :=
      Set.Icc_subset_Icc_right (min_le_left _ _)
    have hright : Set.Icc 0 (min T U) ⊆ Set.Icc 0 U :=
      Set.Icc_subset_Icc_right (min_le_right _ _)
    have cont {z : ℝ → Response} {V : ℝ} (hV : Set.Icc 0 (min T U) ⊆ Set.Icc 0 V)
        (hz : ∀ t ∈ Set.Icc 0 V, HasDerivWithinAt z (F (z t)) (Set.Icc 0 V) t) :
        ContinuousOn z (Set.Icc 0 (min T U)) :=
      fun t ht => (hz t (hV ht)).continuousWithinAt.mono hV
    have deriv {z : ℝ → Response} {V : ℝ} (hV : min T U ≤ V)
        (hz : ∀ t ∈ Set.Icc 0 V, HasDerivWithinAt z (F (z t)) (Set.Icc 0 V) t)
        (t : ℝ) (ht : t ∈ Set.Ico 0 (min T U)) :
        HasDerivWithinAt z (F (z t)) (Set.Ici t) t :=
      (hz t ⟨ht.1, ht.2.le.trans hV⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE (ht.2.trans_le hV)) (Set.Icc_subset_Icc_left ht.1))
    exact ODE_solution_unique (v := fun _ => F) (fun _ => hF)
      (cont hleft (hy T hT)) (deriv (min_le_left _ _) (hy T hT))
      (cont hright (hy U hU)) (deriv (min_le_right _ _) (hy U hU))
      ((hy₀ T hT).trans (hy₀ U hU).symm)
  let horizon (t : ℝ) := max t 0 + 1
  have hh (t : ℝ) : 0 ≤ horizon t := by unfold horizon; linarith [le_max_right t 0]
  let x (t : ℝ) := y (horizon t) (hh t) t
  have heq (T : ℝ) (hT : 0 ≤ T) : Set.EqOn x (y T hT) (Set.Icc 0 T) := by
    intro t ht
    exact agree (hh t) hT ⟨ht.1, le_min (by unfold horizon; linarith [le_max_left t 0]) ht.2⟩
  refine ⟨x, hy₀ _ _, fun t ht => ?_⟩
  have ht' : t < horizon t := by unfold horizon; linarith [le_max_left t 0]
  have hmem : Set.Icc 0 (horizon t) ∈ 𝓝[Set.Ici 0] t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ht')]
      with z hz₁ hz₂ using ⟨hz₁, hz₂⟩
  have hdt := hy _ (hh t) t ⟨ht, ht'.le⟩
  exact (hdt.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq_of_mem
    (eventually_of_mem hmem (fun _ hz => heq _ (hh t) hz)) ht

private theorem forward_exists {p₁ p₂ v₀ τw : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hv₀ : 0 < v₀) (hτw : 0 < τw) (a : Response) :
    ∃ x, IsForwardResponseSolution (field p₁ p₂ v₀ τw) a x := by
  let M := max ‖a‖ (max (v₀ / p₁) (v₀ / p₂)) + 1
  have hmax : max ‖a‖ (max (v₀ / p₁) (v₀ / p₂)) < M := lt_add_one _
  have haM := (le_max_left ‖a‖ (max (v₀ / p₁) (v₀ / p₂))).trans_lt hmax
  have hrest := (le_max_right ‖a‖ (max (v₀ / p₁) (v₀ / p₂))).trans_lt hmax
  have hM : 0 < M := (norm_nonneg a).trans_lt haM
  have hm₁ : v₀ / p₁ < M := (le_max_left _ _).trans_lt hrest
  have hm₂ : v₀ / p₂ < M := (le_max_right _ _).trans_lt hrest
  let lo : Response := fun _ => -M
  let hi : Response := fun _ => M
  have ha : a ∈ Set.Icc lo hi := by
    have h (i : Fin 2) : |a i| ≤ M := (norm_le_pi_norm a i).trans haM.le
    exact ⟨fun i => (abs_le.1 (h i)).1, fun i => (abs_le.1 (h i)).2⟩
  let F := field p₁ p₂ v₀ τw
  have hF : ContDiff ℝ 1 F := contDiff_field p₁ p₂ v₀ τw
  have hbox : IsCompact (Set.Icc lo hi) := isCompact_Icc
  obtain ⟨K, hK⟩ := hF.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hbox
  obtain ⟨B, hB⟩ := hbox.exists_bound_of_continuousOn hF.continuous.continuousOn
  have hab : -M ≤ M := by linarith
  -- Clamp the argument of the vector field to obtain a bounded, globally Lipschitz field.
  let P : Response → Response := fun v i => Set.projIcc (-M) M hab (v i)
  have hP (v : Response) : P v ∈ Set.Icc lo hi :=
    ⟨fun i => (Set.projIcc (-M) M hab (v i)).property.1,
      fun i => (Set.projIcc (-M) M hab (v i)).property.2⟩
  have hclip {v : Response} {i : Fin 2} (hv : v i ∈ Set.Icc (-M) M) : P v i = v i :=
    congrArg Subtype.val (Set.projIcc_of_mem hab hv)
  have hPid {v : Response} (hv : v ∈ Set.Icc lo hi) : P v = v :=
    funext fun i => hclip ⟨hv.1 i, hv.2 i⟩
  have hLip : LipschitzWith K (F ∘ P) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply (hK.dist_le_mul _ (hP x) _ (hP y)).trans
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    rw [dist_pi_le_iff dist_nonneg]
    intro i
    exact ((LipschitzWith.projIcc hab).dist_le_mul (x i) (y i)).trans (by
      simpa using dist_le_pi_dist x y i)
  let B' : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  obtain ⟨x, hx⟩ := bounded_lipschitz_forward (B := B') hLip
    (fun v => (hB _ (hP v)).trans (le_max_left _ _)) a
  have inward (v : Response) (i : Fin 2) :
      (v i = -M → 0 < F v i) ∧ (v i = M → F v i < 0) := by
    have hθ : 0 ≤ threshold p₁ p₂ v₀ v := by unfold threshold; positivity
    have hweight : 0 < ![p₁, p₂] i := by fin_cases i <;> assumption
    constructor
    · intro h
      dsimp only [F, field, modification]
      rw [h]
      exact div_pos (mul_pos hweight (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hM)
        (by linarith))) hτw
    · intro h
      have hθM : M < threshold p₁ p₂ v₀ v := by
        apply (lt_div_iff₀ hv₀).2
        fin_cases i
        · change v 0 = M at h
          simp only [h]
          have hm := mul_lt_mul_of_pos_left ((div_lt_iff₀ hp₁).1 hm₁) hM
          nlinarith [mul_nonneg hp₂.le (sq_nonneg (v 1))]
        · change v 1 = M at h
          simp only [h]
          have hm := mul_lt_mul_of_pos_left ((div_lt_iff₀ hp₂).1 hm₂) hM
          nlinarith [mul_nonneg hp₁.le (sq_nonneg (v 0))]
      dsimp only [F, field, modification]
      rw [h]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg hweight (mul_neg_of_pos_of_neg hM (sub_neg.mpr hθM))) hτw
  have bound {f f' : ℝ → ℝ} (hd : ∀ t ∈ Set.Ici 0, HasDerivWithinAt f (f' t) (Set.Ici 0) t)
      (h₀ : f 0 ≤ M) (hin : ∀ t ∈ Set.Ici 0, f t = M → f' t < 0)
      (t : ℝ) (ht : 0 ≤ t) : f t ≤ M :=
    image_le_of_deriv_right_lt_deriv_boundary'
      (fun z hz => (hd z hz.1).continuousWithinAt.mono Set.Icc_subset_Ici_self)
      (fun z hz => (hd z hz.1).mono (Set.Ici_subset_Ici.2 hz.1)) h₀ continuousOn_const
      (fun z _ => hasDerivWithinAt_const z _ M) (fun z hz => hin z hz.1) ⟨ht, le_rfl⟩
  have hxbox (t : ℝ) (ht : 0 ≤ t) : x t ∈ Set.Icc lo hi := by
    have hd (i : Fin 2) (z : ℝ) (hz : z ∈ Set.Ici 0) :
        HasDerivWithinAt (fun s => x s i) (F (P (x z)) i) (Set.Ici 0) z :=
      hasDerivWithinAt_pi.mp (hx.2 z hz) i
    refine ⟨fun i => neg_le.1 (bound (fun z hz => (hd i z hz).neg) ?_ ?_ t ht),
      fun i => bound (hd i) ?_ ?_ t ht⟩
    · change -x 0 i ≤ M
      rw [hx.1]
      exact neg_le.2 (ha.1 i)
    · intro z _ he
      change -x z i = M at he
      have hz : x z i = -M := by linarith
      have hmem : x z i ∈ Set.Icc (-M) M := hz.symm ▸ ⟨le_rfl, hab⟩
      exact neg_lt_zero.mpr ((inward _ i).1 ((hclip hmem).trans hz))
    · rw [hx.1]
      exact ha.2 i
    · intro z _ he
      change x z i = M at he
      have hmem : x z i ∈ Set.Icc (-M) M := he.symm ▸ ⟨hab, le_rfl⟩
      exact (inward _ i).2 ((hclip hmem).trans he)
  refine ⟨x, hx.1, fun t ht => ?_⟩
  simpa only [Function.comp_apply, hPid (hxbox t ht)] using hx.2 t ht

private theorem monotone_on_Ici {f d : ℝ → ℝ}
    (hd : ∀ t ∈ Set.Ici 0, HasDerivWithinAt f (d t) (Set.Ici 0) t)
    (hn : ∀ t ∈ Set.Ici 0, 0 ≤ d t) : MonotoneOn f (Set.Ici 0) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
    (fun t ht => hn t (interior_subset ht))

private theorem lower_of_derivative_bound {f d : ℝ → ℝ} {c : ℝ}
    (hd : ∀ t ∈ Set.Ici 0, HasDerivWithinAt f (d t) (Set.Ici 0) t)
    (hc : ∀ t ∈ Set.Ici 0, c ≤ d t) (t : ℝ) (ht : 0 ≤ t) :
    f 0 + c * t ≤ f t := by
  have hm := monotone_on_Ici (f := fun t => f t - c * t) (d := fun t => d t - c)
    (fun t ht => by
      simpa only [id_eq, mul_one] using
        (hd t ht).fun_sub ((hasDerivWithinAt_id t (Set.Ici 0)).const_mul c))
    (fun t ht => sub_nonneg.mpr (hc t ht))
  have h := hm Set.self_mem_Ici ht ht
  simp only [mul_zero, sub_zero] at h
  linarith

-- The response field is the gradient of the potential divided by the time constant.
private noncomputable def potential (p₁ p₂ v₀ : ℝ) (v : Response) : ℝ :=
  (p₁ * v 0 ^ 3 + p₂ * v 1 ^ 3) / 3 - (p₁ * v 0 ^ 2 + p₂ * v 1 ^ 2) ^ 2 / (4 * v₀)

private noncomputable def production (p₁ p₂ v₀ τw : ℝ) (v : Response) : ℝ :=
  τw * (field p₁ p₂ v₀ τw v 0 ^ 2 + field p₁ p₂ v₀ τw v 1 ^ 2)

private theorem potential_derivative {p₁ p₂ v₀ τw : ℝ} (hτw : 0 < τw)
    {a : Response} {x : ℝ → Response} (hx : IsForwardResponseSolution (field p₁ p₂ v₀ τw) a x)
    (t : ℝ) (ht : t ∈ Set.Ici 0) :
    HasDerivWithinAt (fun t => potential p₁ p₂ v₀ (x t))
      (production p₁ p₂ v₀ τw (x t)) (Set.Ici 0) t := by
  have hd k := hasDerivWithinAt_pi.mp (hx.2 t ht) k
  have hpow (n : ℕ) :=
    (((hd 0).pow n).const_mul p₁).add (((hd 1).pow n).const_mul p₂)
  convert ((hpow 3).div_const 3).fun_sub (((hpow 2).pow 2).div_const (4 * v₀)) using 1
  · funext z
    simp [potential, Pi.pow_apply]
  · norm_num [production, field, threshold, modification, Pi.pow_apply]
    field_simp
    ring

private theorem production_pos {p₁ p₂ v₀ τw : ℝ} (hτw : 0 < τw) {v : Response}
    (hv : field p₁ p₂ v₀ τw v ≠ 0) : 0 < production p₁ p₂ v₀ τw v := by
  unfold production
  apply mul_pos hτw
  by_contra! h
  apply hv
  have h₀ : field p₁ p₂ v₀ τw v 0 = 0 := by
    nlinarith [sq_nonneg (field p₁ p₂ v₀ τw v 1)]
  have h₁ : field p₁ p₂ v₀ τw v 1 = 0 := by
    nlinarith [sq_nonneg (field p₁ p₂ v₀ τw v 0)]
  funext k
  fin_cases k <;> assumption

private theorem cannot_stay_compact {V D : Response → ℝ} {x : ℝ → Response} {K : Set Response}
    (hK : IsCompact K) (hV : Continuous V) (hD : Continuous D)
    (hd : ∀ t ∈ Set.Ici 0, HasDerivWithinAt (fun t => V (x t)) (D (x t)) (Set.Ici 0) t)
    (hpos : ∀ v ∈ K, 0 < D v) (hx : ∀ t ∈ Set.Ici 0, x t ∈ K) : False := by
  have hne : K.Nonempty := ⟨x 0, hx 0 le_rfl⟩
  obtain ⟨m, hm, hmin⟩ := hK.exists_isMinOn hne hD.continuousOn
  obtain ⟨M, -, hmax⟩ := hK.exists_isMaxOn hne hV.continuousOn
  have hc := hpos m hm
  obtain ⟨T, hT⟩ := exists_gt (max 0 ((V M - V (x 0)) / D m))
  have ht : 0 ≤ T := (le_max_left _ _).trans hT.le
  have hlt := (div_lt_iff₀ hc).1 ((le_max_right _ _).trans_lt hT)
  have hg := lower_of_derivative_bound hd (fun t ht' => hmin (hx t ht')) T ht
  have hle : V (x T) ≤ V M := hmax (hx T ht)
  linarith

private theorem isolated_equilibrium {F : Response → Response} {S : Set Response}
    (hS : S.Finite) (heq : ∀ v, F v = 0 → v ∈ S) (e : Response) :
    ∃ R > 0, ∀ v ∈ Metric.closedBall e R, F v = 0 → v = e := by
  let A := S \ {e}
  have hA : IsClosed A := (hS.subset Set.sdiff_subset).isClosed
  have hn : e ∈ Aᶜ := by simp [A]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hA.isOpen_compl.mem_nhds hn)
  refine ⟨r / 2, half_pos hr, fun v hv hz => ?_⟩
  by_contra hne
  have hmem : v ∈ Metric.ball e r := (Metric.closedBall_subset_ball (half_lt_self hr)) hv
  exact hball hmem ⟨heq v hz, hne⟩

private theorem stable_of_strict_potential
    {F : Response → Response} {V D : Response → ℝ} {e : Response} {R : ℝ}
    (hR : 0 < R) (hV : Continuous V) (hD : Continuous D)
    (hd : ∀ {a x}, IsForwardResponseSolution F a x →
      ∀ t ∈ Set.Ici 0, HasDerivWithinAt (fun t => V (x t)) (D (x t)) (Set.Ici 0) t)
    (hD₀ : ∀ v, 0 ≤ D v) (hDp : ∀ v ∈ Metric.closedBall e R, v ≠ e → 0 < D v)
    (hstrict : ∀ v ∈ Metric.closedBall e R, v ≠ e → V v < V e)
    (hex : ∀ a, ∃ x, IsForwardResponseSolution F a x) :
    IsLocallyAsymptoticallyStable F e := by
  -- A potential value above its maximum on the sphere prevents a crossing.
  have trap (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
      ∃ δ > 0, ∀ {a x}, IsForwardResponseSolution F a x →
        ∀ s ≥ 0, ‖x s - e‖ < δ → ∀ t ≥ s, ‖x t - e‖ < r := by
    obtain ⟨v, hv, hm⟩ := (isCompact_sphere e r).exists_isMaxOn
      (NormedSpace.sphere_nonempty.2 hr.le) hV.continuousOn
    have hvr : dist v e = r := hv
    have hvR : v ∈ Metric.closedBall e R := hvr.le.trans hrR
    have hve : v ≠ e := by
      intro he
      rw [he, dist_self] at hvr
      exact hr.ne' hvr.symm
    have hnear : ∀ᶠ z in 𝓝 e, V v < V z :=
      hV.continuousAt.eventually (lt_mem_nhds (hstrict v hvR hve))
    obtain ⟨δ, hδ, hδV⟩ := Metric.eventually_nhds_iff.1 hnear
    refine ⟨min δ r, lt_min hδ hr, fun {a x} hx s hs hs' t ht => ?_⟩
    by_contra! hfar
    have hVc := monotone_on_Ici (hd hx) fun z _ => hD₀ (x z)
    have hcont : ContinuousOn (fun z => ‖x z - e‖) (Set.Icc s t) := by
      have hc : ContinuousOn x (Set.Icc s t) :=
        fun z hz => (hx.2 z (hs.trans hz.1)).continuousWithinAt.mono (fun _ hu => hs.trans hu.1)
      exact (hc.sub continuousOn_const).norm
    obtain ⟨u, hu, hur⟩ := intermediate_value_Icc ht hcont
      ⟨hs'.le.trans (min_le_right _ _), hfar⟩
    have hu' : x u ∈ Metric.sphere e r := by simpa only [Metric.mem_sphere, dist_eq_norm] using hur
    have hVs : V v < V (x s) := hδV (by
      rw [dist_eq_norm]
      exact hs'.trans_le (min_le_left _ _))
    exact (hVs.trans_le (hVc hs (hs.trans hu.1) hu.1)).not_ge (hm hu')
  obtain ⟨r, hr, hrstay⟩ := trap R hR le_rfl
  refine ⟨⟨r, hr, ?_⟩, ?_⟩
  · intro a ha
    refine ⟨hex a, fun x hx => ?_⟩
    have hxR (t : ℝ) (ht : 0 ≤ t) : ‖x t - e‖ < R :=
      hrstay hx 0 le_rfl (by rwa [hx.1]) t ht
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hstay⟩ := trap (min ε R) (lt_min hε hR) (min_le_right _ _)
    have hentry : ∃ s ≥ 0, ‖x s - e‖ < δ := by
      by_contra! hn
      let K := Metric.closedBall e R \ Metric.ball e δ
      have hK : IsCompact K := (isCompact_closedBall e R).diff Metric.isOpen_ball
      apply cannot_stay_compact hK hV hD (hd hx)
      · intro v hv
        apply hDp v hv.1
        intro he
        exact hv.2 (he ▸ Metric.mem_ball_self hδ)
      · intro t ht
        exact ⟨by simpa only [Metric.mem_closedBall, dist_eq_norm] using (hxR t ht).le,
          by simpa only [Metric.mem_ball, dist_eq_norm, not_lt] using hn t ht⟩
    obtain ⟨s, hs, hsδ⟩ := hentry
    exact ⟨s, fun t ht => by
      rw [dist_eq_norm]
      exact (hstay hx s hs hsδ t ht).trans_le (min_le_left _ _)⟩
  · intro ε hε
    obtain ⟨δ, hδ, hstay⟩ := trap (min ε R) (lt_min hε hR) (min_le_right _ _)
    refine ⟨δ, hδ, fun a ha x hx t ht => ?_⟩
    exact (hstay hx 0 le_rfl (by rwa [hx.1]) t ht).trans_le (min_le_left _ _)

private theorem potential_selective₁ {p₁ p₂ v₀ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hv₀ : 0 < v₀) :
    ∀ᶠ v in 𝓝 (![v₀ / p₁, 0] : Response), v ≠ ![v₀ / p₁, 0] →
      potential p₁ p₂ v₀ v < potential p₁ p₂ v₀ ![v₀ / p₁, 0] := by
  let s := v₀ / p₁
  let C (v : Response) := p₁ ^ 2 * (3 * v 0 ^ 2 + 2 * s * v 0 + s ^ 2) / (12 * v₀)
  let D (v : Response) := p₂ * (p₁ * v 0 ^ 2 / (2 * v₀) - v 1 / 3 +
    p₂ * v 1 ^ 2 / (4 * v₀))
  have hC : Continuous C := by unfold C; fun_prop
  have hD : Continuous D := by unfold D; fun_prop
  have hc : 0 < C ![s, 0] := by
    have hs : 0 < s := div_pos hv₀ hp₁
    simp only [C, Matrix.cons_val_zero]
    positivity
  have hd : 0 < D ![s, 0] := by
    suffices 0 < p₂ * (p₁ * s ^ 2 / (2 * v₀)) by
      simpa only [D, Matrix.cons_val_zero, Matrix.cons_val_one, zero_div, sub_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] using this
    positivity
  filter_upwards [hC.continuousAt.eventually (lt_mem_nhds hc),
    hD.continuousAt.eventually (lt_mem_nhds hd)] with v hc' hd' hv
  have he : potential p₁ p₂ v₀ ![s, 0] - potential p₁ p₂ v₀ v =
      C v * (v 0 - s) ^ 2 + D v * (v 1) ^ 2 := by
    simp only [potential, C, D, s, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  apply sub_pos.mp
  rw [he]
  by_cases h : v 0 = s
  · have h₁ : v 1 ≠ 0 := by
      intro hz
      apply hv
      funext k
      fin_cases k
      · exact h
      · exact hz
    exact add_pos_of_nonneg_of_pos (mul_nonneg hc'.le (sq_nonneg _))
      (mul_pos hd' (sq_pos_of_ne_zero h₁))
  · exact add_pos_of_pos_of_nonneg (mul_pos hc' (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))
      (mul_nonneg hd'.le (sq_nonneg _))

private theorem potential_selective₂ {p₁ p₂ v₀ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hv₀ : 0 < v₀) :
    ∀ᶠ v in 𝓝 (![0, v₀ / p₂] : Response), v ≠ ![0, v₀ / p₂] →
      potential p₁ p₂ v₀ v < potential p₁ p₂ v₀ ![0, v₀ / p₂] := by
  let swap (v : Response) : Response := ![v 1, v 0]
  have hswap : Continuous swap := by
    apply continuous_pi
    intro k
    fin_cases k
    · exact continuous_apply 1
    · exact continuous_apply 0
  have hval (v : Response) : potential p₂ p₁ v₀ (swap v) = potential p₁ p₂ v₀ v := by
    simp only [potential, swap, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h := hswap.continuousAt (x := ![0, v₀ / p₂])
    (potential_selective₁ hp₂ hp₁ hv₀)
  filter_upwards [h] with v hv hne
  have hz : swap v ≠ ![v₀ / p₂, 0] := by
    intro he
    apply hne
    funext k
    fin_cases k
    · exact congrFun he 1
    · exact congrFun he 0
  have hcenter : swap (![0, v₀ / p₂] : Response) = ![v₀ / p₂, 0] := rfl
  have hh := hv hz
  rw [← hcenter, hval, hval] at hh
  exact hh

private theorem potential_saddle {p₁ p₂ v₀ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : p₁ + p₂ = 1) (hv₀ : 0 < v₀) :
    ∀ δ > 0, ∃ a : Response, (∀ k, 0 ≤ a k) ∧ ‖a - ![v₀, v₀]‖ < δ ∧
      potential p₁ p₂ v₀ ![v₀, v₀] < potential p₁ p₂ v₀ a := by
  -- The weighted mean response is constant along this perturbation.
  let a (c : ℝ) : Response := ![v₀ + p₂ * c, v₀ - p₁ * c]
  let B (c : ℝ) := v₀ / 2 + (p₂ - p₁) * c / 3 - p₁ * p₂ * c ^ 2 / (4 * v₀)
  have hB : Continuous B := by unfold B; fun_prop
  have hb : 0 < B 0 := by simpa [B] using half_pos hv₀
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff.1
    (hB.continuousAt.eventually (lt_mem_nhds hb))
  intro δ hδ
  let c := min (min r δ) v₀ / 2
  have hc : 0 < c := half_pos (lt_min (lt_min hr hδ) hv₀)
  have hcr : c < r := (half_lt_self (lt_min (lt_min hr hδ) hv₀)).trans_le
    ((min_le_left _ _).trans (min_le_left _ _))
  have hcδ : c < δ := (half_lt_self (lt_min (lt_min hr hδ) hv₀)).trans_le
    ((min_le_left _ _).trans (min_le_right _ _))
  have hcv : c < v₀ := (half_lt_self (lt_min (lt_min hr hδ) hv₀)).trans_le (min_le_right _ _)
  have hp₁' : p₁ ≤ 1 := by linarith
  have hp₂' : p₂ ≤ 1 := by linarith
  have hb' : 0 < B c := hnear (by simpa [Real.dist_eq, abs_of_pos hc] using hcr)
  have he : potential p₁ p₂ v₀ (a c) - potential p₁ p₂ v₀ ![v₀, v₀] =
      p₁ * p₂ * c ^ 2 * B c := by
    simp only [potential, a, B, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hp₂eq : p₂ = 1 - p₁ := by linarith
    rw [hp₂eq]
    field_simp
    ring
  refine ⟨a c, ?_, (pi_norm_lt_iff (x := a c - ![v₀, v₀]) hδ).2 ?_, ?_⟩
  · intro k
    fin_cases k
    · change 0 ≤ v₀ + p₂ * c
      positivity
    · change 0 ≤ v₀ - p₁ * c
      linarith [mul_le_of_le_one_left hc.le hp₁']
  · intro k
    fin_cases k
    · change ‖v₀ + p₂ * c - v₀‖ < δ
      rw [add_sub_cancel_left, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left hc.le hp₂').trans_lt hcδ
    · change ‖v₀ - p₁ * c - v₀‖ < δ
      rw [sub_right_comm, sub_self, zero_sub, norm_neg, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left hc.le hp₁').trans_lt hcδ
  · apply sub_pos.mp
    rw [he]
    positivity

private theorem spectrum_of_roots (A : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ)
    (htrace : a + b = A.trace) (hdet : a * b = A.det) (z : ℂ) :
    z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) ↔ z = (a : ℂ) ∨ z = (b : ℂ) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, Matrix.charpoly_fin_two]
  simp only [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval₂_sub, Polynomial.eval₂_add,
    Polynomial.eval₂_X_pow, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
    ← htrace, ← hdet, map_add, map_mul]
  change z ^ 2 - ((a : ℂ) + (b : ℂ)) * z + (a : ℂ) * (b : ℂ) = 0 ↔ _
  rw [show z ^ 2 - ((a : ℂ) + (b : ℂ)) * z + (a : ℂ) * (b : ℂ) =
    (z - (a : ℂ)) * (z - (b : ℂ)) by ring]
  simp only [mul_eq_zero, sub_eq_zero]

private theorem spectrum_diagonal (a b : ℝ) (z : ℂ) :
    z ∈ spectrum ℂ ((!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℝ).map
      (algebraMap ℝ ℂ)) ↔ z = (a : ℂ) ∨ z = (b : ℂ) := by
  apply spectrum_of_roots
  · simp [Matrix.trace_fin_two]
  · simp [Matrix.det_fin_two_of]

private theorem spectrum_of_det_neg (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det < 0) :
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ ∀ z : ℂ,
      z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) ↔ z = (a : ℂ) ∨ z = (b : ℂ) := by
  let d := Real.sqrt (A.trace ^ 2 / 4 - A.det)
  have hd : d ^ 2 = A.trace ^ 2 / 4 - A.det :=
    Real.sq_sqrt (sub_nonneg.mpr (hA.le.trans (by positivity)))
  have hd₀ : 0 ≤ d := Real.sqrt_nonneg _
  have hlt : |A.trace / 2| < d := by
    have he : |A.trace / 2| ^ 2 = A.trace ^ 2 / 4 := by rw [sq_abs]; ring
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg (abs_nonneg (A.trace / 2)) hd₀)]
  refine ⟨A.trace / 2 - d, A.trace / 2 + d, ?_, ?_, ?_⟩
  · linarith [le_abs_self (A.trace / 2)]
  · linarith [neg_le_abs (A.trace / 2)]
  · apply spectrum_of_roots
    · ring
    · linear_combination -hd

private theorem quadratic_drift {p₁ p₂ v₀ τw : ℝ} (a : Response) (k : Fin 2) :
    Tendsto (fun c : ℝ => field p₁ p₂ v₀ τw (c • a) k / c ^ 2) (𝓝[>] 0)
      (𝓝 (![p₁, p₂] k * a k ^ 2 / τw)) := by
  let g := fun c : ℝ => ![p₁, p₂] k * a k * (a k - c * threshold p₁ p₂ v₀ a) / τw
  have hg : Continuous g := by unfold g; fun_prop
  have hg₀ : g 0 = ![p₁, p₂] k * a k ^ 2 / τw := by simp [g]; ring
  rw [← hg₀]
  refine (hg.continuousAt.continuousWithinAt.tendsto).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hc₀ : c ≠ 0 := ne_of_gt (Set.mem_Ioi.mp hc)
  simp only [g, field, modification, threshold, Pi.smul_apply, smul_eq_mul]
  field_simp

private theorem origin_escape {p₁ p₂ v₀ τw : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : p₁ + p₂ = 1) (hv₀ : 0 < v₀) (hτw : 0 < τw)
    {a : Response} (ha : ∀ k, 0 < a k) {x : ℝ → Response}
    (hx : IsForwardResponseSolution (field p₁ p₂ v₀ τw) a x) :
    ∃ t : ℝ, 0 ≤ t ∧ v₀ / 2 ≤ ‖x t‖ := by
  by_contra! hstay
  let S := fun t : ℝ => x t 0 + x t 1
  let Q := fun t : ℝ => p₁ * x t 0 ^ 2 + p₂ * x t 1 ^ 2
  let D := fun t : ℝ => field p₁ p₂ v₀ τw (x t) 0 + field p₁ p₂ v₀ τw (x t) 1
  have hd (t : ℝ) (ht : t ∈ Set.Ici 0) : HasDerivWithinAt S (D t) (Set.Ici 0) t :=
    ((hasDerivWithinAt_pi.mp (hx.2 t ht)) 0).add ((hasDerivWithinAt_pi.mp (hx.2 t ht)) 1)
  have hQ (t : ℝ) : 0 ≤ Q t := by unfold Q; positivity
  have hD (t : ℝ) (ht : t ∈ Set.Ici 0) : Q t / (2 * τw) ≤ D t := by
    have hk (i : Fin 2) : x t i ≤ v₀ / 2 :=
      (le_abs_self _).trans ((norm_le_pi_norm _ i).trans (hstay t ht).le)
    have hsum : p₁ * x t 0 + p₂ * x t 1 ≤ v₀ / 2 := calc
      _ ≤ p₁ * (v₀ / 2) + p₂ * (v₀ / 2) := by gcongr <;> apply hk
      _ = _ := by rw [← add_mul, hp, one_mul]
    have hstep := mul_le_mul_of_nonneg_left hsum (div_nonneg (hQ t) hv₀.le)
    have hid : D t = (Q t - (Q t / v₀) * (p₁ * x t 0 + p₂ * x t 1)) / τw := by
      simp [D, Q, field, modification, threshold]
      ring
    rw [hid, le_div_iff₀ hτw]
    have hhalf : Q t / (2 * τw) * τw = Q t / 2 := by field_simp
    have hscale : Q t / v₀ * (v₀ / 2) = Q t / 2 := by field_simp
    linarith
  have hS := monotone_on_Ici hd (fun t ht =>
    (by positivity : 0 ≤ Q t / (2 * τw)).trans (hD t ht))
  have hS₀ : 0 < S 0 := by simpa [S, hx.1] using add_pos (ha 0) (ha 1)
  let m := min p₁ p₂
  have hm : 0 < m := lt_min hp₁ hp₂
  let c := m * (S 0) ^ 2 / (4 * τw)
  have hc : 0 < c := by unfold c; positivity
  have hcD (t : ℝ) (ht : t ∈ Set.Ici 0) : c ≤ D t := by
    have hSt := hS (Set.self_mem_Ici) ht ht
    have hsq : (S 0) ^ 2 ≤ (S t) ^ 2 := by gcongr
    have hq₁ := mul_le_mul_of_nonneg_right (min_le_left p₁ p₂) (sq_nonneg (x t 0))
    have hq₂ := mul_le_mul_of_nonneg_right (min_le_right p₁ p₂) (sq_nonneg (x t 1))
    have hq₃ := mul_nonneg hm.le (sq_nonneg (x t 0 - x t 1))
    have hq₄ := mul_le_mul_of_nonneg_left hsq hm.le
    have hq : m * (S 0) ^ 2 ≤ 2 * Q t := by
      dsimp [Q] at *
      dsimp [S] at hq₄
      linear_combination hq₄ + 2 * hq₁ + 2 * hq₂ + hq₃
    apply le_trans _ (hD t ht)
    unfold c
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linear_combination 2 * τw * hq
  let T := v₀ / c
  have hT : T ∈ Set.Ici 0 := div_nonneg hv₀.le hc.le
  have hlower := lower_of_derivative_bound hd hcD T hT
  have hupper (i : Fin 2) : x T i < v₀ / 2 :=
    (le_abs_self _).trans_lt ((norm_le_pi_norm _ i).trans_lt (hstay T hT))
  have hprod : c * T = v₀ := by dsimp [T]; field_simp
  rw [hprod] at hlower
  dsimp [S] at hlower
  linarith [hupper 0, hupper 1]

/-- Let `v₀ > 0` and `τw > 0`. For two orthonormal real input patterns with presentation
probabilities `p₁, p₂ > 0` summing to one, the adiabatic quadratic BCM weight field
reduces, in the response coordinates `vₖ = w ⬝ᵥ uₖ`, to the field `Fₖ(v) = pₖ * vₖ * (vₖ - θ(v)) /
τw` with threshold `θ(v) = (p₁ * v₁² + p₂ * v₂²) / v₀`; every weight curve solving the weight
equation on `[0, T)` maps to a response curve solving `v̇ = F(v)` there. `F` has at every `v` the
derivative given by the matrix `J(v)ⱼₖ = δⱼₖ * pⱼ * (2 * vⱼ - θ(v)) / τw - 2 * pⱼ * pₖ * vⱼ * vₖ /
(τw * v₀)`.
The finite input probability space has measurable singletons of masses `p₁` and `p₂`. In the
nonnegative orthant its equilibria are exactly the origin, the non-selective response `(v₀, v₀)`,
and
the two maximally selective responses `(v₀ / p₁, 0)` and `(0, v₀ / p₂)`.

The origin has zero linearization and positive quadratic drift in every strictly positive direction.
Every sufficiently small strictly positive initial response has a forward solution, and every such
solution leaves a fixed neighborhood of the origin.
The non-selective equilibrium has threshold `v₀` and Jacobian `(v₀ / τw) * !![p₁ * (1 - 2 * p₁), -2
* p₁ * p₂; -2 * p₁ * p₂, p₂ * (1 - 2 * p₂)]`, of determinant `-(p₁ * p₂ * v₀² / τw²) < 0`, one
negative and one positive eigenvalue, and is dynamically unstable even within the nonnegative
orthant.
The selective equilibria have thresholds `v₀ / p₁` and `v₀ / p₂` and diagonal Jacobians with
diagonal entries `(-v₀ / τw, -(p₂ / p₁) * v₀ / τw)` and `(-(p₁ / p₂) * v₀ / τw, -v₀ / τw)`, which
are their eigenvalues, all strictly negative and possibly repeated. Each is locally asymptotically
stable in the full real response space: nearby forward solutions exist, all such solutions converge
to the equilibrium, and the equilibrium is Lyapunov stable. Norms are the maximum norm; forward
solutions satisfy the ODE on `[0, ∞)`, with a derivative within that interval at zero.

Sources: E. L. Bienenstock, L. N. Cooper, and P. W. Munro, "Theory for the development of neuron
selectivity: orientation specificity and binocular interaction in visual cortex", Journal of
Neuroscience 2(1) (1982), 32–48, §3, https://doi.org/10.1523/JNEUROSCI.02-01-00032.1982;
G. C. Castellani, N. Intrator, H. Shouval, and L. N. Cooper, "Solutions of the BCM learning rule
in a network of lateral interacting nonlinear neurons", Network: Computation in Neural Systems
10(2) (1999), 111–121, https://doi.org/10.1088/0954-898X_10_2_001. -/
public theorem adiabatic_two_input_selectivity
    (μ : Measure (Fin 2)) [IsProbabilityMeasure μ]
    (u : Fin 2 → Fin 2 → ℝ) (p₁ p₂ v₀ τw : ℝ)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : p₁ + p₂ = 1)
    (hv₀ : 0 < v₀) (hτw : 0 < τw)
    (hμ₁ : μ {0} = ENNReal.ofReal p₁) (hμ₂ : μ {1} = ENNReal.ofReal p₂)
    (horth : ∀ j k : Fin 2, response (u j) (u k) = if j = k then 1 else 0) :
    let p : Fin 2 → ℝ := ![p₁, p₂]
    let R : (Fin 2 → ℝ) → Fin 2 → ℝ := fun w k => response w (u k)
    let θ : (Fin 2 → ℝ) → ℝ := fun v => (p₁ * v 0 ^ 2 + p₂ * v 1 ^ 2) / v₀
    let F : (Fin 2 → ℝ) → Fin 2 → ℝ :=
      fun v k => p k * modification (v k) (θ v) / τw
    let J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun v j k =>
      (if j = k then p j * (2 * v j - θ v) / τw else 0) -
        2 * p j * p k * v j * v k / (τw * v₀)
    let n : Fin 2 → ℝ := ![v₀, v₀]
    let s₁ : Fin 2 → ℝ := ![v₀ / p₁, 0]
    let s₂ : Fin 2 → ℝ := ![0, v₀ / p₂]
    (∀ w : Fin 2 → ℝ,
      quasiSteadyThreshold μ u v₀ w = θ (R w) ∧
        R (weightField μ u τw w (quasiSteadyThreshold μ u v₀ w)) = F (R w)) ∧
    (∀ (T : ℝ), 0 < T → ∀ w : ℝ → Fin 2 → ℝ,
      (∀ t ∈ Set.Ico 0 T, HasDerivWithinAt w
        (weightField μ u τw (w t) (quasiSteadyThreshold μ u v₀ (w t)))
        (Set.Ico 0 T) t) →
      ∀ t ∈ Set.Ico 0 T,
        HasDerivWithinAt (fun s => R (w s)) (F (R (w t))) (Set.Ico 0 T) t) ∧
    (∀ v : Fin 2 → ℝ, (∀ k, 0 ≤ v k) →
      (F v = 0 ↔ v = 0 ∨ v = n ∨ v = s₁ ∨ v = s₂)) ∧
    (∀ v : Fin 2 → ℝ,
      HasFDerivAt F (LinearMap.toContinuousLinearMap (Matrix.toLin' (J v))) v) ∧
    (J 0 = 0 ∧ HasFDerivAt (𝕜 := ℝ) F 0 0) ∧
    (∀ a : Fin 2 → ℝ, (∀ k, 0 < a k) → ∀ k,
      Tendsto (fun c : ℝ => F (c • a) k / c ^ 2) (𝓝[>] 0)
        (𝓝 (p k * a k ^ 2 / τw)) ∧ 0 < p k * a k ^ 2 / τw) ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ a : Fin 2 → ℝ,
      (∀ k, 0 < a k) → ‖a‖ < ε →
        (∃ x, IsForwardResponseSolution F a x) ∧
          ∀ x, IsForwardResponseSolution F a x →
            ∃ t : ℝ, 0 ≤ t ∧ ε ≤ ‖x t‖) ∧
    (θ n = v₀ ∧
      J n = !![p₁ * v₀ * (1 - 2 * p₁) / τw, -2 * p₁ * p₂ * v₀ / τw;
        -2 * p₁ * p₂ * v₀ / τw, p₂ * v₀ * (1 - 2 * p₂) / τw] ∧
      (J n).det = -(p₁ * p₂ * v₀ ^ 2 / τw ^ 2) ∧ (J n).det < 0 ∧
      (∃ lamNeg lamPos : ℝ, lamNeg < 0 ∧ 0 < lamPos ∧ ∀ z : ℂ,
        z ∈ spectrum ℂ ((J n).map (algebraMap ℝ ℂ)) ↔
          z = (lamNeg : ℂ) ∨ z = (lamPos : ℂ)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
        ∃ (a : Fin 2 → ℝ) (x : ℝ → Fin 2 → ℝ) (t : ℝ),
          (∀ k, 0 ≤ a k) ∧ ‖a - n‖ < δ ∧ IsForwardResponseSolution F a x ∧
            0 ≤ t ∧ ε ≤ ‖x t - n‖)) ∧
    (θ s₁ = v₀ / p₁ ∧
      J s₁ = !![-v₀ / τw, 0; 0, -(p₂ / p₁) * v₀ / τw] ∧
      (∀ z : ℂ, z ∈ spectrum ℂ ((J s₁).map (algebraMap ℝ ℂ)) ↔
        z = ((-v₀ / τw : ℝ) : ℂ) ∨ z = ((-(p₂ / p₁) * v₀ / τw : ℝ) : ℂ)) ∧
      -v₀ / τw < 0 ∧ -(p₂ / p₁) * v₀ / τw < 0 ∧
      IsLocallyAsymptoticallyStable F s₁) ∧
    (θ s₂ = v₀ / p₂ ∧
      J s₂ = !![-(p₁ / p₂) * v₀ / τw, 0; 0, -v₀ / τw] ∧
      (∀ z : ℂ, z ∈ spectrum ℂ ((J s₂).map (algebraMap ℝ ℂ)) ↔
        z = ((-(p₁ / p₂) * v₀ / τw : ℝ) : ℂ) ∨ z = ((-v₀ / τw : ℝ) : ℂ)) ∧
      -(p₁ / p₂) * v₀ / τw < 0 ∧ -v₀ / τw < 0 ∧
      IsLocallyAsymptoticallyStable F s₂)
    := by
  intro p R θ F J n s₁ s₂
  have hD : ∀ v, HasFDerivAt F (J v).toLin'.toContinuousLinearMap v :=
    hasFDerivAt_field p₁ p₂ v₀ τw
  have hE (v : Response) : F v = 0 ↔ v = 0 ∨ v = n ∨ v = s₁ ∨ v = s₂ :=
    field_eq_zero_iff hp₁ hp₂ hp hv₀ hτw v
  have hex : ∀ a, ∃ x, IsForwardResponseSolution F a x := forward_exists hp₁ hp₂ hv₀ hτw
  have hmap := response_threshold_field μ u p₁ p₂ v₀ τw hp₁ hp₂ hμ₁ hμ₂ horth
  let V := potential p₁ p₂ v₀
  let D := production p₁ p₂ v₀ τw
  have hV : Continuous V := by unfold V potential; fun_prop
  have hDc : Continuous D := by unfold D production field threshold modification; fun_prop
  have hD₀ (w : Response) : 0 ≤ D w := by unfold D production; positivity
  have hd {a x} (hx : IsForwardResponseSolution F a x) (t : ℝ) (ht : t ∈ Set.Ici 0) :
      HasDerivWithinAt (fun t => V (x t)) (D (x t)) (Set.Ici 0) t :=
    potential_derivative hτw hx t ht
  have hisol (e : Response) : ∃ R > 0, ∀ v ∈ Metric.closedBall e R, v ≠ e → 0 < D v := by
    let S : Set Response := {0, n, s₁, s₂}
    have hf : S.Finite := by simp [S]
    obtain ⟨R, hR, hR'⟩ := isolated_equilibrium hf
      (F := F) (fun v hv => by simpa [S] using (hE v).1 hv) e
    exact ⟨R, hR, fun v hv hve => production_pos hτw (fun hz => hve (hR' v hv hz))⟩
  have hstable (e : Response) (h : ∀ᶠ v in 𝓝 e, v ≠ e → V v < V e) :
      IsLocallyAsymptoticallyStable F e := by
    obtain ⟨R, hR, hR'⟩ := hisol e
    obtain ⟨r, hr, hlocal⟩ := Metric.eventually_nhds_iff.1 h
    apply stable_of_strict_potential (R := min R (r / 2))
      (lt_min hR (half_pos hr)) hV hDc (fun hx => hd hx) hD₀
    · exact fun v hv => hR' v (Metric.closedBall_subset_closedBall (min_le_left _ _) hv)
    · exact fun v hv => hlocal
        (Metric.closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hr)) hv)
    · exact hex
  have hescape : ∃ ε > 0, ∀ δ > 0, ∃ (a : Response) (x : ℝ → Response) (t : ℝ),
      (∀ k, 0 ≤ a k) ∧ ‖a - n‖ < δ ∧ IsForwardResponseSolution F a x ∧
        0 ≤ t ∧ ε ≤ ‖x t - n‖ := by
    obtain ⟨R, hR, hR'⟩ := hisol n
    refine ⟨R, hR, fun δ hδ => ?_⟩
    obtain ⟨a, ha, han, haV⟩ := potential_saddle hp₁ hp₂ hp hv₀ δ hδ
    obtain ⟨x, hx⟩ := hex a
    refine ⟨a, x, ?_⟩
    suffices ∃ t ≥ 0, R ≤ ‖x t - n‖ by
      obtain ⟨t, ht, htR⟩ := this
      exact ⟨t, ha, han, hx, ht, htR⟩
    by_contra! hstay
    let K := Metric.closedBall n R ∩ {v | V a ≤ V v}
    have hK : IsCompact K := (isCompact_closedBall n R).inter_right
      (isClosed_le continuous_const hV)
    have hm := monotone_on_Ici (hd hx) fun t _ => hD₀ (x t)
    apply cannot_stay_compact hK hV hDc (hd hx)
    · intro v hv
      apply hR' v hv.1
      intro he
      have hv' : V a ≤ V v := hv.2
      rw [he] at hv'
      exact haV.not_ge hv'
    · intro t ht
      refine ⟨by simpa only [Metric.mem_closedBall, dist_eq_norm] using (hstay t ht).le, ?_⟩
      change V a ≤ V (x t)
      simpa only [hx.1] using hm Set.self_mem_Ici ht ht
  obtain ⟨hn, hs₁, hs₂⟩ : θ n = v₀ ∧ θ s₁ = v₀ / p₁ ∧ θ s₂ = v₀ / p₂ :=
    threshold_equilibria hp₁ hp₂ hp hv₀
  have hnJ : J n = !![p₁ * v₀ * (1 - 2 * p₁) / τw, -2 * p₁ * p₂ * v₀ / τw;
        -2 * p₁ * p₂ * v₀ / τw, p₂ * v₀ * (1 - 2 * p₂) / τw] := by
    have hn' : threshold p₁ p₂ v₀ ![v₀, v₀] = v₀ := hn
    change jacobian p₁ p₂ v₀ τw ![v₀, v₀] = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jacobian, hn'] <;> field_simp <;> ring
  have hs₁J : J s₁ = !![-v₀ / τw, 0; 0, -(p₂ / p₁) * v₀ / τw] := by
    have hs : threshold p₁ p₂ v₀ ![v₀ / p₁, 0] = v₀ / p₁ := hs₁
    change jacobian p₁ p₂ v₀ τw ![v₀ / p₁, 0] = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jacobian, hs]
    all_goals field_simp
    ring
  have hs₂J : J s₂ = !![-(p₁ / p₂) * v₀ / τw, 0; 0, -v₀ / τw] := by
    have hs : threshold p₁ p₂ v₀ ![0, v₀ / p₂] = v₀ / p₂ := hs₂
    change jacobian p₁ p₂ v₀ τw ![0, v₀ / p₂] = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jacobian, hs]
    all_goals field_simp
    ring
  have hdet : (J n).det = -(p₁ * p₂ * v₀ ^ 2 / τw ^ 2) := by
    rw [hnJ, Matrix.det_fin_two_of]
    field_simp
    linear_combination -2 * hp
  have hdetneg : (J n).det < 0 := by
    rw [hdet]
    exact neg_lt_zero.mpr (by positivity)
  obtain ⟨a, b, ha, hb, hab⟩ := spectrum_of_det_neg (J n) hdetneg
  have hs₁spec z : z ∈ spectrum ℂ ((J s₁).map (algebraMap ℝ ℂ)) ↔
      z = ((-v₀ / τw : ℝ) : ℂ) ∨ z = ((-(p₂ / p₁) * v₀ / τw : ℝ) : ℂ) := by
    rw [hs₁J]
    exact spectrum_diagonal _ _ _
  have hs₂spec z : z ∈ spectrum ℂ ((J s₂).map (algebraMap ℝ ℂ)) ↔
      z = ((-(p₁ / p₂) * v₀ / τw : ℝ) : ℂ) ∨ z = ((-v₀ / τw : ℝ) : ℂ) := by
    rw [hs₂J]
    exact spectrum_diagonal _ _ _
  have hd₀ : -v₀ / τw < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hv₀) hτw
  have hd₁ : -(p₂ / p₁) * v₀ / τw < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hp₂ hp₁)) hv₀) hτw
  have hd₂ : -(p₁ / p₂) * v₀ / τw < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hp₁ hp₂)) hv₀) hτw
  refine ⟨hmap, ?_, fun v _ => hE v, hD, ?_, ?_, ?_,
    ⟨hn, hnJ, hdet, hdetneg, ⟨a, b, ha, hb, hab⟩, hescape⟩,
    ⟨hs₁, hs₁J, hs₁spec, hd₀, hd₁, hstable s₁ (potential_selective₁ hp₁ hp₂ hv₀)⟩,
    ⟨hs₂, hs₂J, hs₂spec, hd₂, hd₀, hstable s₂ (potential_selective₂ hp₁ hp₂ hv₀)⟩⟩
  · intro T _ w hw t ht
    let L : Response →L[ℝ] Response :=
      ContinuousLinearMap.pi (fun k => ∑ i : Fin 2, (u k i) • ContinuousLinearMap.proj i)
    have hL (x : Response) : L x = R x := by
      funext k
      simp [L, R, response, dotProduct, mul_comm]
    have hh := L.hasFDerivAt.comp_hasDerivWithinAt t (hw t ht)
    have hh' : HasDerivWithinAt (fun s => R (w s))
        (R (weightField μ u τw (w t) (quasiSteadyThreshold μ u v₀ (w t)))) (Set.Ico 0 T) t := by
      simpa only [Function.comp_def, hL] using hh
    have he : R (weightField μ u τw (w t) (quasiSteadyThreshold μ u v₀ (w t))) =
        F (R (w t)) := (hmap (w t)).2
    rwa [he] at hh'
  · have hzero : J 0 = 0 := by
      change jacobian p₁ p₂ v₀ τw 0 = 0
      ext i j
      simp [jacobian, threshold]
    refine ⟨hzero, ?_⟩
    simpa [hzero] using hD 0
  · intro a ha k
    have hk : 0 < p k := by fin_cases k <;> assumption
    exact ⟨quadratic_drift a k, div_pos (mul_pos hk (pow_pos (ha k) 2)) hτw⟩
  · exact ⟨v₀ / 2, half_pos hv₀, fun a ha _ =>
      ⟨hex a, fun x hx => origin_escape hp₁ hp₂ hp hv₀ hτw ha hx⟩⟩

end WantedExt.Biology.BCMSelectivityWanted
