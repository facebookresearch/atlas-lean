/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.InputToStateStability.Reduction
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global trajectories for bounded parameter signals

The common segment bound makes the projected trajectory solve the original equation.
Pointwise bounded Borel signals suffice for the converse construction. They include
constant signals and allow exact concatenation at every nonnegative time.
-/

@[expose] public section

noncomputable section

open Set Filter Metric MeasureTheory BoundedContinuousFunction WantedExt.Physics
open scoped NNReal Interval

namespace InputToStateStability

/-- Euclidean coordinates with the Hilbert norm. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- State and parameter dimensions for a controlled vector field. -/
abbrev System (n m : ℕ) := Space n × Space m → Space n

variable {n m : ℕ} {g : System n m} {d : ℝ → Space m} {x₀ : Space n} {x : ℝ → Space n}

/-- Pointwise admissible Borel signals suffice for the construction. -/
def Signal (d : ℝ → Space m) : Prop := Measurable d ∧ ∀ s, ‖d s‖ ≤ 1

theorem Signal.unit (h : Signal d) : UnitSignal d :=
  ⟨h.1.aestronglyMeasurable, .of_forall h.2⟩

/-- All positive-time prefixes satisfy the integral equation. The values at
negative times are arbitrary subject to continuity. -/
def Flow (g : System n m) (x₀ : Space n) (d : ℝ → Space m) (x : ℝ → Space n) : Prop :=
  Continuous x ∧ ∀ t : ℝ, 0 ≤ t →
    IntervalIntegrable (fun s => g (x s, d s)) volume 0 t ∧
    x t = x₀ + ∫ s in (0 : ℝ)..t, g (x s, d s)

theorem Flow.segment (h : Flow g x₀ d x) (T : ℝ) : IsSegment g x₀ d x T :=
  ⟨h.1.continuousOn, fun t ht => h.2 t ht.1⟩

theorem Flow.initial (h : Flow g x₀ d x) : x 0 = x₀ := by simpa using (h.2 0 le_rfl).2

private lemma project {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (hR : 0 < R) :
    ∃ P : E → E, LipschitzWith 2 P ∧ (∀ x, ‖P x‖ ≤ R) ∧ ∀ x, ‖x‖ ≤ R → P x = x := by
  let A := fun x : E => max R ‖x‖
  have hA (x : E) : 0 < A x := hR.trans_le (le_max_left _ _)
  let P := fun x : E => (R / A x) • x
  have hbound (x : E) : ‖P x‖ ≤ R := by
    unfold P
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR (hA _)), div_mul_eq_mul_div]
    exact (div_le_iff₀ (hA _)).mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le)
  have hproj (x : E) : A x • P x = R • x := by
    unfold P
    rw [smul_smul, mul_div_cancel₀ _ (hA x).ne']
  refine ⟨P, LipschitzWith.of_dist_le_mul ?_, hbound, ?_⟩
  · intro x y
    have hdist : ‖A y - A x‖ ≤ ‖x - y‖ := by
      have hl : LipschitzWith 1 A := lipschitzWith_one_norm.const_max R
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
        ((hl.dist_le_mul y x).trans_eq
          (by rw [NNReal.coe_one, one_mul, dist_comm y x, dist_eq_norm]))
    have heq : A x • (P x - P y) = R • (x - y) + (A y - A x) • P y := by
      rw [smul_sub, smul_sub, sub_smul, hproj, hproj, sub_add_sub_cancel]
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
    apply le_of_mul_le_mul_left _ hR
    calc
      R * ‖P x - P y‖ ≤ A x * ‖P x - P y‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ = ‖A x • (P x - P y)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hA x)]
      _ ≤ R * ‖x - y‖ + ‖x - y‖ * R := by
        rw [heq]
        apply (norm_add_le _ _).trans
        rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
        exact add_le_add le_rfl (mul_le_mul hdist (hbound y) (norm_nonneg _) (norm_nonneg _))
      _ = R * (2 * ‖x - y‖) := by ring
  · intro x hx
    simp [P, A, max_eq_left hx, hR.ne']

private lemma bounded_flow (hc : Continuous g) {K : ℝ≥0}
    (hl : ∀ u, ‖u‖ ≤ 1 → LipschitzWith K (fun z => g (z, u)))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ z u, ‖u‖ ≤ 1 → ‖g (z, u)‖ ≤ M)
    (x₀ : Space n) (hd : Signal d) : ∃ x, Flow g x₀ d x := by
  let a := (K : ℝ) + 1
  let F (y : ℝ →ᵇ Space n) (s : ℝ) := g (Real.exp (a * s) • y s, d s)
  have hi (y : ℝ →ᵇ Space n) : LocallyIntegrable (F y) volume := by
    have hcont : Continuous (fun s => Real.exp (a * s) • y s) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul y.continuous
    apply (locallyIntegrable_const M).mono
      (hc.comp_aestronglyMeasurable (hcont.aestronglyMeasurable.prodMk hd.1.aestronglyMeasurable))
    exact .of_forall fun s => (hb _ _ (hd.2 s)).trans (le_abs_self M)
  have hL (y z : ℝ →ᵇ Space n) (s : ℝ) :
      dist (F y s) (F z s) ≤ (K : ℝ) * Real.exp (a * s) * dist y z := by
    apply ((hl _ (hd.2 s)).dist_le_mul _ _).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (dist_coe_le_dist s) (Real.exp_pos _).le
  have ha : (K : ℝ) < a := lt_add_one _
  obtain ⟨y, hy⟩ := weighted_picard x₀ ha hM F hi (fun _ s => hb _ _ (hd.2 s)) hL
  refine ⟨fun s => Real.exp (a * s) • y s,
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul y.continuous, ?_⟩
  intro t ht
  exact ⟨intervalIntegrable_iff.mpr <|
    ((hi y).integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc, hy _ ht⟩

/-- Project the field onto a large ball, then exclude a first exit. -/
theorem global_flow (hg : Continuous g) (h0 : ∀ u, ‖u‖ ≤ 1 → g (0, u) = 0)
    (hL : UniformStateLipschitz g) (hstable : UniformSegmentBound g)
    (x₀ : Space n) (hd : Signal d) : ∃ x, Flow g x₀ d x := by
  obtain ⟨A, hA, hbound⟩ := hstable
  let R := A ‖x₀‖ + 1
  have hR : 0 < R := add_pos_of_nonneg_of_pos (hA.1.2.2.2 _ (norm_nonneg _)) one_pos
  obtain ⟨P, hp, hpb, hpeq⟩ := project (E := Space n) R hR
  obtain ⟨K, hK⟩ := hL R hR.le
  let G : System n m := fun z => g (P z.1, z.2)
  have hc : Continuous G := hg.comp ((hp.continuous.comp continuous_fst).prodMk continuous_snd)
  have hl (u : Space m) (hu : ‖u‖ ≤ 1) :
      LipschitzWith (K * 2) (fun z => G (z, u)) := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro x y
    apply ((hK u hu).dist_le_mul _ (mem_closedBall_zero_iff.mpr (hpb x)) _
      (mem_closedBall_zero_iff.mpr (hpb y))).trans
    rw [NNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hp.dist_le_mul _ _) K.coe_nonneg
  have hb (z : Space n) (u : Space m) (hu : ‖u‖ ≤ 1) : ‖G (z, u)‖ ≤ (K : ℝ) * R := by
    have h := (hK u hu).dist_le_mul _ (mem_closedBall_zero_iff.mpr (hpb z)) 0
      (mem_closedBall_self hR.le)
    rw [h0 u hu, dist_zero_right, dist_zero_right] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hpb z) K.coe_nonneg)
  obtain ⟨x, hx⟩ := bounded_flow hc hl (mul_nonneg K.coe_nonneg hR.le) hb x₀ hd
  have seg (T : ℝ) (hs : ∀ t ∈ Ico 0 T, ‖x t‖ < R) : IsSegment g x₀ d x T := by
    refine ⟨hx.1.continuousOn, ?_⟩
    intro t ht
    have he : EqOn (fun s => G (x s, d s)) (fun s => g (x s, d s)) (Ioo 0 t) := by
      intro s hI
      have hps := hpeq (x s) (hs s ⟨hI.1.le, hI.2.trans_le ht.2⟩).le
      simp only [G, hps]
    have h := hx.2 t ht.1
    refine ⟨h.1.congr_uIoo (by rw [uIoo_of_le ht.1]; exact he), ?_⟩
    exact h.2.trans (congrArg (x₀ + ·) (intervalIntegral.integral_congr_Ioo_of_le ht.1 he))
  have hinside (t : ℝ) (ht : 0 ≤ t) : ‖x t‖ < R := by
    by_contra! h
    let S := {s ∈ Icc 0 t | R ≤ ‖x s‖}
    have hS : IsClosed S := isClosed_Icc.isClosed_le continuousOn_const hx.1.norm.continuousOn
    obtain ⟨τ, hτ, hfirst⟩ :=
      (isCompact_Icc.of_isClosed_subset hS (fun _ hs => hs.1)).exists_isLeast
      ⟨t, ⟨ht, le_rfl⟩, h⟩
    have hpre : ∀ s ∈ Ico 0 τ, ‖x s‖ < R := by
      intro s hs
      exact lt_of_not_ge fun hle => hs.2.not_ge (hfirst ⟨⟨hs.1, hs.2.le.trans hτ.1.2⟩, hle⟩)
    have hle := hbound x₀ d x τ hτ.1.1 hd.unit (seg τ hpre) τ ⟨hτ.1.1, le_rfl⟩
    exact (lt_add_one (A ‖x₀‖)).not_ge (hτ.2.trans hle)
  exact ⟨x, hx.1, fun t ht => (seg t (fun s hs => hinside s hs.1)).2 t ⟨ht, le_rfl⟩⟩

/-- Concatenate two trajectories and concatenate the signals at the same time.
The signal values at the join do not affect the integral equation. -/
theorem Flow.followed_by {e : ℝ → Space m} {y : ℝ → Space n} (hx : Flow g x₀ d x)
    (hd : Signal d) {τ : ℝ} (hτ : 0 ≤ τ) (hy : Flow g (x τ) e y) (he : Signal e) :
    ∃ v z, Signal v ∧ Flow g x₀ v z ∧ ∀ t : ℝ, 0 ≤ t → z (τ + t) = y t := by
  let v := fun s => if s ≤ τ then d s else e (s - τ)
  let z := fun s => if s ≤ τ then x s else y (s - τ)
  let F := fun s => g (z s, v s)
  let Y := fun s => g (y s, e s)
  have hv : Signal v := by
    refine ⟨Measurable.ite (measurableSet_Iic (a := τ)) hd.1
      (he.1.comp (measurable_id.sub measurable_const)), ?_⟩
    intro t
    unfold v
    split_ifs
    · exact hd.2 _
    · exact he.2 _
  have hz : Continuous z := by
    apply hx.1.if_le (hy.1.comp (continuous_id.sub continuous_const)) continuous_id continuous_const
    intro t ht
    change t = τ at ht
    simp [ht, hy.initial]
  have hleft (t : ℝ) (ht : 0 ≤ t) (htτ : t ≤ τ) :
      IntervalIntegrable F volume 0 t ∧ x t = x₀ + ∫ s in (0 : ℝ)..t, F s := by
    have hfg : EqOn (fun s => g (x s, d s)) F (Ioo 0 t) := by
      intro s hs
      simp only [F, v, z, ite_eq_left (hs.2.le.trans htτ)]
    have h := hx.2 t ht
    exact ⟨h.1.congr_uIoo (by rw [uIoo_of_le ht]; exact hfg),
      h.2.trans (congrArg (x₀ + ·) (intervalIntegral.integral_congr_Ioo_of_le ht hfg))⟩
  refine ⟨v, z, hv, ⟨hz, ?_⟩, ?_⟩
  · intro t ht
    by_cases htτ : t ≤ τ
    · change IntervalIntegrable F volume 0 t ∧ z t = x₀ + ∫ s in (0 : ℝ)..t, F s
      rw [show z t = x t from ite_eq_left htτ]
      exact hleft t ht htτ
    have hτt := le_of_not_ge htτ
    have hfg : EqOn (fun s => Y (s - τ)) F (Ioo τ t) := by
      intro s hs
      simp only [Y, F, v, z, ite_eq_right hs.1.not_ge]
    have hy' := hy.2 (t - τ) (sub_nonneg.mpr hτt)
    have hY : IntervalIntegrable (fun s => Y (s - τ)) volume τ t := by
      simpa only [zero_add, sub_add_cancel] using hy'.1.comp_sub_right τ
    have hF : IntervalIntegrable F volume τ t :=
      hY.congr_uIoo (by rw [uIoo_of_le hτt]; exact hfg)
    have hL := hleft τ hτ le_rfl
    refine ⟨hL.1.trans hF, ?_⟩
    change z t = x₀ + ∫ s in (0 : ℝ)..t, F s
    rw [show z t = y (t-τ) from ite_eq_right htτ, hy'.2,
      ← intervalIntegral.integral_add_adjacent_intervals hL.1 hF, ← add_assoc,
      ← hL.2, ← intervalIntegral.integral_congr_Ioo_of_le hτt hfg,
      intervalIntegral.integral_comp_sub_right Y, sub_self]
  · intro t ht
    obtain rfl | h := ht.eq_or_lt
    · simp [z, hy.initial]
    · simp [z, h]

/-- Hypotheses of the robust converse in a form with one fixed comparison bound. -/
structure Stable (g : System n m) (A : ℝ → ℝ) : Prop where
  cont : Continuous g
  origin : ∀ u, ‖u‖ ≤ 1 → g (0, u) = 0
  lip : UniformStateLipschitz g
  comparison : IsClassKInf A
  bound : ∀ (x₀ : Space n) (d : ℝ → Space m) (x : ℝ → Space n) (T : ℝ),
    0 ≤ T → UnitSignal d → IsSegment g x₀ d x T → ∀ t ∈ Icc 0 T, ‖x t‖ ≤ A ‖x₀‖
  attract : UniformAttraction g

variable {A : ℝ → ℝ}

theorem Stable.exists_flow (h : Stable g A) (x₀ : Space n) (hd : Signal d) :
    ∃ x, Flow g x₀ d x :=
  global_flow h.cont h.origin h.lip ⟨A, h.comparison, h.bound⟩ x₀ hd

theorem Stable.bound_of_initial (h : Stable g A) {R : ℝ} (hx₀ : ‖x₀‖ ≤ R)
    (hd : Signal d) (hx : Flow g x₀ d x) {t : ℝ} (ht : 0 ≤ t) : ‖x t‖ ≤ A R :=
  (h.bound x₀ d x t ht hd.unit (hx.segment t) t ⟨ht, le_rfl⟩).trans
    (h.comparison.1.2.1.monotoneOn (norm_nonneg _) ((norm_nonneg _).trans hx₀) hx₀)

/-- Finite-horizon dependence on the initial state is uniform over all admissible signals. -/
theorem Stable.compare (h : Stable g A) {R T : ℝ} (hR : 0 ≤ R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (x₀ y₀ : Space n) (d : ℝ → Space m) (x y : ℝ → Space n),
      ‖x₀‖ ≤ R → ‖y₀‖ ≤ R → Signal d → Flow g x₀ d x → Flow g y₀ d y →
      ∀ t ∈ Icc 0 T, dist (x t) (y t) ≤ L * dist x₀ y₀ := by
  obtain ⟨K, hK⟩ := h.lip (A R) (h.comparison.1.2.2.2 _ hR)
  let a := (K : ℝ) + 1
  have ha : 0 < a := add_pos_of_nonneg_of_pos K.coe_nonneg one_pos
  refine ⟨Real.exp (a * T) * a, mul_nonneg (Real.exp_pos _).le ha.le, ?_⟩
  intro x₀ y₀ d x y hx₀ hy₀ hd hx hy t ht
  let W := fun s => (Real.exp (a * s))⁻¹ * dist (x s) (y s)
  have hc : Continuous W := by
    have hE : Continuous (fun s => Real.exp (a * s)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    exact (hE.inv₀ (fun _ => (Real.exp_pos _).ne')).mul (continuous_dist.comp (hx.1.prodMk hy.1))
  obtain ⟨u, hu, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.1) hc.continuousOn
  have hmax (s : ℝ) (hs : s ∈ Icc 0 t) : W s ≤ W u := hm hs
  have hn : 0 ≤ W u := mul_nonneg (inv_nonneg.mpr (Real.exp_pos _).le) dist_nonneg
  let F := fun s => g (x s, d s) - g (y s, d s)
  have hi : (Real.exp (a * u))⁻¹ * ‖∫ s in (0 : ℝ)..u, F s‖ ≤ (K : ℝ) * W u / a := by
    apply weighted_integral ha (mul_nonneg K.coe_nonneg hn) hu.1
    filter_upwards with s hs
    unfold F
    rw [← dist_eq_norm, mul_assoc]
    have hxs := h.bound_of_initial hx₀ hd hx hs.1.le
    have hys := h.bound_of_initial hy₀ hd hy hs.1.le
    apply ((hK _ (hd.2 s)).dist_le_mul _ (mem_closedBall_zero_iff.mpr hxs)
      _ (mem_closedBall_zero_iff.mpr hys)).trans
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    rw [mul_comm]
    exact (inv_mul_le_iff₀ (Real.exp_pos _)).mp (hmax s ⟨hs.1.le, hs.2.trans hu.2⟩)
  have hle : W u ≤ dist x₀ y₀ + (K : ℝ) * W u / a := by
    have heq : x u - y u = x₀ - y₀ + ∫ s in (0 : ℝ)..u, F s := by
      have hx' := hx.2 u hu.1
      have hy' := hy.2 u hu.1
      unfold F
      rw [hx'.2, hy'.2, intervalIntegral.integral_sub hx'.1 hy'.1, add_sub_add_comm]
    change (Real.exp (a * u))⁻¹ * dist (x u) (y u) ≤ dist x₀ y₀ + (K : ℝ) * W u / a
    rw [dist_eq_norm, heq]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr (Real.exp_pos _).le)).trans
    rw [mul_add, ← dist_eq_norm]
    exact add_le_add (mul_le_of_le_one_left dist_nonneg
      (inv_le_one_of_one_le₀ (Real.one_le_exp (mul_nonneg ha.le hu.1)))) hi
  have hlu : W u ≤ a * dist x₀ y₀ := by
    have hsub := (le_div_iff₀ ha).mp (sub_le_iff_le_add'.mpr hle)
    unfold a at hsub ⊢
    linarith only [hsub]
  have hall := (inv_mul_le_iff₀ (Real.exp_pos _)).mp ((hmax t ⟨ht.1, le_rfl⟩).trans hlu)
  rw [mul_assoc]
  exact hall.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 ha.le)) (mul_nonneg ha.le dist_nonneg))

end InputToStateStability
