/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.Geodesic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith

/-!
# Parallel fields with a prescribed terminal value

Along a fixed smooth curve the equation is linear. The coefficient
norm on the unit interval determines a positive time step independent
of the terminal vector, since the radius in Picard-Lindelöf may scale
with the norm of that vector.
-/

namespace MathlibExt.Geometry.TorusCollapse

local notation "∞" => ((⊤ : ENat) : WithTop ENat)
local notation "I" => Set.Icc (0 : ℝ) 1

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {F : ℝ → V →L[ℝ] V}

private def Solves (F : ℝ → V →L[ℝ] V) (z : ℝ → V) (a b : ℝ) : Prop :=
  ∀ t ∈ Set.Icc a b, HasDerivWithinAt z (F t (z t)) (Set.Icc a b) t

omit [CompleteSpace V] in
private theorem join {a b c : ℝ} (ha : a ≤ c) (hb : c ≤ b) {u v : ℝ → V}
    (hu : Solves F u a c) (hv : Solves F v c b) (he : u c = v c) :
    ∃ z, z b = v b ∧ Solves F z a b := by
  let z := fun t => if t < c then u t else v t
  have hl : Set.EqOn z u (Set.Icc a c) := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with h | rfl <;> simp [z, *]
  have hr : Set.EqOn z v (Set.Icc c b) := fun t ht => ite_eq_right (not_lt.mpr ht.1)
  have h₁ (t) (ht : t ∈ Set.Icc a c) : HasDerivWithinAt z (F t (z t)) (Set.Icc a c) t := by
    rw [hl ht]
    exact (hu t ht).congr hl (hl ht)
  have h₂ (t) (ht : t ∈ Set.Icc c b) : HasDerivWithinAt z (F t (z t)) (Set.Icc c b) t := by
    rw [hr ht]
    exact (hv t ht).congr hr (hr ht)
  refine ⟨z, hr ⟨hb, le_rfl⟩, fun t ht => ?_⟩
  rcases lt_trichotomy t c with h | rfl | h
  · apply (h₁ _ ⟨ht.1, h.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds h)] with s hs hs'
    exact ⟨hs.1, hs'⟩
  · rw [← Set.Icc_union_Icc_eq_Icc ha hb]
    exact (h₁ _ ⟨ha, le_rfl⟩).union (h₂ _ ⟨le_rfl, hb⟩)
  · apply (h₂ _ ⟨h.le, ht.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ici_mem_nhds h)] with s hs hs'
    exact ⟨hs', hs.2⟩

private theorem short_solution (hf : Continuous F) {K : ℝ} (hk : 0 < K)
    (hK : ∀ t ∈ I, ‖F t‖ ≤ K) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (hsmall : b - a ≤ (2 * K)⁻¹) (x : V) : ∃ z, z b = x ∧ Solves F z a b := by
  have hp : IsPicardLindelof (fun t y => F t y)
      (⟨b, hab, le_rfl⟩ : Set.Icc a b) x ‖x‖₊ 0
      ⟨2 * K * ‖x‖, by positivity⟩ ⟨K, hk.le⟩ := by
    constructor
    · intro t ht
      apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro u v
      rw [dist_eq_norm, ← map_sub, dist_eq_norm]
      exact ((F t).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (hK t ⟨ha.trans ht.1, ht.2.trans hb⟩) (norm_nonneg _))
    · exact fun y _ => (hf.clm_apply continuous_const).continuousOn
    · intro t ht y hy
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      change ‖y - x‖ ≤ ‖x‖ at hy
      change ‖F t y‖ ≤ 2 * K * ‖x‖
      apply ((F t).le_opNorm y).trans
      rw [mul_right_comm, mul_comm _ K]
      exact mul_le_mul (hK t ⟨ha.trans ht.1, ht.2.trans hb⟩)
        (by linarith [norm_le_norm_sub_add y x]) (norm_nonneg _) hk.le
    · change 2 * K * ‖x‖ * max (b - b) (b - a) ≤ ‖x‖ - (0 : ℝ)
      rw [sub_self, max_eq_right (sub_nonneg.mpr hab), sub_zero, mul_right_comm]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (by rw [← one_div] at hsmall; exact (le_div_iff₀' (by positivity)).mp hsmall)
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private theorem solve (hf : Continuous F) (x : V) : ∃ z, z 1 = x ∧ Solves F z 0 1 := by
  obtain ⟨A, ha⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := I) hf.continuousOn
  let K := max A 1
  have hk : 0 < K := lt_max_of_lt_right zero_lt_one
  have hK (t) (ht : t ∈ I) : ‖F t‖ ≤ K := (ha t ht).trans (le_max_left _ _)
  let δ := (2 * K)⁻¹
  have hd : 0 < δ := by unfold δ; positivity
  have h (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
      (hs : b - a ≤ n * δ) (u : V) : ∃ z, z b = u ∧ Solves F z a b := by
    induction n generalizing b u with
    | zero => exact short_solution hf hk hK ha hb hab (by change b - a ≤ δ; simp at hs; linarith) u
    | succ n ih =>
      by_cases he : b - a ≤ δ
      · exact short_solution hf hk hK ha hb hab he u
      have hc : a ≤ b - δ := by linarith
      have hc' : b - δ ≤ b := by linarith
      obtain ⟨v, ev, hv⟩ := short_solution hf hk hK (ha.trans hc) hb hc'
        (by change _ ≤ δ; linarith) u
      push_cast at hs
      obtain ⟨w, ew, hw⟩ := ih (b - δ) (hc'.trans hb) hc (by linarith) (v (b - δ))
      obtain ⟨z, ez, hz⟩ := join hc hc' hw hv ew
      exact ⟨z, ez.trans ev, hz⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  exact h n 0 1 le_rfl le_rfl zero_le_one (by rw [sub_zero]; exact ((div_lt_iff₀ hd).mp hn).le) x

/-- Along any smooth curve in a real Banach space with a smooth metric,
each terminal vector extends to a smooth field parallel on the unit interval. -/
public theorem SmoothMetric.parallel_terminal (G : SmoothMetric V) {X : ℝ → V}
    (hx : ContDiff ℝ ∞ X) (v : V) : ∃ P, ContDiff ℝ ∞ P ∧ P 1 = v ∧ G.Parallel X P := by
  let A := fun t => -G.gamma (X t) (deriv X t)
  have ha : ContDiff ℝ ∞ A :=
    ((G.smooth_gamma.comp hx).clm_apply (contDiff_infty_iff_deriv.mp hx).2).neg
  obtain ⟨p, hp, hd⟩ := solve ha.continuous v
  let F := fun z : ℝ × V => ((1 : ℝ), A z.1 z.2)
  have hf : ContDiff ℝ ∞ F :=
    contDiff_const.prodMk ((ha.comp contDiff_fst).clm_apply contDiff_snd)
  have he (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt (fun s => (s, p s)) (F (t, p t)) I t :=
    (hasDerivAt_id' t).hasDerivWithinAt.prodMk (hd t ht)
  obtain ⟨w, hw, hwe, hw'⟩ := extend_solution hf he
  refine ⟨fun t => (w t).2, hw.snd,
    (congrArg Prod.snd (hwe (Set.right_mem_Icc.mpr zero_le_one))).trans hp,
    fun t ht => ?_⟩
  have h : HasDerivAt (fun t => (w t).2) (A (w t).1 (w t).2) t := (hw' t ht).snd
  change HasDerivAt (fun t => (w t).2) (A t (w t).2) t
  rw [hwe ht] at h ⊢
  exact h

end MathlibExt.Geometry.TorusCollapse
