/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Linarith

/-!
# Smooth extension of a solution on a closed interval

Join short local solutions through the two endpoints to the given
solution. The derivatives agree at the joins by the equation.
A smooth cutoff outside the unit interval makes the extension global.
-/

namespace MathlibExt.Geometry.TorusCollapse

local notation "∞" => ((⊤ : ENat) : WithTop ENat)
local notation "I" => Set.Icc (0 : ℝ) 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → E} {z : ℝ → E}

private theorem smooth_solution {s : Set ℝ} (hs : IsOpen s) (hf : ContDiff ℝ ∞ F)
    (hz : ∀ t ∈ s, HasDerivAt z (F (z t)) t) : ContDiffOn ℝ ∞ z s := by
  have hd : DifferentiableOn ℝ z s :=
    fun t ht => (hz t ht).differentiableAt.differentiableWithinAt
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr hd.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨hd, by simp, ?_⟩
    exact ((hf.of_le (by simp)).comp_contDiffOn ih).congr (fun t ht => (hz t ht).deriv)

private theorem longer_solution [CompleteSpace E] (hf : ContDiff ℝ ∞ F)
    (hz : ∀ t ∈ I, HasDerivWithinAt z (F (z t)) I t) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ w : ℝ → E, Set.EqOn w z I ∧
      ∀ t ∈ Set.Ioo (-a) (1 + b), HasDerivAt w (F (w t)) t := by
  have hl (t : ℝ) := (hf.of_le (by simp : (1 : WithTop ENat) ≤ ∞)).contDiffAt
    (x := z t) |>.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t
  obtain ⟨l, el, a, ha, dl⟩ := hl 0
  obtain ⟨r, er, b, hb, dr⟩ := hl 1
  let w := fun t => if t < 0 then l t else if 1 < t then r t else z t
  have hw : Set.EqOn w z I := fun t ht => by simp [w, not_lt.mpr ht.1, not_lt.mpr ht.2]
  have wl : Set.EqOn w l (Set.Iic 0) := by
    intro t ht
    rcases lt_or_eq_of_le ht with h | rfl
    · simp [w, h]
    · simp [w, el]
  have wr : Set.EqOn w r (Set.Ici 1) := by
    intro t ht
    rcases lt_or_eq_of_le ht with h | rfl
    · simp [w, h, show ¬ t < 0 by linarith]
    · simp [w, er]
  have ml (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt w (F (w t)) I t := by
    rw [hw ht]
    exact (hz t ht).congr hw (hw ht)
  refine ⟨a, ha, b, hb, w, hw, fun t ht => ?_⟩
  have left (h : t ≤ 0) : HasDerivWithinAt w (F (w t)) (Set.Iic 0) t := by
    rw [wl h]
    exact (dl t ⟨by linarith [ht.1], by linarith⟩).hasDerivWithinAt.congr wl (wl h)
  have right (h : 1 ≤ t) : HasDerivWithinAt w (F (w t)) (Set.Ici 1) t := by
    rw [wr h]
    exact (dr t ⟨by linarith, ht.2⟩).hasDerivWithinAt.congr wr (wr h)
  rcases lt_trichotomy t 0 with h | rfl | h
  · exact (left h.le).hasDerivAt (Iic_mem_nhds h)
  · apply ((left le_rfl).union (ml 0 ⟨le_rfl, zero_le_one⟩)).hasDerivAt
    exact Filter.mem_of_superset (Iic_mem_nhds zero_lt_one) (by
      intro u hu
      exact (le_total u 0).imp_right fun h => ⟨h, hu⟩)
  rcases lt_trichotomy t 1 with h' | rfl | h'
  · exact (ml t ⟨h.le, h'.le⟩).hasDerivAt (Icc_mem_nhds h h')
  · apply ((right le_rfl).union (ml 1 ⟨zero_le_one, le_rfl⟩)).hasDerivAt
    exact Filter.mem_of_superset (Ici_mem_nhds zero_lt_one) (by
      intro u hu
      exact (le_total 1 u).imp_right fun h => ⟨hu, h⟩)
  · exact (right h'.le).hasDerivAt (Ici_mem_nhds h')

/-- A solution of a smooth autonomous equation in a real Banach space
on the closed unit interval with one-sided endpoint derivatives extends
to a globally smooth curve satisfying the equation on that interval. -/
public theorem extend_solution [CompleteSpace E] (hf : ContDiff ℝ ∞ F)
    (hz : ∀ t ∈ I, HasDerivWithinAt z (F (z t)) I t) :
    ∃ w : ℝ → E, ContDiff ℝ ∞ w ∧ Set.EqOn w z I ∧
      ∀ t ∈ I, HasDerivAt w (F (w t)) t := by
  obtain ⟨a, ha, b, hb, w, hw, hd⟩ := longer_solution hf hz
  have hs := smooth_solution isOpen_Ioo hf hd
  let δ := min a b
  have hδ : 0 < δ := lt_min ha hb
  let f : ContDiffBump ((1 : ℝ) / 2) :=
    ⟨1 / 2 + δ / 3, 1 / 2 + δ / 2, by positivity, by linarith⟩
  let g := fun t => f t • w t
  have he (t : ℝ) (ht : t ∈ I) : Filter.EventuallyEq (nhds t) g w := by
    have h : t ∈ Metric.ball ((1 : ℝ)/2) f.rIn := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      change -(1 / 2 + δ / 3) < _ ∧ _ < 1 / 2 + δ / 3
      constructor <;> linarith [ht.1, ht.2]
    exact (f.eventuallyEq_one_of_mem_ball h).mono fun s hs => by simp [g, hs]
  refine ⟨g, contDiff_iff_contDiffAt.mpr fun t => ?_, fun t ht =>
    (he t ht).eq_of_nhds.trans (hw ht), fun t ht => ?_⟩
  · by_cases ht : t ∈ Set.Ioo (-a) (1 + b)
    · exact f.contDiffAt.smul (hs.contDiffAt (isOpen_Ioo.mem_nhds ht))
    have h : f.rOut < dist t (1 / 2) := by
      rw [Real.dist_eq, lt_abs]
      change 1 / 2 + δ / 2 < _ ∨ 1 / 2 + δ / 2 < _
      simp only [Set.mem_Ioo, not_and_or, not_lt] at ht
      rcases ht with hl | hr
      · right; linarith [show δ ≤ a from min_le_left _ _]
      · left; linarith [show δ ≤ b from min_le_right _ _]
    have hf' : ∀ᶠ u in nhds t, f.rOut < dist u (1 / 2) :=
      (continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds h)
    refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq (hf'.mono ?_)
    exact fun u hu => by simp [g, f.zero_of_le_dist hu.le]
  · rw [(he t ht).eq_of_nhds]
    exact (hd t ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr_of_eventuallyEq (he t ht)

end MathlibExt.Geometry.TorusCollapse
