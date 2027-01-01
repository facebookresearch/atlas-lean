/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Knot.CappedArc.Arcs
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Changing the speeds on two arcs

Lift a continuous strictly increasing parametrization of one traversal to
the entire line. The two pieces may have different speeds at their join.
-/

public section

namespace MathlibExt.Topology.Knot.CappedArc

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open Set Filter _root_.Topology
open scoped ContDiff

private theorem lift_interval {w : ℝ → ℝ} (hc : ContinuousOn w (Icc 0 1))
    (hm : StrictMonoOn w (Icc 0 1)) (he : w 1 = w 0 + 1) :
    Continuous (fun x : ℝ => w (Int.fract x) + ⌊x⌋) ∧
    StrictMono (fun x : ℝ => w (Int.fract x) + ⌊x⌋) := by
  constructor
  · have h : Continuous ((fun t => w t - t) ∘ Int.fract) :=
      (hc.sub continuousOn_id).comp_fract'' (by simp [he])
    refine (h.add continuous_id).congr fun t => ?_
    change w (Int.fract t) - Int.fract t + t = w (Int.fract t) + ⌊t⌋
    unfold Int.fract
    ring
  intro x y hxy
  have hx : Int.fract x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hy : Int.fract y ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  rcases (Int.floor_mono hxy.le).eq_or_lt with h | h
  · have e : Int.fract x < Int.fract y := by
      unfold Int.fract
      rw [h]
      exact sub_lt_sub_right hxy _
    dsimp only
    rw [h]
    exact add_lt_add_left (hm hx hy e) _
  · have e : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast Int.add_one_le_of_lt h
    dsimp only
    linarith [hm hx (right_mem_Icc.mpr zero_le_one) (Int.fract_lt_one x),
      hm.monotoneOn (left_mem_Icc.mpr zero_le_one) hy hy.1]

/-- Let a continuous simple period-one loop with local strict projections trace
two arcs on `[0,1]` by continuous parameters, the first strictly increasing and
the second strictly decreasing. If they agree at the finish and the second
starts one period later than the first, the two-arc traversal and the loop
have the same eventual rounded comparison with any fixed parametrization. -/
theorem tour_iff {f u v : ℝ → R3} (hf : Loop f) (hr : LocalRise f) {a b : ℝ → ℝ}
    (ca : ContinuousOn a (Icc 0 1)) (cb : ContinuousOn b (Icc 0 1))
    (ma : StrictMonoOn a (Icc 0 1)) (mb : StrictAntiOn b (Icc 0 1))
    (h₀ : b 0 = a 0 + 1) (h₁ : b 1 = a 1)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, f (a t) = u t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, f (b t) = v t)
    (g : ℝ → R3) : RoundedTo (tour u v) g ↔ RoundedTo f g := by
  let w := fun t : ℝ => if t ≤ 1 / 2 then a (2 * t) else b (2 - 2 * t)
  have l {t} (h : t ≤ 1 / 2) : w t = a (2 * t) := ite_eq_left h
  have r {t} (h : 1 / 2 ≤ t) : w t = b (2 - 2 * t) := by
    rcases h.eq_or_lt with rfl | h
    · norm_num [w, h₁]
    · exact ite_eq_right h.not_ge
  have la : MapsTo (fun t : ℝ => 2 * t) (Icc 0 (1 / 2)) (Icc 0 1) :=
    fun _ h => by constructor <;> dsimp <;> linarith [h.1, h.2]
  have rb : MapsTo (fun t : ℝ => 2 - 2 * t) (Icc (1 / 2) 1) (Icc 0 1) :=
    fun _ h => by constructor <;> dsimp <;> linarith [h.1, h.2]
  have hc : ContinuousOn w (Icc 0 1) := by
    have hl : ContinuousOn w (Icc 0 (1 / 2)) :=
      (ca.comp (by fun_prop) la).congr fun _ h => l h.2
    have hr : ContinuousOn w (Icc (1 / 2) 1) :=
      (cb.comp (by fun_prop) rb).congr fun _ h => r h.1
    have h := hl.union_of_isClosed hr isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at h
  have hm : StrictMonoOn w (Icc 0 1) := by
    have hl : StrictMonoOn w (Icc 0 (1 / 2)) := by
      intro x hx y hy he
      rw [l hx.2, l hy.2]
      exact ma (la hx) (la hy) (by dsimp; linarith)
    have hr : StrictMonoOn w (Icc (1 / 2) 1) := by
      intro x hx y hy he
      rw [r hx.1, r hy.1]
      exact mb (rb hy) (rb hx) (by dsimp; linarith)
    have h := hl.union hr (isGreatest_Icc (by norm_num)) (isLeast_Icc (by norm_num))
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at h
  obtain ⟨ct, mt⟩ := lift_interval hc hm (by norm_num [w, h₀])
  let e := fun x : ℝ => w (Int.fract x) + (⌊x⌋ : ℝ)
  have ep (x) : e (x + 1) = e x + 1 := by simp [e, add_assoc]
  have eq : f ∘ e = tour u v := by
    ext1 x
    simp only [e, tour, Function.comp_apply]
    rw [show (⌊x⌋ : ℝ) = ⌊x⌋ • (1 : ℝ) by simp, hf.periodic.zsmul ⌊x⌋]
    split_ifs with h
    · rw [l h, hu _ (la ⟨Int.fract_nonneg _, h⟩)]
    · rw [r (le_of_not_ge h), hv _ (rb ⟨le_of_not_ge h, (Int.fract_lt_one _).le⟩)]
  rw [← eq]
  exact hf.roundedTo_comp hr ct mt ep g

end MathlibExt.Topology.Knot.CappedArc
