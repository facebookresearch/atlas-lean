/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.OnePoint.PinchedSuspension.Collars
public import MathlibExt.Topology.Compactification.OnePoint.PinchedSuspension.Annulus
public import MathlibExt.Topology.Compactification.OnePoint.PinchedSuspension.Line
import Mathlib.Tactic

/-!
# Escape to the common point at infinity
-/

public noncomputable section
open Set Topology Filter OnePoint
open scoped unitInterval
namespace PinchedSuspension

lemma escape_real {K J : Type*} [TopologicalSpace K] [CompactSpace K]
    (L : Filter J) (f : J → K × ℝ) : Tendsto (fun j => OnePoint.some (f j)) L (𝓝 ∞) ↔
      Tendsto (fun j => |(f j).2|) L atTop := by
  rw [(collar_basis K).tendsto_right_iff, tendsto_atTop]; constructor
  · intro h R; filter_upwards [h (max 1 R) (lt_of_lt_of_le zero_lt_one (le_max_left ..))] with j hj
    exact (le_max_right 1 R).trans ((mem_collar K _ (f j).1 (f j).2).mp hj).le
  · intro h R _; filter_upwards [h (R+1)] with j hj
    exact (mem_collar K R (f j).1 (f j).2).mpr (by linarith)

lemma strip_escape {J : Type*} (L : Filter J) (f : J → strip) :
    Tendsto (fun j => OnePoint.some (f j)) L (𝓝 ∞) ↔ Tendsto (fun j => |(f j).val.2|) L atTop := by
  have h := stripProd.onePointCongr.isEmbedding.tendsto_nhds_iff
    (f := fun j => OnePoint.some (f j)) (y := (∞ : OnePoint strip)) (l := L)
  exact h.trans (escape_real L (fun j => stripProd (f j)))

private def gap (t : Ioo (0 : ℝ) 1) := min t.val (1 - t.val)
private lemma gap_pos (t : Ioo (0 : ℝ) 1) : 0 < gap t := lt_min t.2.1 (sub_pos.mpr t.2.2)
private lemma gap_cont : Continuous gap := by unfold gap; fun_prop

private lemma band_compact (e : ℝ) (he : 0 < e) : IsCompact {t : Ioo (0 : ℝ) 1 | e ≤ gap t} := by
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have eq : Subtype.val '' {t : Ioo (0 : ℝ) 1 | e ≤ gap t} = Icc e (1-e) := by
    ext y; constructor
    · rintro ⟨t,h,rfl⟩; change e ≤ min t.val (1-t.val) at h
      exact ⟨(le_min_iff.mp h).1, by linarith [(le_min_iff.mp h).2]⟩
    · rintro ⟨a,b⟩; refine ⟨⟨y,he.trans_le a, by linarith⟩,?_,rfl⟩; exact le_min a (by linarith)
  rw [eq]; exact isCompact_Icc

private lemma gap_escape {K J : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (L : Filter J) (f : J → K × Ioo (0 : ℝ) 1) : Tendsto (fun j => OnePoint.some (f j)) L (𝓝 ∞) ↔
      Tendsto (fun j => gap (f j).2) L (𝓝 0) := by
  rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff, Metric.tendsto_nhds]; constructor
  · intro h e he
    let B : Set (K × Ioo (0 : ℝ) 1) := univ ×ˢ {t | e ≤ gap t}
    have hc : IsCompact B := isCompact_univ.prod (band_compact e he)
    filter_upwards [h B ⟨hc.isClosed,hc⟩] with j hj
    have hx : f j ∉ B := by simpa using hj
    rw [Real.dist_eq, sub_zero, abs_of_pos (gap_pos _)]
    exact lt_of_not_ge fun hh => hx ⟨mem_univ _,hh⟩
  · rintro h A ⟨_,hc⟩; by_cases hn : A.Nonempty
    · obtain ⟨a,ha,hmin⟩ := hc.exists_isMinOn hn (gap_cont.comp continuous_snd).continuousOn
      filter_upwards [h _ (gap_pos a.2)] with j hj
      rw [Real.dist_eq, sub_zero, abs_of_pos (gap_pos _)] at hj; left
      exact ⟨f j,fun he => (not_lt_of_ge (hmin he)) hj,rfl⟩
    · have : A = ∅ := not_nonempty_iff_eq_empty.mp hn; subst A; simp

/-- **Escape to infinity in the open annulus depends only on distance to either radial end.**
Writing $s=x^2+y^2$, finite points of the annulus tend to infinity in its one-point
compactification exactly when $\min(s-1,2-s)$ tends to zero. This holds for arbitrary filters;
the points need not stay near the same boundary circle.

Source: Derived here for the annulus compactification posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.5x(1), printed p. 102. -/
lemma annulus_escape {J : Type*} (L : Filter J) (f : J → annulus) :
    Tendsto (fun j => OnePoint.some (f j)) L (𝓝 ∞) ↔ Tendsto (fun j =>
      let s := (f j).val.1^2 + (f j).val.2^2; min (s-1) (2-s)) L (𝓝 0) := by
  have h := polar.onePointCongr.isEmbedding.tendsto_nhds_iff
    (f := fun j => OnePoint.some (f j)) (y := (∞ : OnePoint annulus)) (l := L)
  refine h.trans ((gap_escape L (fun j => polar (f j))).trans ?_)
  simp only [gap, polar_height, show ∀ a : ℝ, 1 - (a - 1) = 2 - a from fun a => by ring]

end PinchedSuspension
