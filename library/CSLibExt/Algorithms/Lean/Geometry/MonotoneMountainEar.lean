/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.PlanarConvexHullShared
public import MathlibExt.Geometry.PolygonTriangulation
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.Compact

/-!
# Ear of a monotone mountain

## i. Overview

For a simple polygon with vertices `p₀, …, pₙ` (`n ≥ 3`) whose `x`-coordinates strictly
increase and whose intermediate vertices lie strictly above the base line `p₀ pₙ`, this module
identifies the polygon region explicitly as the region between the linear base segment from
`p₀` to `pₙ` and the continuous piecewise-linear upper chain joining `p₀, p₁, …, pₙ`.
Using connectedness of the open mountain and of the complement of the closed mountain, it proves
`interior P` equals the open mountain. It then shows that the leftmost vertex maximizing signed
height above the base is an intermediate convex vertex, and that every intermediate convex
vertex determines an internal diagonal between its neighbors.

## ii. Key results

- `monotoneMountain_exists_convex_and_isDiagonal`:
  existence of a leftmost maximum-height intermediate convex vertex and the diagonal property.

## iii. Table of contents

- A. Orientation and linear interpolation helpers
- B. Piecewise-linear upper boundary
- C. Mountain region and its interior
- D. Main theorem

## iv. References

- [J. Erickson, *Computational Topology: Simple Polygons* (§1.4, proof of the Diagonal Lemma,
  pp. 7–8)][erickson2023simplepolygons].
- [J. O'Rourke, *Art Gallery Theorems and Algorithms* (§1.3.1, proof of Theorem 1.2, p. 12,
  and §1.3.2, Fig. 1.21b case, p. 22)][orourke1987artgallery].
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Geometry.PolygonTriangulation

open MathlibExt.Geometry.PolygonTriangulation (IsPolygonRegion diagonalAndTriangulationDefinitions)
open MathlibExt.Geometry.SegmentVisibilityShared (edge)
open Set

/-! ## A. Orientation and linear interpolation helpers -/

private lemma planarTurn_eq (a b c : ℝ × ℝ) :
    planarTurn a b c = (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) := by
  simp [planarTurn, Matrix.det_fin_two]

private lemma planarTurn_self_mid (a b : ℝ × ℝ) : planarTurn a b b = 0 := by
  simp [planarTurn_eq]; ring

private lemma planarTurn_self_right (a b : ℝ × ℝ) : planarTurn a b a = 0 := by
  simp [planarTurn_eq]

private lemma planarTurn_cycle (a b c : ℝ × ℝ) : planarTurn b c a = planarTurn a b c := by
  simp [planarTurn_eq]; ring

private lemma planarTurn_lineMap_right (a b c d : ℝ × ℝ) (t : ℝ) :
    planarTurn a b ((1 - t) • c + t • d) =
      (1 - t) * planarTurn a b c + t * planarTurn a b d := by
  simp [planarTurn_eq]; ring

private noncomputable def segY (a b : ℝ × ℝ) (x : ℝ) : ℝ :=
  a.2 + (b.2 - a.2) / (b.1 - a.1) * (x - a.1)

private lemma segY_left (a b : ℝ × ℝ) : segY a b a.1 = a.2 := by
  simp [segY]

private lemma segY_right {a b : ℝ × ℝ} (h : a.1 ≠ b.1) : segY a b b.1 = b.2 := by
  have hne : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr h.symm
  simp only [segY]
  field_simp [hne]
  ring

private lemma segY_continuous (a b : ℝ × ℝ) : Continuous (segY a b) := by
  unfold segY
  fun_prop

private lemma planarTurn_eq_mul_sub_segY {a b : ℝ × ℝ} (h : a.1 ≠ b.1) (q : ℝ × ℝ) :
    planarTurn a b q = (b.1 - a.1) * (q.2 - segY a b q.1) := by
  have hne : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr h.symm
  rw [planarTurn_eq, segY]
  field_simp [hne]
  ring

private lemma segY_affine_combo {a b c d : ℝ × ℝ} (h : a.1 ≠ b.1) (t : ℝ) :
    segY a b ((1 - t) * c.1 + t * d.1) =
      (1 - t) * segY a b c.1 + t * segY a b d.1 := by
  have hne : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr h.symm
  simp only [segY]
  field_simp [hne]
  ring

private lemma mem_segment_iff_segY {a b q : ℝ × ℝ} (h : a.1 < b.1) :
    q ∈ segment ℝ a b ↔ a.1 ≤ q.1 ∧ q.1 ≤ b.1 ∧ q.2 = segY a b q.1 := by
  have hpos : 0 < b.1 - a.1 := sub_pos.mpr h
  have hne : b.1 - a.1 ≠ 0 := ne_of_gt hpos
  constructor
  · rintro ⟨u, v, hu, hv, huv, rfl⟩
    have hu_eq : u = 1 - v := by linarith
    have hq1 : (u • a + v • b).1 = a.1 + v * (b.1 - a.1) := by
      simp [hu_eq]; ring
    have hq2 : (u • a + v • b).2 = a.2 + v * (b.2 - a.2) := by
      simp [hu_eq]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hq1]; nlinarith
    · rw [hq1]; nlinarith
    · rw [hq1, hq2, segY]; field_simp [hne]; ring
  · rintro ⟨h1, h2, hy⟩
    refine ⟨1 - (q.1 - a.1) / (b.1 - a.1), (q.1 - a.1) / (b.1 - a.1), ?_, ?_, ?_, ?_⟩
    · have : (q.1 - a.1) / (b.1 - a.1) ≤ 1 := by
        rw [div_le_one hpos]; linarith
      linarith
    · exact div_nonneg (sub_nonneg.mpr h1) hpos.le
    · ring
    · ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        field_simp [hne]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hy, segY]
        field_simp [hne]; ring

/-! ## B. Piecewise-linear upper boundary -/

private noncomputable def upperPiece {n : ℕ} (p : Fin (n + 1) → ℝ × ℝ) :
    (k : ℕ) → k < n → ℝ → ℝ
  | 0, _, x => segY (p ⟨0, Nat.succ_pos n⟩) (p ⟨1, by omega⟩) x
  | k + 1, hk, x =>
    if x ≤ (p ⟨k + 1, by omega⟩).1 then upperPiece p k (by omega) x
    else segY (p ⟨k + 1, by omega⟩) (p ⟨k + 2, by omega⟩) x

private lemma upperPiece_eq_segY {n : ℕ} {p : Fin (n + 1) → ℝ × ℝ}
    (hx : StrictMono fun i => (p i).1) :
    ∀ (m : ℕ) (hm : m < n) (k : ℕ) (hk : k ≤ m) {x : ℝ},
      (p ⟨k, by omega⟩).1 ≤ x → x ≤ (p ⟨k + 1, by omega⟩).1 →
      upperPiece p m hm x = segY (p ⟨k, by omega⟩) (p ⟨k + 1, by omega⟩) x
  | 0, _, k, hk, _, _, _ => by
    have : k = 0 := Nat.eq_zero_of_le_zero hk
    subst this
    rfl
  | m + 1, hm, k, hk, x, hx1, hx2 => by
    unfold upperPiece
    by_cases hkm : k = m + 1
    · subst hkm
      split_ifs with hle
      · have heq : x = (p ⟨m + 1, by omega⟩).1 := le_antisymm hle hx1
        rw [heq, segY_left]
        have hprev := upperPiece_eq_segY hx m (by omega) m le_rfl
          (hx.monotone (show (⟨m, by omega⟩ : Fin (n + 1)) ≤ ⟨m + 1, by omega⟩ by
            exact Fin.mk_le_mk.mpr (by omega))) le_rfl
        rw [hprev]
        exact segY_right (hx (show (⟨m, by omega⟩ : Fin (n + 1)) < ⟨m + 1, by omega⟩ by
          exact Fin.mk_lt_mk.mpr (by omega))).ne
      · rfl
    · have hk' : k ≤ m := by omega
      have hle_m : x ≤ (p ⟨m + 1, by omega⟩).1 :=
        le_trans hx2 (hx.monotone
          (show (⟨k + 1, by omega⟩ : Fin (n + 1)) ≤ ⟨m + 1, by omega⟩ by
            exact Fin.mk_le_mk.mpr (by omega)))
      simp only [ite_eq_left hle_m]
      exact upperPiece_eq_segY hx m (by omega) k hk' hx1 hx2

private lemma convex_combo_lt {u v a b c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (ha : a < c) (hb : b < c) : u * a + v * b < c := by
  have hc : u * c + v * c = c := by rw [← add_mul, huv, one_mul]
  by_cases hu0 : u = 0
  · rw [hu0] at huv ⊢
    have hv1 : v = 1 := by linarith
    rw [hv1]; linarith
  · have h1 : u * a < u * c := mul_lt_mul_of_pos_left ha (lt_of_le_of_ne hu (Ne.symm hu0))
    have h2 : v * b ≤ v * c := mul_le_mul_of_nonneg_left hb.le hv
    linarith

private lemma lt_convex_combo {u v a b c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (ha : c < a) (hb : c < b) : c < u * a + v * b := by
  have hc : u * c + v * c = c := by rw [← add_mul, huv, one_mul]
  by_cases hu0 : u = 0
  · rw [hu0] at huv ⊢
    have hv1 : v = 1 := by linarith
    rw [hv1]; linarith
  · have h1 : u * c < u * a := mul_lt_mul_of_pos_left ha (lt_of_le_of_ne hu (Ne.symm hu0))
    have h2 : v * c ≤ v * b := mul_le_mul_of_nonneg_left hb.le hv
    linarith

private lemma upperPiece_continuous {n : ℕ} {p : Fin (n + 1) → ℝ × ℝ}
    (hx : StrictMono fun i => (p i).1) :
    ∀ (m : ℕ) (hm : m < n), Continuous (upperPiece p m hm)
  | 0, _ => segY_continuous _ _
  | m + 1, hm => by
    change Continuous fun x =>
      if x ≤ (p ⟨m + 1, by omega⟩).1 then upperPiece p m (by omega) x
      else segY (p ⟨m + 1, by omega⟩) (p ⟨m + 2, by omega⟩) x
    refine Continuous.if_le (upperPiece_continuous hx m (by omega))
      (segY_continuous _ _) continuous_id continuous_const ?_
    intro x hxeq
    have hprev := upperPiece_eq_segY hx m (by omega) m le_rfl
      (hx.monotone (show (⟨m, by omega⟩ : Fin (n + 1)) ≤ ⟨m + 1, by omega⟩ by
        exact Fin.mk_le_mk.mpr (by omega))) le_rfl
    have hxr : x = (p ⟨m + 1, by omega⟩).1 := hxeq
    rw [hxr, hprev, segY_left]
    exact segY_right (hx (show (⟨m, by omega⟩ : Fin (n + 1)) < ⟨m + 1, by omega⟩ by
      exact Fin.mk_lt_mk.mpr (by omega))).ne

private lemma exists_interval_index {n : ℕ} (hn : 1 ≤ n) {p : Fin (n + 1) → ℝ × ℝ}
    {x : ℝ} (h1 : (p 0).1 ≤ x) (h2 : x ≤ (p (Fin.last n)).1) :
    ∃ k : ℕ, ∃ hk : k < n,
      (p ⟨k, by omega⟩).1 ≤ x ∧ x ≤ (p ⟨k + 1, by omega⟩).1 := by
  have aux : ∀ m : ℕ, (hm : m ≤ n) → (p 0).1 ≤ x → x ≤ (p ⟨m, by omega⟩).1 →
      1 ≤ m → ∃ k : ℕ, ∃ _ : k < m,
        (p ⟨k, by omega⟩).1 ≤ x ∧ x ≤ (p ⟨k + 1, by omega⟩).1 := by
    intro m
    induction m with
    | zero => intro _ _ _ h; omega
    | succ m ih =>
      intro hm hl hr _
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · exact ⟨0, by omega, hl, hr⟩
      · by_cases hle : x ≤ (p ⟨m, by omega⟩).1
        · obtain ⟨k, hk, hk1, hk2⟩ := ih (by omega) hl hle (by omega)
          exact ⟨k, by omega, hk1, hk2⟩
        · exact ⟨m, by omega, le_of_not_ge hle, hr⟩
  obtain ⟨k, hk, hk1, hk2⟩ := aux n le_rfl h1 h2 hn
  exact ⟨k, hk, hk1, hk2⟩

private lemma finRotate_val_lt {n : ℕ} {i : Fin (n + 1)} (hi : i.1 < n) :
    (finRotate (n + 1) i).1 = i.1 + 1 :=
  coe_finRotate_of_ne_last (fun h => by have := congrArg Fin.val h; simp at this; omega)

private lemma finRotate_last_eq_zero {n : ℕ} :
    finRotate (n + 1) (Fin.last n) = 0 :=
  finRotate_last

private lemma finRotate_symm_val_of_pos {n : ℕ} {i : Fin (n + 1)} (h0 : 0 < i) :
    ((finRotate (n + 1)).symm i).1 = i.1 - 1 :=
  coe_finRotate_symm_of_ne_zero (ne_of_gt h0)

/-! ## C. Mountain region and its interior -/

private lemma subset_or_disjoint_of_isPreconnected_compl_frontier {s P : Set (ℝ × ℝ)}
    (hs : IsPreconnected s) (hd : s ⊆ (frontier P)ᶜ) :
    s ⊆ P ∨ Disjoint s P := by
  have hcov : s ⊆ interior P ∪ (closure P)ᶜ := by
    intro q hq
    have hqf : q ∉ closure P \ interior P := by
      rw [← frontier]
      exact hd hq
    by_cases hqc : q ∈ closure P
    · left
      by_contra hqi
      exact hqf ⟨hqc, hqi⟩
    · exact Or.inr hqc
  have hne : (s ∩ interior P).Nonempty → s ⊆ P := by
    intro h1
    by_cases h2 : (s ∩ (closure P)ᶜ).Nonempty
    · exfalso
      obtain ⟨x, hx, hx1, hx2⟩ :=
        hs (interior P) (closure P)ᶜ isOpen_interior isClosed_closure.isOpen_compl hcov h1 h2
      exact hx2 (subset_closure (interior_subset hx1))
    · intro q hq
      rcases hcov hq with hqi | hqc
      · exact interior_subset hqi
      · exact (h2 ⟨q, hq, hqc⟩).elim
  by_cases h1 : (s ∩ interior P).Nonempty
  · exact Or.inl (hne h1)
  · right
    refine Set.disjoint_left.mpr fun q hq hqP => ?_
    rcases hcov hq with hqi | hqc
    · exact h1 ⟨q, hq, hqi⟩
    · exact hqc (subset_closure hqP)

private lemma isPreconnected_union_iUnion_meeting {α : Type*} {s : Set (ℝ × ℝ)}
    {F : α → Set (ℝ × ℝ)} (hs : IsPreconnected s) (hsne : s.Nonempty)
    (hF : ∀ a, IsPreconnected (F a)) (hinter : ∀ a, (s ∩ F a).Nonempty) :
    IsPreconnected (s ∪ ⋃ a, F a) := by
  obtain ⟨x₀, hx₀⟩ := hsne
  have heq : s ∪ ⋃ a, F a = ⋃₀ ({s} ∪ Set.range fun a => s ∪ F a) := by
    ext x
    simp only [mem_union, mem_iUnion, mem_sUnion, mem_singleton_iff, mem_range]
    constructor
    · rintro (hx | ⟨a, hxa⟩)
      · exact ⟨s, Or.inl rfl, hx⟩
      · exact ⟨s ∪ F a, Or.inr ⟨a, rfl⟩, Or.inr hxa⟩
    · rintro ⟨t, rfl | ⟨a, rfl⟩, hx⟩
      · exact Or.inl hx
      · rcases hx with hxs | hxa
        · exact Or.inl hxs
        · exact Or.inr ⟨a, hxa⟩
  rw [heq]
  refine isPreconnected_sUnion x₀ _ ?_ ?_
  · rintro t (rfl | ⟨a, rfl⟩)
    · exact hx₀
    · exact Or.inl hx₀
  · rintro t (rfl | ⟨a, rfl⟩)
    · exact hs
    · exact hs.union' (hinter a) (hF a)

private lemma monotoneMountain_interior_eq {n : ℕ} (hn : 3 ≤ n)
    (p : Fin (n + 1) → ℝ × ℝ) (P : Set (ℝ × ℝ)) (hP : IsPolygonRegion p P)
    (hx : StrictMono fun i => (p i).1)
    (habove : ∀ i, 0 < i → i < Fin.last n → 0 < planarTurn (p 0) (p (Fin.last n)) (p i)) :
    interior P =
      {q : ℝ × ℝ | (p 0).1 < q.1 ∧ q.1 < (p (Fin.last n)).1 ∧
        segY (p 0) (p (Fin.last n)) q.1 < q.2 ∧
        q.2 < upperPiece p (n - 1) (by omega) q.1} := by
  set x0 := (p 0).1
  set xn := (p (Fin.last n)).1
  set base := segY (p 0) (p (Fin.last n))
  set upper := upperPiece p (n - 1) (by omega)
  set M : Set (ℝ × ℝ) :=
    {q | x0 ≤ q.1 ∧ q.1 ≤ xn ∧ base q.1 ≤ q.2 ∧ q.2 ≤ upper q.1}
  set Mo : Set (ℝ × ℝ) := {q | x0 < q.1 ∧ q.1 < xn ∧ base q.1 < q.2 ∧ q.2 < upper q.1}
  have hx0n : x0 < xn := hx (show (0 : Fin (n + 1)) < Fin.last n from by
    change (0 : ℕ) < n; omega)
  have hbase_cont : Continuous base := segY_continuous _ _
  have hupper_cont : Continuous upper := upperPiece_continuous hx (n - 1) (by omega)
  have hbase_le_vert : ∀ i : Fin (n + 1), base (p i).1 ≤ (p i).2 := by
    intro i
    by_cases h0 : i = 0
    · subst h0; simp [base, segY_left]
    · by_cases hl : i = Fin.last n
      · subst hl; simp [base, segY_right hx0n.ne]
      · have hpos := habove i (Fin.pos_of_ne_zero h0) (Fin.lt_last_iff_ne_last.mpr hl)
        rw [planarTurn_eq_mul_sub_segY hx0n.ne] at hpos
        have hdiff : 0 < xn - x0 := sub_pos.mpr hx0n
        nlinarith
  have hbase_lt_vert : ∀ i : Fin (n + 1), 0 < i → i < Fin.last n →
      base (p i).1 < (p i).2 := by
    intro i h0 hl
    have hpos := habove i h0 hl
    rw [planarTurn_eq_mul_sub_segY hx0n.ne] at hpos
    have hdiff : 0 < xn - x0 := sub_pos.mpr hx0n
    nlinarith
  have hupper_at : ∀ i : Fin (n + 1), upper (p i).1 = (p i).2 := by
    intro i
    by_cases hl : i.1 < n
    · have := upperPiece_eq_segY hx (n - 1) (by omega) i.1 (by omega) le_rfl
        (hx.monotone (show i ≤ ⟨i.1 + 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega)))
      simpa [upper, segY_left] using this
    · have hi : i.1 = n := by omega
      have hlast : i = Fin.last n := Fin.ext hi
      subst hlast
      have hheq : (⟨n - 1 + 1, by omega⟩ : Fin (n + 1)) = Fin.last n :=
        Fin.ext (by simp; omega)
      have hlt : (p ⟨n - 1, by omega⟩).1 < (p ⟨n - 1 + 1, by omega⟩).1 :=
        hx (Fin.mk_lt_mk.mpr (by omega))
      have hstep := upperPiece_eq_segY hx (n - 1) (by omega) (n - 1) le_rfl
        (hx.monotone (show (⟨n - 1, by omega⟩ : Fin (n + 1)) ≤ ⟨n - 1 + 1, by omega⟩ from
          Fin.mk_le_mk.mpr (by omega)))
        (le_refl (p ⟨n - 1 + 1, by omega⟩).1)
      have hval : upperPiece p (n - 1) (by omega) (p (Fin.last n)).1 = (p (Fin.last n)).2 := by
        rw [← hheq, hstep, segY_right hlt.ne]
      exact hval
  have hbase_le_upper : ∀ x ∈ Set.Icc x0 xn, base x ≤ upper x := by
    intro x ⟨h1, h2⟩
    obtain ⟨k, hk, hk1, hk2⟩ := exists_interval_index (by omega) h1 h2
    have hlt : (p ⟨k, by omega⟩).1 < (p ⟨k + 1, by omega⟩).1 :=
      hx (Fin.mk_lt_mk.mpr (by omega))
    have hux : upper x = segY (p ⟨k, by omega⟩) (p ⟨k + 1, by omega⟩) x :=
      upperPiece_eq_segY hx (n - 1) (by omega) k (by omega) hk1 hk2
    set t := (x - (p ⟨k, by omega⟩).1) / ((p ⟨k + 1, by omega⟩).1 - (p ⟨k, by omega⟩).1)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hk1) (sub_pos.mpr hlt).le
    have ht1 : t ≤ 1 := by rw [div_le_one (sub_pos.mpr hlt)]; linarith
    have hxrep : x = (1 - t) * (p ⟨k, by omega⟩).1 + t * (p ⟨k + 1, by omega⟩).1 := by
      simp only [t]; field_simp [(sub_pos.mpr hlt).ne']; ring
    have huy : upper x = (1 - t) * (p ⟨k, by omega⟩).2 + t * (p ⟨k + 1, by omega⟩).2 := by
      rw [hux, segY]; simp only [t]; field_simp [(sub_pos.mpr hlt).ne']; ring
    have hby : base x =
        (1 - t) * base (p ⟨k, by omega⟩).1 + t * base (p ⟨k + 1, by omega⟩).1 := by
      rw [hxrep]; exact segY_affine_combo hx0n.ne t
    have hbl := hbase_le_vert ⟨k, by omega⟩
    have hbr := hbase_le_vert ⟨k + 1, by omega⟩
    rw [hby, huy]
    nlinarith
  have hbase_lt_upper : ∀ x ∈ Set.Ioo x0 xn, base x < upper x := by
    intro x ⟨h1, h2⟩
    obtain ⟨k, hk, hk1, hk2⟩ := exists_interval_index (by omega) h1.le h2.le
    have hlt : (p ⟨k, by omega⟩).1 < (p ⟨k + 1, by omega⟩).1 :=
      hx (Fin.mk_lt_mk.mpr (by omega))
    have hux : upper x = segY (p ⟨k, by omega⟩) (p ⟨k + 1, by omega⟩) x :=
      upperPiece_eq_segY hx (n - 1) (by omega) k (by omega) hk1 hk2
    set t := (x - (p ⟨k, by omega⟩).1) / ((p ⟨k + 1, by omega⟩).1 - (p ⟨k, by omega⟩).1)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hk1) (sub_pos.mpr hlt).le
    have ht1 : t ≤ 1 := by rw [div_le_one (sub_pos.mpr hlt)]; linarith
    have hxrep : x = (1 - t) * (p ⟨k, by omega⟩).1 + t * (p ⟨k + 1, by omega⟩).1 := by
      simp only [t]; field_simp [(sub_pos.mpr hlt).ne']; ring
    have huy : upper x = (1 - t) * (p ⟨k, by omega⟩).2 + t * (p ⟨k + 1, by omega⟩).2 := by
      rw [hux, segY]; simp only [t]; field_simp [(sub_pos.mpr hlt).ne']; ring
    have hby : base x =
        (1 - t) * base (p ⟨k, by omega⟩).1 + t * base (p ⟨k + 1, by omega⟩).1 := by
      rw [hxrep]; exact segY_affine_combo hx0n.ne t
    have hbl := hbase_le_vert ⟨k, by omega⟩
    have hbr := hbase_le_vert ⟨k + 1, by omega⟩
    rw [hby, huy]
    by_cases hk0 : k = 0
    · subst hk0
      have ht_pos : 0 < t := div_pos (sub_pos.mpr h1) (sub_pos.mpr hlt)
      have h1lt : base (p ⟨1, by omega⟩).1 < (p ⟨1, by omega⟩).2 :=
        hbase_lt_vert ⟨1, by omega⟩ (by change (0 : ℕ) < 1; omega)
          (by change 1 < n; omega)
      nlinarith
    · by_cases hkl : k + 1 = n
      · have ht_lt : t < 1 := by
          rw [div_lt_one (sub_pos.mpr hlt)]
          have heq : (⟨k + 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext hkl
          rw [heq]; linarith
        have hklt : base (p ⟨k, by omega⟩).1 < (p ⟨k, by omega⟩).2 :=
          hbase_lt_vert ⟨k, by omega⟩ (by change 0 < k; omega)
            (by change k < n; omega)
        nlinarith
      · have h1lt : base (p ⟨k, by omega⟩).1 < (p ⟨k, by omega⟩).2 :=
          hbase_lt_vert ⟨k, by omega⟩ (by change 0 < k; omega)
            (by change k < n; omega)
        have h2lt : base (p ⟨k + 1, by omega⟩).1 < (p ⟨k + 1, by omega⟩).2 :=
          hbase_lt_vert ⟨k + 1, by omega⟩ (by change 0 < k + 1; omega)
            (by change k + 1 < n; omega)
        have h1' : base (p ⟨k, by omega⟩).1 - (p ⟨k, by omega⟩).2 < 0 := sub_neg.mpr h1lt
        have h2' :
            base (p ⟨k + 1, by omega⟩).1 - (p ⟨k + 1, by omega⟩).2 < 0 := sub_neg.mpr h2lt
        linarith [convex_combo_lt (by linarith : 0 ≤ 1 - t) ht0 (by ring) h1' h2']
  have hfront : frontier P = M \ Mo := by
    rw [hP.2.2.2]
    ext q
    simp only [mem_iUnion, mem_sdiff, M, Mo, mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi⟩
      rw [edge] at hi
      by_cases hlast : i.1 < n
      · have hrot : finRotate (n + 1) i = ⟨i.1 + 1, by omega⟩ :=
          Fin.ext (finRotate_val_lt hlast)
        rw [hrot] at hi
        have hlt : (p i).1 < (p ⟨i.1 + 1, by omega⟩).1 :=
          hx (Fin.mk_lt_mk.mpr (by omega))
        rw [mem_segment_iff_segY hlt] at hi
        rcases hi with ⟨hq1, hq2, hqy⟩
        have hx0q : x0 ≤ q.1 := le_trans (hx.monotone (Fin.zero_le i)) hq1
        have hqxn : q.1 ≤ xn := le_trans hq2 (hx.monotone (Fin.le_last _))
        have hupq : upper q.1 = segY (p i) (p ⟨i.1 + 1, by omega⟩) q.1 :=
          upperPiece_eq_segY hx (n - 1) (by omega) i.1 (by omega) hq1 hq2
        refine ⟨⟨hx0q, hqxn, ?_, by rw [hqy, hupq]⟩, fun h => ?_⟩
        · rw [hqy, ← hupq]; exact hbase_le_upper q.1 ⟨hx0q, hqxn⟩
        · linarith [h.2.2.2, hqy, hupq]
      · have hieq : i = Fin.last n := Fin.ext (by simp; omega)
        subst hieq
        rw [finRotate_last_eq_zero, segment_symm] at hi
        rw [mem_segment_iff_segY hx0n] at hi
        rcases hi with ⟨hq1, hq2, hqy⟩
        refine ⟨⟨hq1, hq2, by rw [hqy], ?_⟩, fun h => ?_⟩
        · rw [hqy]; exact hbase_le_upper q.1 ⟨hq1, hq2⟩
        · linarith [h.2.2.1, hqy]
    · rintro ⟨⟨hq1, hq2, hbq, hqu⟩, hnot⟩
      by_cases hx0eq : q.1 = x0
      · refine ⟨Fin.last n, ?_⟩
        rw [edge, finRotate_last_eq_zero, segment_symm, mem_segment_iff_segY hx0n]
        have hbe : base q.1 = (p 0).2 := by rw [hx0eq]; exact segY_left _ _
        have hue : upper q.1 = (p 0).2 := by rw [hx0eq]; exact hupper_at 0
        exact ⟨hq1, hq2, by linarith⟩
      · by_cases hxneq : q.1 = xn
        · refine ⟨Fin.last n, ?_⟩
          rw [edge, finRotate_last_eq_zero, segment_symm, mem_segment_iff_segY hx0n]
          have hbe : base q.1 = (p (Fin.last n)).2 := by rw [hxneq]; exact segY_right hx0n.ne
          have hue : upper q.1 = (p (Fin.last n)).2 := by rw [hxneq]; exact hupper_at (Fin.last n)
          exact ⟨hq1, hq2, by linarith⟩
        · by_cases hbeq : q.2 = base q.1
          · refine ⟨Fin.last n, ?_⟩
            rw [edge, finRotate_last_eq_zero, segment_symm, mem_segment_iff_segY hx0n]
            exact ⟨hq1, hq2, hbeq⟩
          · have hueq : q.2 = upper q.1 := by
              by_contra hne
              exact hnot ⟨lt_of_le_of_ne hq1 (Ne.symm hx0eq), lt_of_le_of_ne hq2 hxneq,
                lt_of_le_of_ne hbq (Ne.symm hbeq), lt_of_le_of_ne hqu hne⟩
            obtain ⟨k, hk, hk1, hk2⟩ := exists_interval_index (by omega) hq1 hq2
            refine ⟨⟨k, by omega⟩, ?_⟩
            have hrot : finRotate (n + 1) ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ :=
              Fin.ext (finRotate_val_lt hk)
            rw [edge, hrot]
            have hlt : (p ⟨k, by omega⟩).1 < (p ⟨k + 1, by omega⟩).1 :=
              hx (Fin.mk_lt_mk.mpr (by omega))
            rw [mem_segment_iff_segY hlt]
            have hupq : upper q.1 = segY (p ⟨k, by omega⟩) (p ⟨k + 1, by omega⟩) q.1 :=
              upperPiece_eq_segY hx (n - 1) (by omega) k (by omega) hk1 hk2
            exact ⟨hk1, hk2, by rw [hueq, hupq]⟩
  have hMo_open : IsOpen Mo := by
    have h1 : IsOpen {q : ℝ × ℝ | x0 < q.1} := isOpen_lt continuous_const continuous_fst
    have h2 : IsOpen {q : ℝ × ℝ | q.1 < xn} := isOpen_lt continuous_fst continuous_const
    have h3 : IsOpen {q : ℝ × ℝ | base q.1 < q.2} :=
      isOpen_lt (hbase_cont.comp continuous_fst) continuous_snd
    have h4 : IsOpen {q : ℝ × ℝ | q.2 < upper q.1} :=
      isOpen_lt continuous_snd (hupper_cont.comp continuous_fst)
    have hMo_inter : Mo =
        ({q : ℝ × ℝ | x0 < q.1} ∩ {q : ℝ × ℝ | q.1 < xn}) ∩
        ({q : ℝ × ℝ | base q.1 < q.2} ∩ {q : ℝ × ℝ | q.2 < upper q.1}) := by
      ext q; simp [Mo, and_assoc]
    rw [hMo_inter]
    exact (h1.inter h2).inter (h3.inter h4)
  have hMo_prec : IsPreconnected Mo := by
    let mid : ℝ → ℝ × ℝ := fun x => (x, (base x + upper x) / 2)
    have hmid_cont : Continuous mid :=
      continuous_id.prodMk ((hbase_cont.add hupper_cont).div_const 2)
    let C : Set (ℝ × ℝ) := mid '' Set.Ioo x0 xn
    have hC_prec : IsPreconnected C := isPreconnected_Ioo.image mid hmid_cont.continuousOn
    have hC_ne : C.Nonempty :=
      ⟨mid ((x0 + xn) / 2), ⟨(x0 + xn) / 2, by constructor <;> linarith, rfl⟩⟩
    have hmid_mem : ∀ x ∈ Set.Ioo x0 xn, mid x ∈ Mo := by
      intro x hx'
      have hlt := hbase_lt_upper x hx'
      exact ⟨hx'.1, hx'.2, by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    have hMo_eq : Mo = C ∪ ⋃ q : ↥Mo, segment ℝ q.1 (mid q.1.1) := by
      ext q
      constructor
      · intro hq
        exact Or.inr (mem_iUnion.mpr ⟨⟨q, hq⟩, left_mem_segment ℝ q (mid q.1)⟩)
      · rintro (⟨x, hx', rfl⟩ | hq)
        · exact hmid_mem x hx'
        · obtain ⟨⟨r, hr⟩, hrseg⟩ := mem_iUnion.mp hq
          rcases hrseg with ⟨u, v, hu, hv, huv, rfl⟩
          have h1 : (u • r + v • mid r.1).1 = r.1 := by
            simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mid]
            linarith [congrArg (· * r.1) huv]
          have h2 : (u • r + v • mid r.1).2 = u * r.2 + v * ((base r.1 + upper r.1) / 2) := by
            simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mid]
          have hlt := hbase_lt_upper r.1 ⟨hr.1, hr.2.1⟩
          refine ⟨by rw [h1]; exact hr.1, by rw [h1]; exact hr.2.1, ?_, ?_⟩
          · rw [h1, h2]
            exact lt_convex_combo hu hv huv hr.2.2.1 (by linarith)
          · rw [h1, h2]
            exact convex_combo_lt hu hv huv hr.2.2.2 (by linarith)
    rw [hMo_eq]
    refine isPreconnected_union_iUnion_meeting hC_prec hC_ne
      (fun q => (convex_segment q.1 (mid q.1.1)).isPreconnected) ?_
    intro q
    exact ⟨mid q.1.1, ⟨q.1.1, ⟨q.2.1, q.2.2.1⟩, rfl⟩,
      right_mem_segment ℝ q.1 (mid q.1.1)⟩
  have hMc_prec : IsPreconnected Mᶜ := by
    classical
    obtain ⟨B₁, hB₁⟩ := (isCompact_Icc.image hbase_cont).bddBelow
    obtain ⟨B₂, hB₂⟩ := (isCompact_Icc.image hupper_cont).bddAbove
    set B := max (max (-B₁) B₂) 0 + 1
    have hB_bot : ∀ x ∈ Set.Icc x0 xn, -B < base x := by
      intro x hx'
      have h1 : B₁ ≤ base x := hB₁ ⟨x, hx', rfl⟩
      have h2 : -B₁ ≤ max (max (-B₁) B₂) 0 := le_trans (le_max_left _ _) (le_max_left _ _)
      linarith
    have hB_top : ∀ x ∈ Set.Icc x0 xn, upper x < B := by
      intro x hx'
      have h1 : upper x ≤ B₂ := hB₂ ⟨x, hx', rfl⟩
      have h2 : B₂ ≤ max (max (-B₁) B₂) 0 := le_trans (le_max_right _ _) (le_max_left _ _)
      linarith
    let Bleft : Set (ℝ × ℝ) := {q | q.1 < x0}
    let Bright : Set (ℝ × ℝ) := {q | xn < q.1}
    let Btop : Set (ℝ × ℝ) := {q | B < q.2}
    let Bbot : Set (ℝ × ℝ) := {q | q.2 < -B}
    let Frame : Set (ℝ × ℝ) := ((Bleft ∪ Btop) ∪ Bbot) ∪ Bright
    have hBl_c : Convex ℝ Bleft := fun a ha b hb u v hu hv huv => by
      simp only [Bleft, mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at ha hb ⊢
      exact convex_combo_lt hu hv huv ha hb
    have hBr_c : Convex ℝ Bright := fun a ha b hb u v hu hv huv => by
      simp only [Bright, mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at ha hb ⊢
      exact lt_convex_combo hu hv huv ha hb
    have hBt_c : Convex ℝ Btop := fun a ha b hb u v hu hv huv => by
      simp only [Btop, mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at ha hb ⊢
      exact lt_convex_combo hu hv huv ha hb
    have hBb_c : Convex ℝ Bbot := fun a ha b hb u v hu hv huv => by
      simp only [Bbot, mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at ha hb ⊢
      exact convex_combo_lt hu hv huv ha hb
    have hF1 : IsPreconnected (Bleft ∪ Btop) :=
      hBl_c.isPreconnected.union'
        ⟨(x0 - 1, B + 1), by dsimp [Bleft]; linarith, by dsimp [Btop]; linarith⟩
        hBt_c.isPreconnected
    have hF2 : IsPreconnected ((Bleft ∪ Btop) ∪ Bbot) :=
      hF1.union'
        ⟨(x0 - 1, -B - 1), Or.inl (by dsimp [Bleft]; linarith), by dsimp [Bbot]; linarith⟩
        hBb_c.isPreconnected
    have hFrame_prec : IsPreconnected Frame :=
      hF2.union'
        ⟨(xn + 1, B + 1), Or.inl (Or.inr (by dsimp [Btop]; linarith)),
          by dsimp [Bright]; linarith⟩
        hBr_c.isPreconnected
    have hFrame_ne : Frame.Nonempty :=
      ⟨(x0 - 1, 0), Or.inl (Or.inl (Or.inl (by dsimp [Bleft]; linarith)))⟩
    have hFrame_sub : Frame ⊆ Mᶜ := by
      intro q hq hM
      rcases hq with ((hl | ht) | hb) | hr
      · linarith [hM.1, show q.1 < x0 from hl]
      · linarith [hM.2.2.2, hB_top q.1 ⟨hM.1, hM.2.1⟩, show B < q.2 from ht]
      · linarith [hM.2.2.1, hB_bot q.1 ⟨hM.1, hM.2.1⟩, show q.2 < -B from hb]
      · linarith [hM.2.1, show xn < q.1 from hr]
    let target : ℝ × ℝ → ℝ × ℝ := fun q =>
      if q.1 < x0 then (x0 - 1, 0)
      else if xn < q.1 then (xn + 1, 0)
      else if upper q.1 < q.2 then (q.1, max q.2 (B + 1))
      else (q.1, min q.2 (-B - 1))
    have hseg_sub : ∀ q : ↥(Mᶜ), segment ℝ q.1 (target q.1) ⊆ Mᶜ := by
      rintro ⟨q, hqM⟩ r ⟨u, v, hu, hv, huv, rfl⟩ hrM
      dsimp only [target] at hrM ⊢
      by_cases h1 : q.1 < x0
      · simp only [ite_eq_left h1] at hrM
        have hr1 : (u • q + v • (x0 - 1, (0 : ℝ))).1 < x0 := by
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          exact convex_combo_lt hu hv huv h1 (by linarith)
        linarith [hrM.1]
      · by_cases h2 : xn < q.1
        · simp only [ite_eq_right h1, ite_eq_left h2] at hrM
          have hr1 : xn < (u • q + v • (xn + 1, (0 : ℝ))).1 := by
            simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            exact lt_convex_combo hu hv huv h2 (by linarith)
          linarith [hrM.2.1]
        · have hxI : q.1 ∈ Set.Icc x0 xn := ⟨le_of_not_gt h1, le_of_not_gt h2⟩
          by_cases h3 : upper q.1 < q.2
          · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at hrM
            have hr1 : (u • q + v • (q.1, max q.2 (B + 1))).1 = q.1 := by
              simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
              linarith [congrArg (· * q.1) huv]
            have hr2 : upper q.1 < (u • q + v • (q.1, max q.2 (B + 1))).2 := by
              simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
              exact lt_convex_combo hu hv huv h3 (lt_of_lt_of_le h3 (le_max_left _ _))
            dsimp only [M, mem_ofPred_eq] at hrM
            rw [hr1] at hrM
            linarith [hrM.2.2.2]
          · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at hrM
            have h4 : q.2 < base q.1 := by
              by_contra hnb
              exact hqM ⟨hxI.1, hxI.2, le_of_not_gt hnb, le_of_not_gt h3⟩
            have hr1 : (u • q + v • (q.1, min q.2 (-B - 1))).1 = q.1 := by
              simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
              linarith [congrArg (· * q.1) huv]
            have hr2 : (u • q + v • (q.1, min q.2 (-B - 1))).2 < base q.1 := by
              simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
              exact convex_combo_lt hu hv huv h4 (lt_of_le_of_lt (min_le_left _ _) h4)
            dsimp only [M, mem_ofPred_eq] at hrM
            rw [hr1] at hrM
            linarith [hrM.2.2.1]
    have htarget_mem : ∀ q : ↥(Mᶜ), target q.1 ∈ Frame := by
      rintro ⟨q, _⟩
      dsimp only [target]
      by_cases h1 : q.1 < x0
      · simp only [ite_eq_left h1]
        exact Or.inl (Or.inl (Or.inl (by dsimp [Bleft]; linarith)))
      · by_cases h2 : xn < q.1
        · simp only [ite_eq_right h1, ite_eq_left h2]
          exact Or.inr (by dsimp [Bright]; linarith)
        · by_cases h3 : upper q.1 < q.2
          · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
            exact Or.inl (Or.inl (Or.inr (by
              dsimp [Btop]; linarith [le_max_right q.2 (B + 1)])))
          · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
            exact Or.inl (Or.inr (by
              dsimp [Bbot]; linarith [min_le_right q.2 (-B - 1)]))
    have hMc_eq : Mᶜ = Frame ∪ ⋃ q : ↥(Mᶜ), segment ℝ q.1 (target q.1) := by
      ext q
      constructor
      · intro hq
        exact Or.inr (mem_iUnion.mpr ⟨⟨q, hq⟩, left_mem_segment ℝ q (target q)⟩)
      · rintro (hq | hq)
        · exact hFrame_sub hq
        · obtain ⟨r, hr⟩ := mem_iUnion.mp hq
          exact hseg_sub r hr
    rw [hMc_eq]
    refine isPreconnected_union_iUnion_meeting hFrame_prec hFrame_ne
      (fun q => (convex_segment q.1 (target q.1)).isPreconnected) ?_
    intro q
    exact ⟨target q.1, htarget_mem q, right_mem_segment ℝ q.1 (target q.1)⟩
  have hMo_disj_front : Mo ⊆ (frontier P)ᶜ := by
    rw [hfront]
    intro q hq h
    exact h.2 hq
  have hMc_disj_front : Mᶜ ⊆ (frontier P)ᶜ := by
    rw [hfront]
    intro q hq h
    exact hq h.1
  have hP_sub_M : P ⊆ M := by
    rcases subset_or_disjoint_of_isPreconnected_compl_frontier
        hMc_prec hMc_disj_front with hsub | hdisj
    · exfalso
      obtain ⟨r, hr⟩ := hP.2.1.isBounded.subset_ball (0, 0)
      let far : ℝ × ℝ := (min (x0 - 1) (-|r| - 1), 0)
      have hfar_Mc : far ∈ Mᶜ := fun hM => by
        have : far.1 ≤ x0 - 1 := min_le_left _ _
        linarith [hM.1]
      have hfar_ball : dist far (0, 0) < r := hr (hsub hfar_Mc)
      have hfst : |far.1| ≤ dist far (0, 0) := by
        simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
        exact le_max_left _ _
      have hle : far.1 ≤ -|r| - 1 := min_le_right _ _
      have hneg : far.1 < 0 := by linarith [abs_nonneg r]
      have habs : |r| + 1 ≤ |far.1| := by
        rw [abs_of_neg hneg]; linarith
      linarith [le_abs_self r]
    · intro q hq
      by_contra hqM
      exact Set.disjoint_left.mp hdisj hqM hq
  have hint_sub_Mo : interior P ⊆ Mo := by
    intro q hq
    have hqM : q ∈ M := hP_sub_M (interior_subset hq)
    have hqf : q ∉ M \ Mo := by
      rw [← hfront]
      exact fun hf => hf.2 hq
    by_contra hqMo
    exact hqf ⟨hqM, hqMo⟩
  have hMo_sub_P : Mo ⊆ P := by
    rcases subset_or_disjoint_of_isPreconnected_compl_frontier
        hMo_prec hMo_disj_front with hsub | hdisj
    · exact hsub
    · exfalso
      obtain ⟨q, hq⟩ := hP.2.2.1
      exact Set.disjoint_left.mp hdisj (hint_sub_Mo hq) (interior_subset hq)
  exact Set.Subset.antisymm hint_sub_Mo (interior_maximal hMo_sub_P hMo_open)

/-! ## D. Main theorem -/

/-- **A convex vertex of a monotone mountain cuts off an ear.** Let $P$ be the closed region
of a simple polygon with $n + 1 \ge 4$ vertices $p_0, \ldots, p_n$ in boundary order.
Suppose their $x$-coordinates strictly increase and every intermediate vertex lies strictly
above the line through the base $p_0 p_n$. The leftmost vertex farthest from this line is
an intermediate convex vertex. Here height is measured by twice the signed area of
$p_0 p_n p_i$, proportional to the distance from the line. At an intermediate vertex $p_i$,
convexity means an interior angle less than $\pi$, or equivalently a clockwise turn.
For every such convex vertex, the segment joining $p_{i-1}$ to $p_{i+1}$ is an internal
diagonal: its open segment lies in the interior of $P$.

Source: [J. Erickson, *Computational Topology: Simple Polygons* (§1.4, proof of the Diagonal
Lemma, pp. 7–8)][erickson2023simplepolygons] for the mountain, clockwise test, farthest vertex
and diagonal; [J. O'Rourke, *Art Gallery Theorems and Algorithms* (§1.3.1, proof of Theorem 1.2,
p. 12, and §1.3.2, Fig. 1.21b case, p. 22)][orourke1987artgallery] for the diagonal at a convex
corner whose triangle contains no other vertex. Leftmost tie-breaking among farthest vertices,
as well as the proofs of convexity of that vertex and the internal diagonal property (which
Erickson states without proof), are **derived here**. -/
theorem monotoneMountain_exists_convex_and_isDiagonal {n : ℕ} (hn : 3 ≤ n)
    (p : Fin (n + 1) → ℝ × ℝ) (P : Set (ℝ × ℝ)) (hP : IsPolygonRegion p P)
    (hx : StrictMono fun i => (p i).1)
    (habove : ∀ i, 0 < i → i < Fin.last n → 0 < planarTurn (p 0) (p (Fin.last n)) (p i)) :
    let height := fun i => planarTurn (p 0) (p (Fin.last n)) (p i)
    let next := finRotate (n + 1)
    let convexAt := fun i => planarTurn (p (next.symm i)) (p i) (p (next i)) < 0
    (∃ i, 0 < i ∧ i < Fin.last n ∧ (∀ j, height j ≤ height i) ∧
      (∀ j, height j = height i → i ≤ j) ∧ convexAt i) ∧
    ∀ i, 0 < i → i < Fin.last n → convexAt i →
      (diagonalAndTriangulationDefinitions p P hP).IsDiagonal (next.symm i, next i) := by
  intro height next convexAt
  have hx0n : (p 0).1 < (p (Fin.last n)).1 := hx (show (0 : Fin (n + 1)) < Fin.last n from by
    change (0 : ℕ) < n; omega)
  have hdx0n : 0 < (p (Fin.last n)).1 - (p 0).1 := sub_pos.mpr hx0n
  have hheight_eq : ∀ j : Fin (n + 1),
      height j = ((p (Fin.last n)).1 - (p 0).1) *
        ((p j).2 - segY (p 0) (p (Fin.last n)) (p j).1) :=
    fun j => planarTurn_eq_mul_sub_segY hx0n.ne (p j)
  have hheight_zero : height 0 = 0 := planarTurn_self_right _ _
  have hheight_last : height (Fin.last n) = 0 := planarTurn_self_mid _ _
  have hheight_nonneg : ∀ j : Fin (n + 1), 0 ≤ height j := by
    intro j
    by_cases h0 : j = 0
    · rw [h0, hheight_zero]
    · by_cases hl : j = Fin.last n
      · rw [hl, hheight_last]
      · exact (habove j (Fin.pos_of_ne_zero h0) (Fin.lt_last_iff_ne_last.mpr hl)).le
  constructor
  · let M := Finset.univ.image height
    have hM_ne : M.Nonempty := ⟨height 0, Finset.mem_image_of_mem height (Finset.mem_univ 0)⟩
    let H := M.max' hM_ne
    have hH_pos : 0 < H :=
      lt_of_lt_of_le
        (habove ⟨1, by omega⟩ (by change (0 : ℕ) < 1; omega) (by change 1 < n; omega))
        (Finset.le_max' M (height ⟨1, by omega⟩)
          (Finset.mem_image_of_mem height (Finset.mem_univ _)))
    let S := Finset.univ.filter fun j => height j = H
    have hS_ne : S.Nonempty := by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.max'_mem M hM_ne)
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let i := S.min' hS_ne
    have hi_eq : height i = H := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
    have hi_max : ∀ j, height j ≤ height i := fun j => by
      rw [hi_eq]
      exact Finset.le_max' M (height j) (Finset.mem_image_of_mem height (Finset.mem_univ j))
    have hi_left : ∀ j, height j = height i → i ≤ j := fun j hj =>
      Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.trans hi_eq⟩)
    have h0i : 0 < i := Fin.pos_of_ne_zero fun h0 => by
      rw [h0, hheight_zero] at hi_eq; linarith
    have hil : i < Fin.last n := Fin.lt_last_iff_ne_last.mpr fun hl => by
      rw [hl, hheight_last] at hi_eq; linarith
    have hprev_val : (next.symm i).1 = i.1 - 1 := finRotate_symm_val_of_pos h0i
    have hnext_val : (next i).1 = i.1 + 1 := finRotate_val_lt (by
      exact show i.1 < n from hil)
    have hprev_lt_i : next.symm i < i := by
      change (next.symm i).1 < i.1; omega
    have hi_lt_next : i < next i := by
      change i.1 < (next i).1; omega
    have hh_prev_lt : height (next.symm i) < height i := by
      refine lt_of_le_of_ne (hi_max _) fun heq => ?_
      exact not_le_of_gt hprev_lt_i (hi_left _ heq)
    have hh_next_le : height (next i) ≤ height i := hi_max _
    have hshear : ∀ a b c : ℝ × ℝ,
        planarTurn a b c =
          (b.1 - a.1) * ((c.2 - segY (p 0) (p (Fin.last n)) c.1) -
            (b.2 - segY (p 0) (p (Fin.last n)) b.1)) -
          (b.2 - segY (p 0) (p (Fin.last n)) b.1 -
            (a.2 - segY (p 0) (p (Fin.last n)) a.1)) * (c.1 - b.1) := by
      intro a b c
      rw [planarTurn_eq, segY, segY, segY]
      ring
    have hconv : convexAt i := by
      dsimp only [convexAt]
      rw [hshear]
      have hx1 : 0 < (p i).1 - (p (next.symm i)).1 := sub_pos.mpr (hx hprev_lt_i)
      have hx2 : 0 < (p (next i)).1 - (p i).1 := sub_pos.mpr (hx hi_lt_next)
      have hh1 : 0 < ((p i).2 - segY (p 0) (p (Fin.last n)) (p i).1) -
          ((p (next.symm i)).2 - segY (p 0) (p (Fin.last n)) (p (next.symm i)).1) := by
        rw [hheight_eq (next.symm i), hheight_eq i] at hh_prev_lt
        have := (mul_lt_mul_iff_right₀ hdx0n).mp hh_prev_lt
        linarith
      have hh2 : ((p (next i)).2 - segY (p 0) (p (Fin.last n)) (p (next i)).1) -
          ((p i).2 - segY (p 0) (p (Fin.last n)) (p i).1) ≤ 0 := by
        rw [hheight_eq (next i), hheight_eq i] at hh_next_le
        have := (mul_le_mul_iff_right₀ hdx0n).mp hh_next_le
        linarith
      have ht1 : ((p i).1 - (p (next.symm i)).1) *
          (((p (next i)).2 - segY (p 0) (p (Fin.last n)) (p (next i)).1) -
            ((p i).2 - segY (p 0) (p (Fin.last n)) (p i).1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hx1.le hh2
      have ht2 : 0 < (((p i).2 - segY (p 0) (p (Fin.last n)) (p i).1) -
          ((p (next.symm i)).2 - segY (p 0) (p (Fin.last n)) (p (next.symm i)).1)) *
          ((p (next i)).1 - (p i).1) :=
        mul_pos hh1 hx2
      linarith
    exact ⟨i, h0i, hil, hi_max, hi_left, hconv⟩
  · intro i h0i hil hconv
    have hint := monotoneMountain_interior_eq hn p P hP hx habove
    rw [(diagonalAndTriangulationDefinitions p P hP).diagonal_iff]
    have hprev_val : (next.symm i).1 = i.1 - 1 := finRotate_symm_val_of_pos h0i
    have hnext_val : (next i).1 = i.1 + 1 := finRotate_val_lt (show i.1 < n from hil)
    have hprev_lt_i : next.symm i < i := by change (next.symm i).1 < i.1; omega
    have hi_lt_next : i < next i := by change i.1 < (next i).1; omega
    refine ⟨lt_trans hprev_lt_i hi_lt_next, ?_, ?_⟩
    · intro heq
      exact (hx (lt_trans hprev_lt_i hi_lt_next)).ne (congrArg Prod.fst heq)
    · intro q hq
      rw [hint]
      rcases hq with ⟨u, v, hu, hv, huv, rfl⟩
      have hu_eq : u = 1 - v := by linarith
      set r : ℝ × ℝ := u • p (next.symm i) + v • p (next i)
      have hr_eq : r = (1 - v) • p (next.symm i) + v • p (next i) := by
        simp [r, hu_eq]
      have hx1 : (p (next.symm i)).1 < (p i).1 := hx hprev_lt_i
      have hx2 : (p i).1 < (p (next i)).1 := hx hi_lt_next
      have hr1 : r.1 = (1 - v) * (p (next.symm i)).1 + v * (p (next i)).1 := by
        rw [hr_eq]; simp
      have hrl : (p (next.symm i)).1 < r.1 := by
        rw [hr1]
        have : (p (next.symm i)).1 < (p (next i)).1 := lt_trans hx1 hx2
        have hv1 : 0 < v * ((p (next i)).1 - (p (next.symm i)).1) := mul_pos hv (sub_pos.mpr this)
        linarith
      have hrr : r.1 < (p (next i)).1 := by
        rw [hr1]
        have : (p (next.symm i)).1 < (p (next i)).1 := lt_trans hx1 hx2
        have hu1 : 0 < (1 - v) * ((p (next i)).1 - (p (next.symm i)).1) :=
          mul_pos (by linarith) (sub_pos.mpr this)
        linarith
      have hx0_lt : (p 0).1 < r.1 := lt_of_le_of_lt (hx.monotone (Fin.zero_le _)) hrl
      have hlt_xn : r.1 < (p (Fin.last n)).1 := lt_of_lt_of_le hrr (hx.monotone (Fin.le_last _))
      have hbase_lt : segY (p 0) (p (Fin.last n)) r.1 < r.2 := by
        have ht_eq : height (next.symm i) * (1 - v) + height (next i) * v =
            planarTurn (p 0) (p (Fin.last n)) r := by
          rw [hr_eq, planarTurn_lineMap_right]; ring
        have hpos : 0 < planarTurn (p 0) (p (Fin.last n)) r := by
          rw [← ht_eq]
          by_cases hp0 : next.symm i = 0
          · have hnl : next i < Fin.last n := by
              change (next i).1 < n
              have : (next.symm i).1 = 0 := by rw [hp0]; rfl
              omega
            have hnpos : 0 < height (next i) :=
              habove (next i) (by change 0 < (next i).1; omega) hnl
            have h1nn := hheight_nonneg (next.symm i)
            have ht1 : 0 ≤ height (next.symm i) * (1 - v) := mul_nonneg h1nn (by linarith)
            have ht2 : 0 < height (next i) * v := mul_pos hnpos hv
            linarith
          · have hpl : next.symm i < Fin.last n := lt_trans hprev_lt_i hil
            have hppos : 0 < height (next.symm i) :=
              habove (next.symm i) (Fin.pos_of_ne_zero hp0) hpl
            have h2nn := hheight_nonneg (next i)
            have ht1 : 0 < height (next.symm i) * (1 - v) := mul_pos hppos (by linarith)
            have ht2 : 0 ≤ height (next i) * v := mul_nonneg h2nn hv.le
            linarith
        rw [planarTurn_eq_mul_sub_segY hx0n.ne] at hpos
        have := (mul_pos_iff_of_pos_left hdx0n).mp hpos
        linarith
      have hupper_lt : r.2 < upperPiece p (n - 1) (by omega) r.1 := by
        by_cases hmid : r.1 ≤ (p i).1
        · have hup : upperPiece p (n - 1) (by omega) r.1 = segY (p (next.symm i)) (p i) r.1 := by
            have hk1 : (p ⟨(next.symm i).1, by omega⟩).1 ≤ r.1 := hrl.le
            have hprev_succ : (⟨(next.symm i).1 + 1, by omega⟩ : Fin (n + 1)) = i :=
              Fin.ext (by
                change (next.symm i).1 + 1 = i.1
                have hi1 : 1 ≤ i.1 := by change 0 < i.1 at h0i; omega
                omega)
            have hk2 : r.1 ≤ (p ⟨(next.symm i).1 + 1, by omega⟩).1 := by
              rw [hprev_succ]; exact hmid
            have h := upperPiece_eq_segY hx (n - 1) (by omega) (next.symm i).1 (by omega) hk1 hk2
            simpa [hprev_succ] using h
          rw [hup]
          have hturn : planarTurn (p (next.symm i)) (p i) r < 0 := by
            rw [hr_eq, planarTurn_lineMap_right, planarTurn_self_right]
            have hneg : planarTurn (p (next.symm i)) (p i) (p (next i)) < 0 := hconv
            have := mul_neg_of_pos_of_neg hv hneg
            linarith
          rw [planarTurn_eq_mul_sub_segY hx1.ne] at hturn
          have := neg_of_mul_neg_right hturn (sub_pos.mpr hx1).le
          linarith
        · have hmid' : (p i).1 ≤ r.1 := le_of_not_ge hmid
          have hup : upperPiece p (n - 1) (by omega) r.1 = segY (p i) (p (next i)) r.1 := by
            have hk2 : r.1 ≤ (p ⟨i.1 + 1, by omega⟩).1 := by
              have : (⟨i.1 + 1, by omega⟩ : Fin (n + 1)) = next i := Fin.ext hnext_val.symm
              rw [this]; exact hrr.le
            have h := upperPiece_eq_segY hx (n - 1) (by omega) i.1 (by omega) hmid' hk2
            have heq : (⟨i.1 + 1, by omega⟩ : Fin (n + 1)) = next i := Fin.ext hnext_val.symm
            simpa [heq] using h
          rw [hup]
          have hturn : planarTurn (p i) (p (next i)) r < 0 := by
            rw [hr_eq, planarTurn_lineMap_right, planarTurn_self_mid, planarTurn_cycle]
            have hneg : planarTurn (p (next.symm i)) (p i) (p (next i)) < 0 := hconv
            have := mul_neg_of_pos_of_neg (by linarith : 0 < 1 - v) hneg
            linarith
          rw [planarTurn_eq_mul_sub_segY hx2.ne] at hturn
          have := neg_of_mul_neg_right hturn (sub_pos.mpr hx2).le
          linarith
      exact ⟨hx0_lt, hlt_xn, hbase_lt, hupper_lt⟩

end Cslib.Algorithms.Lean.Geometry.PolygonTriangulation
