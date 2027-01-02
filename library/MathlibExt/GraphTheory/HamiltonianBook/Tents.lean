/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Heights for two pages

Consider finitely many intervals of natural numbers, each marked at an interior point.
Identical intervals have the same page and intervals with alternating endpoints have different
pages. We choose heights on the natural numbers so that each chord passes strictly
above or below its mark according to the page. Repeating intervals allows many marks per chord.
-/

namespace MathlibExt.GraphTheory.HamiltonianBook

-- Choose the longest interval at the first start. Covering its first interior point forces
-- an opposite interval at the same start. The longest such interval ends at an uncovered point.
private theorem noCover {ι : Type*} (L R : ι → ℕ) (C : ι → Fin 2) (s : Finset ι)
    (hne : s.Nonempty) (wide : ∀ i ∈ s, L i + 1 < R i)
    (same : ∀ i ∈ s, ∀ j ∈ s, L i = L j → R i = R j → C i = C j)
    (cross : ∀ i ∈ s, ∀ j ∈ s, L i < L j → L j < R i → R i < R j → C i ≠ C j)
    (cover : ∀ i ∈ s, ∀ t : ℕ, L i < t → t < R i →
      ∃ j ∈ s, C j ≠ C i ∧ L j < t ∧ t < R j) : False := by
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image s L hne
  let starts := s.filter fun i => L i = L a
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image starts R
    ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  obtain ⟨his, hil⟩ := Finset.mem_filter.mp hi
  obtain ⟨j, hjs, hcj, hjl, _⟩ := cover i his (L i + 1) (by omega) (wide i his)
  have hl : L j = L a := by have := hmin j hjs; omega
  let opp := s.filter fun z => L z = L a ∧ C z ≠ C i
  obtain ⟨k, hk, hkm⟩ := Finset.exists_max_image opp R
    ⟨j, Finset.mem_filter.mpr ⟨hjs, hl, hcj⟩⟩
  obtain ⟨hks, hkl, hkc⟩ := Finset.mem_filter.mp hk
  have kr := hmax k (Finset.mem_filter.mpr ⟨hks, hkl⟩)
  have lt : R k < R i := lt_of_le_of_ne kr fun e => hkc (same k hks i his (by omega) e)
  obtain ⟨u, hu, huc, hul, hur⟩ := cover i his (R k) (by have := wide k hks; omega) lt
  have e : L u = L a := by
    have := hmin u hu
    by_contra h
    exact cross k hks u hu (by omega) hul hur (by omega)
  exact (not_lt_of_ge (hkm u (Finset.mem_filter.mpr ⟨hu, e, huc⟩))) hur

private noncomputable def hinge (x t : ℕ) : ℝ := max ((x : ℝ) - t) 0

private noncomputable def tent (a j b : ℕ) : ℕ → ℝ :=
  ((b : ℝ) - j) • hinge a + ((j : ℝ) - a) • hinge b - ((b : ℝ) - a) • hinge j

private theorem shape {a j b : ℕ} (ha : a < j) (hb : j < b) (t : ℕ) :
    (0 < tent a j b t ↔ a < t ∧ t < b) ∧ 0 ≤ tent a j b t := by
  have h₁ : (a : ℝ) < j := by exact_mod_cast ha
  have h₂ : (j : ℝ) < b := by exact_mod_cast hb
  simp only [tent, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hinge]
  rcases le_or_gt t a with h | h
  · have ht : (t : ℝ) ≤ a := by exact_mod_cast h
    rw [max_eq_left (by linarith : 0 ≤ (a : ℝ) - t), max_eq_left (by linarith : 0 ≤ (b : ℝ) - t),
      max_eq_left (by linarith : 0 ≤ (j : ℝ) - t)]
    simp only [not_lt.mpr h, false_and, iff_false, not_lt]
    constructor <;> exact le_of_eq (by ring)
  rcases le_or_gt b t with h' | h'
  · have ht : (b : ℝ) ≤ t := by exact_mod_cast h'
    rw [max_eq_right (by linarith : (a : ℝ) - t ≤ 0), max_eq_right (by linarith : (b : ℝ) - t ≤ 0),
      max_eq_right (by linarith : (j : ℝ) - t ≤ 0)]
    simp [not_lt.mpr h']
  have ht : (a : ℝ) < t := by exact_mod_cast h
  have hu : (t : ℝ) < b := by exact_mod_cast h'
  rw [max_eq_right (by linarith : (a : ℝ) - t ≤ 0), max_eq_left (by linarith : 0 ≤ (b : ℝ) - t)]
  suffices hp : 0 < ((b : ℝ) - j) * 0 + (j - (a : ℝ)) * (b - (t : ℝ)) -
      (b - (a : ℝ)) * max (j - (t : ℝ)) 0 from ⟨iff_of_true hp ⟨h, h'⟩, hp.le⟩
  rcases le_total (t : ℝ) j with le | le
  · rw [max_eq_left (sub_nonneg.mpr le)]
    nlinarith [mul_pos (sub_pos.mpr ht) (sub_pos.mpr h₂)]
  · rw [max_eq_right (sub_nonpos.mpr le)]
    nlinarith [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr hu)]

private noncomputable def side (c : Fin 2) : ℝ := if c = 0 then 1 else -1

variable {ι : Type*} (L J R : ι → ℕ) (C : ι → Fin 2)
  (inside : ∀ i, L i < J i ∧ J i < R i)
  (same : ∀ i j, L i = L j → R i = R j → C i = C j)
  (cross : ∀ i j, L i < L j → L j < R i → R i < R j → C i ≠ C j)

include inside same cross

private theorem zero_outside :
    (0 : ℕ → ℝ) ∉ convexHull ℝ (Set.range fun i => side (C i) • tent (L i) (J i) (R i)) := by
  intro h
  obtain ⟨α, _, w, z, hw, hsum, hz, hzero⟩ := mem_convexHull_iff_exists_fintype.mp h
  choose p hp using hz
  let s := Finset.univ.filter fun i => 0 < w i
  have ne : s.Nonempty := by
    by_contra hempty
    have h0 : ∀ i, w i = 0 := fun i => le_antisymm (le_of_not_gt fun hi =>
      hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩) (hw i)
    simp [h0] at hsum
  refine noCover (L ∘ p) (R ∘ p) (C ∘ p) s ne (fun i _ => ?_)
    (fun i _ j _ => same (p i) (p j)) (fun i _ j _ => cross (p i) (p j)) ?_
  · have := inside (p i)
    simp only [Function.comp_apply]
    omega
  intro i hi t hl hr
  simp only [Function.comp_apply] at *
  by_contra hmiss
  let T := fun j => tent (L (p j)) (J (p j)) (R (p j)) t
  have ht (j) := shape (inside (p j)).1 (inside (p j)).2 t
  have hpos : 0 < ∑ j, w j * T j := Finset.sum_pos'
    (fun j _ => mul_nonneg (hw j) (ht j).2)
    ⟨i, Finset.mem_univ i, mul_pos (Finset.mem_filter.mp hi).2 ((ht i).1.mpr ⟨hl, hr⟩)⟩
  -- At a missed point all nonzero contributions have the same sign.
  have heq : ∑ j, w j * T j = side (C (p i)) * (∑ j, w j • z j) t := by
    rw [Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hp j, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    change w j * T j = side (C (p i)) * (w j * (side (C (p j)) * T j))
    by_cases h : C (p j) = C (p i)
    · rw [h]
      unfold side
      split <;> ring
    by_cases hwj : 0 < w j
    · have hT : T j = 0 := le_antisymm (le_of_not_gt fun hj =>
        hmiss ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hwj⟩, h, (ht j).1.mp hj⟩) (ht j).2
      simp [hT]
    · simp [le_antisymm (le_of_not_gt hwj) (hw j)]
  rw [heq, hzero, Pi.zero_apply, mul_zero] at hpos
  exact lt_irrefl _ hpos

/-- Suppose a finite family of intervals of natural numbers has interior marks and two pages.
Equal endpoint pairs have equal pages, and alternating pairs have different pages.
Then one height function puts every mark strictly below its chord on page zero and
strictly above its chord on page one. The proof applies
`geometric_hahn_banach_point_closed` to the convex hull of the signed tents. -/
public theorem exists_heights [Finite ι] :
    ∃ y : ℕ → ℝ, ∀ i,
      let gap := ((R i : ℝ) - J i) * y (L i) + ((J i : ℝ) - L i) * y (R i) -
        ((R i : ℝ) - L i) * y (J i)
      if C i = 0 then 0 < gap else gap < 0 := by
  obtain ⟨f, t, ht, hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((Set.finite_range _).isCompact_convexHull ℝ).isClosed (zero_outside L J R C inside same cross)
  rw [map_zero] at ht
  refine ⟨fun x => f (hinge x), fun i => ?_⟩
  have h := ht.trans (hf _ (subset_convexHull ℝ _ (Set.mem_range_self i)))
  simp only [map_smul, tent, map_sub, map_add, smul_eq_mul, side] at h
  dsimp only
  split_ifs at * <;> simpa using h

end MathlibExt.GraphTheory.HamiltonianBook
