/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.BrouwerFixedPoint
import Mathlib.Topology.Order.DenselyOrdered

/-! The affine self-map `x ↦ (x + 1) / 3` of `[0, 1]` has a fixed point by Brouwer's theorem,
independently identified as `1/2`. Every continuous self-map of the two-vertex simplex has one.
The open interval and the unbounded ray illustrate two ways compactness can fail, the swap on
`{0, 1}` drops convexity, and a jump on `[0, 1]` drops continuity. -/

@[expose] public section

open MathlibExt.Analysis.Convex.BrouwerFixedPoint

namespace MathlibExtTest.Analysis.Convex.BrouwerFixedPoint

/-- Independent computation: on `[0, 1]`, the affine map `x ↦ (x + 1) / 3` fixes exactly
`1/2`. -/
theorem affine_interval_fixed_iff (x : ℝ) : (x + 1) / 3 = x ↔ x = 1 / 2 := by
  constructor
  · intro h
    linarith
  · rintro rfl
    norm_num

/-- Worked case: the general Brouwer theorem yields a fixed point of `x ↦ (x + 1) / 3` on
`[0, 1]`, and it is `1/2`. -/
theorem affine_interval_fixedPoint : ∃ x ∈ Set.Icc (0 : ℝ) 1, (x + 1) / 3 = x ∧ x = 1 / 2 := by
  obtain ⟨x, hx, hfix⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
    isCompact_Icc (convex_Icc 0 1) ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    (f := fun x : ℝ => (x + 1) / 3)
    ((continuous_id.add continuous_const).div_const 3).continuousOn
    (fun x hx => Set.mem_Icc.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  exact ⟨x, hx, hfix, (affine_interval_fixed_iff x).mp hfix⟩

/-- Every continuous self-map of the 2-vertex simplex has a fixed point. -/
example (f : Convexity.StdSimplex ℝ (Fin 2) → Convexity.StdSimplex ℝ (Fin 2))
    (hf : Continuous f) : ∃ x, f x = x :=
  exists_fixedPoint_stdSimplex (n := 1) f hf

example (hKKM : KKMProperty) : ∃ x ∈ Set.Icc (0 : ℝ) 1, 1 - x = x := by
  obtain ⟨x, hxK, hfx⟩ := exists_fixedPoint_of_kkm hKKM (K := Set.Icc (0 : ℝ) 1)
    (f := fun x => 1 - x) isCompact_Icc (convex_Icc 0 1)
    (Set.nonempty_Icc.mpr (by norm_num)) (continuous_const.sub continuous_id).continuousOn
    (fun x hx => by
      simp only [Set.mem_Icc] at hx ⊢
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  exact ⟨x, hxK, hfx⟩

/-- The halving map on the open interval `(0, 1)`. -/
noncomputable def halveIoo : Set.Ioo (0 : ℝ) 1 → Set.Ioo (0 : ℝ) 1 := fun x =>
  ⟨(x : ℝ) / 2, Set.mem_Ioo.mpr ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩

theorem continuous_halveIoo : Continuous halveIoo :=
  (continuous_subtype_val.div_const 2).subtype_mk _

theorem halveIoo_no_fixedPoint (x : Set.Ioo (0 : ℝ) 1) : halveIoo x ≠ x := by
  intro h
  have h' : (x : ℝ) / 2 = x := congrArg Subtype.val h
  linarith [x.2.1]

theorem not_isCompact_Ioo : ¬ IsCompact (Set.Ioo (0 : ℝ) 1) := by
  intro h
  have h0 : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact Set.left_mem_Icc.mpr zero_le_one
  rw [h.isClosed.closure_eq] at h0
  exact lt_irrefl 0 h0.1

/-- Boundary witness for compactness: on the convex nonempty noncompact interval `(0, 1)`, the
continuous halving map has no fixed point. -/
theorem halveIoo_boundary :
    Convex ℝ (Set.Ioo (0 : ℝ) 1) ∧ (Set.Ioo (0 : ℝ) 1).Nonempty ∧
      ¬ IsCompact (Set.Ioo (0 : ℝ) 1) ∧ Continuous halveIoo ∧ ∀ x, halveIoo x ≠ x :=
  ⟨convex_Ioo 0 1, ⟨1 / 2, by norm_num⟩, not_isCompact_Ioo, continuous_halveIoo,
    halveIoo_no_fixedPoint⟩

/-- The swap `x ↦ 1 - x` of the two-point set `{0, 1}`. -/
noncomputable def swapPair : ({0, 1} : Set ℝ) → ({0, 1} : Set ℝ) := fun x =>
  ⟨1 - (x : ℝ), by
    have hx := x.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with h | h <;> rw [h] <;> norm_num⟩

theorem continuous_swapPair : Continuous swapPair :=
  (continuous_const.sub continuous_subtype_val).subtype_mk _

theorem swapPair_no_fixedPoint (x : ({0, 1} : Set ℝ)) : swapPair x ≠ x := by
  intro h
  have h' : 1 - (x : ℝ) = x := congrArg Subtype.val h
  have hx := x.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with h0 | h1
  · rw [h0] at h'
    norm_num at h'
  · rw [h1] at h'
    norm_num at h'

theorem not_convex_pair : ¬ Convex ℝ ({0, 1} : Set ℝ) := by
  intro h
  have hmid := h (by simp : (0 : ℝ) ∈ ({0, 1} : Set ℝ)) (by simp : (1 : ℝ) ∈ ({0, 1} : Set ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, Set.mem_insert_iff, Set.mem_singleton_iff] at hmid
  norm_num at hmid

/-- Boundary witness for convexity: on the compact nonempty nonconvex pair `{0, 1}`, the
continuous swap has no fixed point. -/
theorem swapPair_boundary :
    IsCompact ({0, 1} : Set ℝ) ∧ ({0, 1} : Set ℝ).Nonempty ∧ ¬ Convex ℝ ({0, 1} : Set ℝ) ∧
      Continuous swapPair ∧ ∀ x, swapPair x ≠ x :=
  ⟨(Set.toFinite _).isCompact, ⟨0, by simp⟩, not_convex_pair, continuous_swapPair,
    swapPair_no_fixedPoint⟩

example : ¬ ∃ x ∈ Set.Ici (0 : ℝ), x + 1 = x := by
  rintro ⟨x, hx, hfx⟩
  have h10 : (1:ℝ) = 0 := by linarith [hfx]
  norm_num at h10

example : ¬ ∃ x ∈ Set.Icc (0 : ℝ) 1, (if x < 1 / 2 then (1 : ℝ) else 0) = x := by
  rintro ⟨x, hx, hfx⟩
  simp only [Set.mem_Icc] at hx
  split_ifs at hfx with h
  · linarith [hx.1, hx.2]
  · linarith [hx.1, hx.2]

end MathlibExtTest.Analysis.Convex.BrouwerFixedPoint
