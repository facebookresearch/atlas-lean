/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalizationMemNP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# MAXIMUM AREA POLYGONALIZATION NP membership tests

Tests positive instances (a right triangle, a negative area bound, and a four-vertex triangle with
a collinear midpoint on an edge), negative instances (area bound too high, three collinear points,
fewer than three vertices, empty point set, duplicate points, zero denominator, and an undecodable
bit string), and exercises the NP verifier returned by `maximumAreaPolygonalization_mem_NP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaximumAreaPolygonalizationMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.QuadraticProgramming (RatCode ratVal)
open MetaMathlibExt.Complexity.NPComplete.MinimumAreaPolygonalization
  (MinimumAreaPolygonalizationInstance WellFormed coord point twiceSignedArea)
open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization
open MathlibExt.Geometry.SegmentVisibilityShared (IsSimplePolygon edge)

private abbrev triangle (A : RatCode) : MinimumAreaPolygonalizationInstance :=
  ([((0, 0), (0, 0)), ((1, 0), (0, 0)), ((0, 0), (1, 0))], A)

private theorem isSimplePolygon_rightTriangle (v : Fin 3 → ℝ × ℝ) (h0 : v 0 = (0, 0))
    (h1 : v 1 = (1, 0)) (h2 : v 2 = (0, 1)) : IsSimplePolygon v := by
  have r0 : finRotate 3 0 = 1 := by decide
  have r1 : finRotate 3 1 = 2 := by decide
  have r2 : finRotate 3 2 = 0 := by decide
  have hcons : ∀ i, edge v i ∩ edge v (finRotate 3 i) = {v (finRotate 3 i)} := by
    intro i
    rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl <;>
      simp only [edge, r0, r1, r2, h0, h1, h2] <;>
      ext p <;>
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff] <;>
      constructor <;>
      first
        | (rintro rfl; exact ⟨right_mem_segment _ _ _, left_mem_segment _ _ _⟩)
        | (rintro ⟨⟨a, b, -, -, hab, rfl⟩, ⟨c, d, -, -, hcd, h⟩⟩
           have hx := congrArg Prod.fst h
           have hy := congrArg Prod.snd h
           simp at hx hy
           ext <;> simp <;> linarith)
  refine ⟨le_rfl, fun i => ?_, fun i j hij => ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩⟩
  · rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl <;>
      simp [r0, r1, r2, h0, h1, h2]
  · subst h
    exact hcons i
  · subst h
    rw [Set.inter_comm]
    exact hcons j
  · exact absurd ((by decide : ∀ i j : Fin 3, i ≠ j → j ≠ finRotate 3 i → i = finRotate 3 j)
      i j hij h) h'

private theorem triangle_accepted :
    maximumAreaPolygonalizationDec (bitEncode (triangle ((1, 0), 2))) = true := by
  classical
  simp only [maximumAreaPolygonalizationDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by decide, by decide⟩, 1, ?_, ?_⟩
  · apply isSimplePolygon_rightTriangle
    · simp [point, coord, triangle]
    · simp [point, coord, triangle]
    · simp [point, coord, triangle]
  · have harea : twiceSignedArea (triangle ((1, 0), 2)) 1 = 1 := by decide
    rw [harea]
    norm_num [ratVal]

private theorem triangle_rejected :
    maximumAreaPolygonalizationDec (bitEncode (triangle ((1, 0), 1))) = false := by
  classical
  simp only [maximumAreaPolygonalizationDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, σ, -, harea⟩
  have h1 : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
      |((coord (triangle ((1, 0), 1)) a).1 * (coord (triangle ((1, 0), 1)) b).2 -
          (coord (triangle ((1, 0), 1)) b).1 * (coord (triangle ((1, 0), 1)) a).2) +
        ((coord (triangle ((1, 0), 1)) b).1 * (coord (triangle ((1, 0), 1)) c).2 -
          (coord (triangle ((1, 0), 1)) c).1 * (coord (triangle ((1, 0), 1)) b).2) +
        ((coord (triangle ((1, 0), 1)) c).1 * (coord (triangle ((1, 0), 1)) a).2 -
          (coord (triangle ((1, 0), 1)) a).1 * (coord (triangle ((1, 0), 1)) c).2)| = 1 := by
    decide
  have hval : |twiceSignedArea (triangle ((1, 0), 1)) σ| = 1 := by
    change |∑ j : Fin 3, ((coord (triangle ((1, 0), 1)) (σ j)).1 *
      (coord (triangle ((1, 0), 1)) (σ (finRotate 3 j))).2 -
      (coord (triangle ((1, 0), 1)) (σ (finRotate 3 j))).1 *
      (coord (triangle ((1, 0), 1)) (σ j)).2)| = 1
    rw [Fin.sum_univ_three, show finRotate 3 0 = 1 by decide, show finRotate 3 1 = 2 by decide,
      show finRotate 3 2 = 0 by decide]
    exact h1 _ _ _ (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide))
  rw [← Int.cast_abs, hval] at harea
  norm_num [ratVal] at harea

/-- A 4-vertex polygon `(0, 0), (1, 0), (2, 0), (0, 1)` with a collinear consecutive edge (straight
angle at `(1, 0)`) and area `1` is accepted at `A = 1`. -/
example : maximumAreaPolygonalizationDec
    (bitEncode (([((0, 0), (0, 0)), ((1, 0), (0, 0)), ((2, 0), (0, 0)), ((0, 0), (1, 0))],
      ((1, 0), 1)) : MinimumAreaPolygonalizationInstance)) = true := by
  classical
  set inst : MinimumAreaPolygonalizationInstance :=
    ([((0, 0), (0, 0)), ((1, 0), (0, 0)), ((2, 0), (0, 0)), ((0, 0), (1, 0))], ((1, 0), 1))
  simp only [maximumAreaPolygonalizationDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hwf : WellFormed inst := ⟨by decide, by decide⟩
  have h0 : (point inst ∘ (1 : Equiv.Perm (Fin 4))) 0 = (0, 0) := by simp [inst, point, coord]
  have h1 : (point inst ∘ (1 : Equiv.Perm (Fin 4))) 1 = (1, 0) := by simp [inst, point, coord]
  have h2 : (point inst ∘ (1 : Equiv.Perm (Fin 4))) 2 = (2, 0) := by simp [inst, point, coord]
  have h3 : (point inst ∘ (1 : Equiv.Perm (Fin 4))) 3 = (0, 1) := by simp [inst, point, coord]
  have r0 : finRotate 4 0 = 1 := by decide
  have r1 : finRotate 4 1 = 2 := by decide
  have r2 : finRotate 4 2 = 3 := by decide
  have r3 : finRotate 4 3 = 0 := by decide
  have hsimp : IsSimplePolygon (point inst ∘ (1 : Equiv.Perm (Fin 4))) := by
    set v := point inst ∘ (1 : Equiv.Perm (Fin 4))
    have hcons : ∀ i, edge v i ∩ edge v (finRotate 4 i) = {v (finRotate 4 i)} := by
      intro i
      rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) i with
          rfl | rfl | rfl | rfl <;>
        simp only [edge, r0, r1, r2, r3, h0, h1, h2, h3] <;>
        ext p <;>
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff] <;>
        constructor <;>
        first
          | (rintro rfl; exact ⟨right_mem_segment _ _ _, left_mem_segment _ _ _⟩)
          | (rintro ⟨⟨a, b, ha, hb, hab, rfl⟩, ⟨c, d, hc, hd, hcd, h⟩⟩
             have hx := congrArg Prod.fst h
             have hy := congrArg Prod.snd h
             simp at hx hy
             ext <;> simp <;> linarith)
    have hdisj02 : Disjoint (edge v 0) (edge v 2) := by
      rw [Set.disjoint_left]
      rintro p ⟨a, b, ha, hb, hab, rfl⟩ ⟨c, d, hc, hd, hcd, h⟩
      simp only [r0, r2, h0, h1, h2, h3] at h
      have hx := congrArg Prod.fst h
      have hy := congrArg Prod.snd h
      simp at hx hy
      linarith
    have hdisj13 : Disjoint (edge v 1) (edge v 3) := by
      rw [Set.disjoint_left]
      rintro p ⟨a, b, ha, hb, hab, rfl⟩ ⟨c, d, hc, hd, hcd, h⟩
      simp only [r1, r3, h0, h1, h2, h3] at h
      have hx := congrArg Prod.fst h
      have hy := congrArg Prod.snd h
      simp at hx hy
      linarith
    refine ⟨by decide, fun i => ?_, fun i j hij => ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩⟩
    · rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) i with
          rfl | rfl | rfl | rfl <;>
        simp [r0, r1, r2, r3, h0, h1, h2, h3]
    · subst h; exact hcons i
    · subst h; rw [Set.inter_comm]; exact hcons j
    · rcases (by decide : ∀ i j : Fin 4, i ≠ j → j ≠ finRotate 4 i → i ≠ finRotate 4 j →
          (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1))
          i j hij h h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdisj02
      · exact hdisj02.symm
      · exact hdisj13
      · exact hdisj13.symm
  refine ⟨hwf, 1, hsimp, ?_⟩
  have harea : twiceSignedArea inst 1 = 2 := by decide
  rw [harea]
  norm_num [inst, ratVal]

/-- Three collinear points `(0, 0), (1, 0), (2, 0)` admit no simple polygon even at `A = 0`. -/
example : maximumAreaPolygonalizationDec
    (bitEncode (([((0, 0), (0, 0)), ((1, 0), (0, 0)), ((2, 0), (0, 0))],
      ((0, 0), 1)) : MinimumAreaPolygonalizationInstance)) = false := by
  classical
  set inst : MinimumAreaPolygonalizationInstance :=
    ([((0, 0), (0, 0)), ((1, 0), (0, 0)), ((2, 0), (0, 0))], ((0, 0), 1))
  simp only [maximumAreaPolygonalizationDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, σ, ⟨-, -, hinter⟩, -⟩
  have hmid : ∃ k : Fin 3, σ k = (1 : Fin 3) := ⟨σ.symm 1, σ.apply_symm_apply 1⟩
  obtain ⟨k, hk⟩ := hmid
  let p := σ (finRotate 3 k)
  let q := σ (finRotate 3 (finRotate 3 k))
  have hkp : k ≠ finRotate 3 k := by
    rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) k with rfl | rfl | rfl <;> decide
  have h12 : (point inst ∘ σ) k = (1, 0) := by simp [inst, point, coord, hk]
  have hp_ne : p ≠ (1 : Fin 3) := fun h => hkp (σ.injective (hk.trans h.symm))
  have hq_ne : q ≠ (1 : Fin 3) := fun h =>
    (by rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) k with rfl | rfl | rfl <;>
      decide : k ≠ finRotate 3 (finRotate 3 k)) (σ.injective (hk.trans h.symm))
  have hpq : p ≠ q := fun h =>
    (by rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) k with rfl | rfl | rfl <;>
      decide : finRotate 3 k ≠ finRotate 3 (finRotate 3 k)) (σ.injective h)
  have hcases : (p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0) := by
    rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) p with h0 | h1 | h2 <;>
      rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) q with h0' | h1' | h2' <;>
      simp_all
  have hcons := (hinter (finRotate 3 k) (finRotate 3 (finRotate 3 k))
    (by rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) k with rfl | rfl | rfl <;>
      decide)).1 rfl
  have hwrap : finRotate inst.1.length (finRotate 3 (finRotate 3 k)) = k := by
    rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) k with rfl | rfl | rfl <;> decide
  have hmem : ((1 : ℝ), (0 : ℝ)) ∈
      edge (point inst ∘ σ) (finRotate 3 k) ∩
      edge (point inst ∘ σ) (finRotate 3 (finRotate 3 k)) := by
    change ((1 : ℝ), (0 : ℝ)) ∈
      segment ℝ ((point inst ∘ σ) (finRotate 3 k))
        ((point inst ∘ σ) (finRotate 3 (finRotate 3 k))) ∧
      ((1 : ℝ), (0 : ℝ)) ∈
      segment ℝ ((point inst ∘ σ) (finRotate 3 (finRotate 3 k)))
        ((point inst ∘ σ) (finRotate inst.1.length (finRotate 3 (finRotate 3 k))))
    rw [hwrap]
    rcases hcases with ⟨hp0, hq2⟩ | ⟨hp2, hq0⟩
    · have hp' : (point inst ∘ σ) (finRotate 3 k) = (0, 0) := by
        change point inst p = (0, 0); simp [inst, point, coord, hp0]
      have hq' : (point inst ∘ σ) (finRotate 3 (finRotate 3 k)) = (2, 0) := by
        change point inst q = (2, 0); simp [inst, point, coord, hq2]
      rw [hp', hq', h12]
      exact ⟨⟨(1 : ℝ) / 2, (1 : ℝ) / 2, by norm_num, by norm_num, by norm_num, by ext <;> norm_num⟩,
        right_mem_segment ℝ (2, 0) (1, 0)⟩
    · have hp' : (point inst ∘ σ) (finRotate 3 k) = (2, 0) := by
        change point inst p = (2, 0); simp [inst, point, coord, hp2]
      have hq' : (point inst ∘ σ) (finRotate 3 (finRotate 3 k)) = (0, 0) := by
        change point inst q = (0, 0); simp [inst, point, coord, hq0]
      rw [hp', hq', h12]
      exact ⟨⟨(1 : ℝ) / 2, (1 : ℝ) / 2, by norm_num, by norm_num, by norm_num, by ext <;> norm_num⟩,
        right_mem_segment ℝ (0, 0) (1, 0)⟩
  rw [hcons, Set.mem_singleton_iff] at hmem
  rcases hcases with ⟨-, hq2⟩ | ⟨-, hq0⟩
  · have hq' : (point inst ∘ σ) (finRotate 3 (finRotate 3 k)) = (2, 0) := by
      change point inst q = (2, 0); simp [inst, point, coord, hq2]
    rw [hq'] at hmem
    have := congrArg Prod.fst hmem
    norm_num at this
  · have hq' : (point inst ∘ σ) (finRotate 3 (finRotate 3 k)) = (0, 0) := by
      change point inst q = (0, 0); simp [inst, point, coord, hq0]
    rw [hq'] at hmem
    have := congrArg Prod.fst hmem
    norm_num at this

/-- A negative rational bound `A = -5/2` is accepted on the unit right triangle. -/
example : maximumAreaPolygonalizationDec (bitEncode (triangle ((0, 5), 2))) = true := by
  classical
  simp only [maximumAreaPolygonalizationDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by decide, by decide⟩, 1, ?_, ?_⟩
  · apply isSimplePolygon_rightTriangle
    · simp [point, coord, triangle]
    · simp [point, coord, triangle]
    · simp [point, coord, triangle]
  · have harea : twiceSignedArea (triangle ((0, 5), 2)) 1 = 1 := by decide
    rw [harea]
    norm_num [ratVal]

/-- Degenerate input: fewer than three points is rejected. -/
example : maximumAreaPolygonalizationDec
    (bitEncode (([((0, 0), (0, 0)), ((1, 0), (0, 0))], ((0, 0), 1)) :
      MinimumAreaPolygonalizationInstance)) = false := by
  classical
  simp only [maximumAreaPolygonalizationDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, -, ⟨h3, -⟩, -⟩
  simp at h3

/-- Degenerate input: empty point set is rejected. -/
example : maximumAreaPolygonalizationDec
    (bitEncode (([], ((0, 0), 1)) : MinimumAreaPolygonalizationInstance)) = false := by
  classical
  simp only [maximumAreaPolygonalizationDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, -, ⟨h3, -⟩, -⟩
  simp at h3

/-- Malformed input: duplicate points are rejected. -/
example : maximumAreaPolygonalizationDec
    (bitEncode (([((0, 0), (0, 0)), ((1, 1), (0, 0)), ((1, 0), (0, 0))], ((0, 0), 1)) :
      MinimumAreaPolygonalizationInstance)) = false := by
  classical
  simp only [maximumAreaPolygonalizationDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨hinj, -⟩, -⟩
  have h : coord ([((0, 0), (0, 0)), ((1, 1), (0, 0)), ((1, 0), (0, 0))], ((0, 0), 1))
      (0 : Fin 3) =
      coord ([((0, 0), (0, 0)), ((1, 1), (0, 0)), ((1, 0), (0, 0))], ((0, 0), 1))
        (1 : Fin 3) := by decide
  exact absurd (hinj h) (by decide)

/-- Malformed input: zero denominator is rejected. -/
example : maximumAreaPolygonalizationDec (bitEncode (triangle ((0, 0), 0))) = false := by
  classical
  simp only [maximumAreaPolygonalizationDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, hpos⟩, -⟩
  exact absurd hpos (by decide)

/-- Undecodable bit string is rejected. -/
example : maximumAreaPolygonalizationDec [true] = false := by
  have hd : bitDecode (α := MinimumAreaPolygonalizationInstance) [true] = none := rfl
  simp [maximumAreaPolygonalizationDec, hd]

/-- Extract the polynomial-time verifier from `maximumAreaPolygonalization_mem_NP` and check its
behavior on a yes-instance and a no-instance. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (triangle ((1, 0), 2))).length ∧
      R (bitEncode (triangle ((1, 0), 2)), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (triangle ((1, 0), 1))).length →
      R (bitEncode (triangle ((1, 0), 1)), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := maximumAreaPolygonalization_mem_NP
  refine ⟨p, R, hR, (h _).mp triangle_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode (triangle ((1, 0), 1)), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [triangle_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.MaximumAreaPolygonalizationMemNP
