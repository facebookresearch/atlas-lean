/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MotionIncidences.MotionLines
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Equal distances and affine intersections

Unless the two displacement vectors agree, equal distances give an
affine crossing of the associated lines. In the family on `n` planar
points, no projective point is on more than `n` lines.
-/

namespace MathlibExt.Geometry.MotionIncidences

local notation "P" => EuclideanSpace ℝ (Fin 2)
local notation "V" => (Fin 4 → ℝ)

private theorem parameter (a b c d : ℝ) (he : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2)
    (hn : a ≠ c ∨ b ≠ d) :
    ∃ t : ℝ, a + c - t * (b - d) = 0 ∧ b + d + t * (a - c) = 0 := by
  rcases hn with h | h
  · refine ⟨-(b + d) / (a - c), ?_, ?_⟩ <;> field_simp [sub_ne_zero.mpr h] <;> nlinarith
  · refine ⟨(a + c) / (b - d), ?_, ?_⟩ <;> field_simp [sub_ne_zero.mpr h] <;> nlinarith

/-- Equal planar distances with different displacement vectors give an
affine crossing of the two motion lines. -/
public theorem cross_of_dist {p p' q q' : P} (he : dist p p' = dist q q')
    (hn : p - p' ≠ q - q') : Cross (motion p q) (motion p' q') := by
  have hs := congrArg (· ^ 2) he
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs] at hs
  have hd : p 0 - p' 0 ≠ q 0 - q' 0 ∨ p 1 - p' 1 ≠ q 1 - q' 1 := by
    by_contra! h
    apply hn
    apply PiLp.ext
    intro i
    fin_cases i
    · exact h.1
    · exact h.2
  obtain ⟨t, h₁, h₂⟩ := parameter _ _ _ _ hs hd
  have hx : intercept p q + t • slope p q = intercept p' q' + t • slope p' q' := by
    funext i
    fin_cases i <;> simp [intercept, slope] <;> linarith
  have hm (u v : P) : intercept u v + t • slope u v ∈ (motion u v).val :=
    (motion u v).val.add_mem (generators u v).1
      ((motion u v).val.smul_mem t (generators u v).2)
  exact ⟨_, ⟨hm p q, hx.symm ▸ hm p' q'⟩, by simp [intercept, slope]⟩

/-- The family of motion lines for all ordered pairs, including equal points. -/
@[expose] public noncomputable def motions (A : Finset P) : Finset Line := by
  classical
  exact (A ×ˢ A).image (fun a => motion a.1 a.2)

/-- Membership in the family amounts to a representation by two points of `A`. -/
public theorem mem_motions {A : Finset P} {L : Line} :
    L ∈ motions A ↔ ∃ p ∈ A, ∃ q ∈ A, motion p q = L := by
  simp [motions]
  grind

/-- A family on `n` points has exactly `n²` motion lines. -/
public theorem card_motions (A : Finset P) : (motions A).card = A.card ^ 2 := by
  classical
  rw [motions, Finset.card_image_of_injective _ motion_injective, Finset.card_product, sq]

/-- The number of lines in `motions A` belonging to `U` is at most
the number of ordered pairs in `A × A` giving a line of `U`. -/
public theorem trace_motions (A : Finset P) (U : Set Line) :
    (traceOn (motions A) U).card ≤ (pairs A (fun p q => motion p q ∈ U)).card := by
  refine Finset.card_le_card_of_surjOn (fun a : P × P => motion a.1 a.2) ?_
  intro L hl
  obtain ⟨hm, hu⟩ := mem_traceOn.mp hl
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_motions.mp hm
  exact ⟨(p, q), mem_pairs.mpr ⟨hp, hq, hu⟩, rfl⟩

/-- Through each projective point there are at most `|A|` motion lines
from `A`, counting also the points at infinity. -/
public theorem point_bound (A : Finset P) {x : V} (hx : x ≠ 0) :
    (traceOn (motions A) {L | x ∈ L.val}).card ≤ A.card := by
  apply (trace_motions _ _).trans
  refine Finset.card_le_card_of_injOn Prod.fst (fun _ h => (mem_pairs.mp h).1) ?_
  rintro ⟨p, q⟩ h ⟨p', q'⟩ h' (rfl : p = p')
  exact Prod.ext rfl (unique_second hx (mem_pairs.mp h).2.2 (mem_pairs.mp h').2.2)

end MathlibExt.Geometry.MotionIncidences
