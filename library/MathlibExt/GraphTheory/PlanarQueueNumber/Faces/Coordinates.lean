/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions adapted from the following files in this repository:
`library/CSLibExt/Complexity/NPComplete/FlipDistancePointSetTriangulation/Internal/Geometry.lean`
Copyright (c) Meta Platforms, Inc. and affiliates. Licensed under the repository LICENSE.
-/

module

public import MathlibExt.GraphTheory.PlanarQueueNumber.EmptySide
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Oriented determinants and proper crossing parameters -/

@[expose] public section

namespace PlanarQueueNumber.Geometry.Faces

open Set

/-- **Planar determinant.** The determinant of two real plane vectors. -/
public noncomputable def cross (p q : ℝ × ℝ) : ℝ := p.1 * q.2 - q.1 * p.2

/-- **Orientation of labeled points.** Signed double area for three labeled points. -/
public noncomputable def Orient {V : Type*} (pts : V → ℝ × ℝ) (a b c : V) : ℝ :=
  cross (pts b - pts a) (pts c - pts a)

-- The indexed determinant agrees with the signed double area of the three placed vertices.
public theorem orient_eq {V : Type*} (pts : V → ℝ × ℝ) (a b c : V) :
    Orient pts a b c = orient (pts a) (pts b) (pts c) := by
  simp only [Orient, orient, cross, Prod.fst_sub, Prod.snd_sub]
  ring

/-- **General position.** The placement is injective, and every triple of distinct vertices has
nonzero signed area. -/
public def GeneralPosition {V : Type*} (pts : V → ℝ × ℝ) : Prop :=
  Function.Injective pts ∧ ∀ a b c, a ≠ b → a ≠ c → b ≠ c → orient (pts a) (pts b) (pts c) ≠ 0

-- Three distinct labels of a general-position placement determine a nondegenerate triangle.
public theorem orient_ne_zero {V : Type*} {pts : V → ℝ × ℝ} (hgp : GeneralPosition pts)
    {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : Orient pts a b c ≠ 0 := by
  rw [orient_eq]
  exact hgp.2 a b c hab hac hbc

/-- **Strict straddling.** Two real numbers have strictly opposite signs. -/
public def Straddles (x y : ℝ) : Prop := 0 < x ∧ y < 0 ∨ x < 0 ∧ 0 < y

-- Numbers of strictly opposite signs are distinct.
public theorem Straddles.sub_ne_zero {x y : ℝ} (h : Straddles x y) : x - y ≠ 0 := by
  rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

private theorem orient_self_right {V : Type*} (pts : V → ℝ × ℝ) (a b : V) :
    Orient pts a b a = 0 := by
  simp [Orient, cross]

private theorem orient_self_mid {V : Type*} (pts : V → ℝ × ℝ) (a b : V) :
    Orient pts a b b = 0 := by
  simp [Orient, cross]

-- Exchanging the last two labels negates their determinant.
public theorem orient_swap_bc {V : Type*} (pts : V → ℝ × ℝ) (a b c : V) :
    Orient pts a c b = -Orient pts a b c := by
  simp only [Orient, cross, Prod.fst_sub, Prod.snd_sub]; ring

private theorem orient_swap_ab {V : Type*} (pts : V → ℝ × ℝ) (a b c : V) :
    Orient pts b a c = -Orient pts a b c := by
  simp only [Orient, cross, Prod.fst_sub, Prod.snd_sub]; ring

-- A cyclic permutation of the three labels leaves their determinant invariant.
public theorem orient_cyclic {V : Type*} (pts : V → ℝ × ℝ) (a b c : V) :
    Orient pts b c a = Orient pts a b c := by
  simp only [Orient, cross, Prod.fst_sub, Prod.snd_sub]; ring


/-- **Plücker relation for the plane.** The planar determinant satisfies the four-vector Plücker
relation. -/
public theorem cross_plucker (u v w z : ℝ × ℝ) :
    cross u w * cross v z = cross u v * cross w z + cross u z * cross v w := by
  simp only [cross]; ring

-- Proper segment crossing predicate via opposing orientations.
/-- **Proper crossing.** Two oriented segments properly cross when each pair of endpoints
straddles the opposite line. -/
public def Crosses {V : Type*} (pts : V → ℝ × ℝ) (u v x y : V) : Prop :=
  Straddles (Orient pts x y u) (Orient pts x y v) ∧ Straddles (Orient pts u v x) (Orient pts u v y)

private theorem straddles_neg_iff {d e : ℝ} : Straddles (-d) (-e) ↔ Straddles d e := by
  simp only [Straddles, Left.neg_pos_iff, Left.neg_neg_iff]
  tauto

private theorem straddles_comm {d e : ℝ} : Straddles d e ↔ Straddles e d := by
  simp only [Straddles]; tauto

-- The proper crossing predicate is symmetric in the two segments.
public theorem Crosses.symm {V : Type*} {pts : V → ℝ × ℝ} {u v x y : V}
    (h : Crosses pts u v x y) : Crosses pts x y u v :=
  ⟨h.2, h.1⟩

-- Reversing the first of two properly crossing segments preserves the crossing.
public theorem Crosses.swap_left {V : Type*} {pts : V → ℝ × ℝ} {u v x y : V}
    (h : Crosses pts u v x y) : Crosses pts v u x y := by
  refine ⟨straddles_comm.mp h.1, ?_⟩
  rw [orient_swap_ab pts u v x, orient_swap_ab pts u v y, straddles_neg_iff]
  exact h.2

private theorem Crosses.swap_right {V : Type*} {pts : V → ℝ × ℝ} {u v x y : V}
    (h : Crosses pts u v x y) : Crosses pts u v y x :=
  (h.symm.swap_left).symm

-- Properly crossing segments have four distinct endpoints.
public theorem Crosses.distinct {V : Type*} {pts : V → ℝ × ℝ} {u v x y : V}
    (h : Crosses pts u v x y) :
    u ≠ v ∧ x ≠ y ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y := by
  have hne : ∀ {d e : ℝ}, Straddles d e → d ≠ 0 ∧ e ≠ 0 ∧ d ≠ e := by
    rintro d e (⟨hd, he⟩ | ⟨hd, he⟩) <;> refine ⟨by linarith, by linarith, by linarith⟩
  have ⟨h1, h2, h12⟩ := hne h.1
  have ⟨h3, h4, h34⟩ := hne h.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro he; subst he; exact h12 rfl
  · intro he; subst he; exact h34 rfl
  · intro he; subst he; exact h1 (orient_self_right pts u y)
  · intro he; subst he; exact h1 (orient_self_mid pts x u)
  · intro he; subst he; exact h2 (orient_self_right pts v y)
  · intro he; subst he; exact h2 (orient_self_mid pts x v)

/-- **Crossing parameter.** The parameter on the first segment at its intersection with the line
through the second. -/
public noncomputable def crossParam (a b c d : ℝ × ℝ) : ℝ :=
  cross (d - c) (a - c) / (cross (d - c) (a - c) - cross (d - c) (b - c))

/-- **Intersection at the crossing parameters.** For properly straddling segments, the two
intersection parameters are strictly between zero and one and give the same point. -/
public theorem crossParam_spec {a b c d : ℝ × ℝ}
    (h1 : Straddles (cross (d - c) (a - c)) (cross (d - c) (b - c)))
    (h2 : Straddles (cross (b - a) (c - a)) (cross (b - a) (d - a))) :
    let t := crossParam a b c d
    let s := crossParam c d a b
    0 < t ∧ t < 1 ∧ 0 < s ∧ s < 1 ∧
      (1 - t) • a + t • b = (1 - s) • c + s • d := by
  have hstrict : ∀ {p q : ℝ}, Straddles p q → 0 < p / (p - q) ∧ p / (p - q) < 1 := by
    rintro p q (⟨hp, hq⟩ | ⟨hp, hq⟩)
    · exact ⟨div_pos hp (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    · exact ⟨div_pos_of_neg_of_neg hp (by linarith),
        (div_lt_one_of_neg (by linarith)).mpr (by linarith)⟩
  have ⟨ht0, ht1⟩ := hstrict h1
  have ⟨hs0, hs1⟩ := hstrict h2
  refine ⟨ht0, ht1, hs0, hs1, ?_⟩
  have hne2 : cross (b - a) (c - a) - cross (b - a) (d - a) ≠ 0 := h2.sub_ne_zero
  have hden : cross (d - c) (a - c) - cross (d - c) (b - c) =
      -(cross (b - a) (c - a) - cross (b - a) (d - a)) := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
  apply Prod.ext
  · simp only [crossParam, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [hden]
    generalize hB : cross (b - a) (c - a) - cross (b - a) (d - a) = B at hne2 ⊢
    field_simp
    subst hB
    simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
  · simp only [crossParam, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [hden]
    generalize hB : cross (b - a) (c - a) - cross (b - a) (d - a) = B at hne2 ⊢
    field_simp
    subst hB
    simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring

-- When the first segment straddles the second supporting line, a shared affine point fixes the
-- parameter on the first segment.
public theorem crossParam_unique {a b c d : ℝ × ℝ}
    (h1 : Straddles (cross (d - c) (a - c)) (cross (d - c) (b - c)))
    {t s : ℝ} (h : (1 - t) • a + t • b = (1 - s) • c + s • d) :
    t = crossParam a b c d := by
  have hne : cross (d - c) (a - c) - cross (d - c) (b - c) ≠ 0 := h1.sub_ne_zero
  have hfx : (1 - t) * a.1 + t * b.1 = (1 - s) * c.1 + s * d.1 := by
    simpa using congrArg Prod.fst h
  have hfy : (1 - t) * a.2 + t * b.2 = (1 - s) * c.2 + s * d.2 := by
    simpa using congrArg Prod.snd h
  have hlin : cross (d - c) (a - c) - t * (cross (d - c) (a - c) - cross (d - c) (b - c)) = 0 := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]
    linear_combination -(d.2 - c.2) * hfx + (d.1 - c.1) * hfy
  dsimp only [crossParam]
  rw [eq_div_iff hne]
  linarith

end PlanarQueueNumber.Geometry.Faces
