/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicStabilizer.Cosets

/-!
# Oriented readings of the defining square

Include the rotations of the four turns and of their reverse inverses. The first
letter is self-inverse. Either the other first-type letter is not self-inverse and
the four signed second-type letters are distinct, or both first-type letters are
self-inverse and the second-type turns are distinct inverses. In both cases a
second-type letter determines the rest of the reading. The same holds for a
first-type letter other than the first self-inverse letter.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.PeriodicStabilizer

open DoubleCoset

variable {G H : Type} [Group G] [Group H] {t u w v x y z r x' y' z' r' : G}
  {i : Bool} {U : Bool → Subgroup G} {j : Bool → H →* G}

/-- Eight readings of `t u w v`, writing `t` for the reverse turn at `t`. The
first four start at a first-type corner, the others at a second-type corner. The
readings need not be distinct. -/
inductive Reading (t u w v : G) : Bool → G → G → G → G → Prop where
  | startT : Reading t u w v false t u w v
  | startW : Reading t u w v false w v t u
  | reverseT : Reading t u w v false t v⁻¹ w⁻¹ u⁻¹
  | reverseW : Reading t u w v false w⁻¹ u⁻¹ t v⁻¹
  | startU : Reading t u w v true u w v t
  | startV : Reading t u w v true v t u w
  | reverseV : Reading t u w v true v⁻¹ w⁻¹ u⁻¹ t
  | reverseU : Reading t u w v true u⁻¹ t v⁻¹ w⁻¹

/-- The choices of second-type letters in the asymmetric and symmetric
cases. In either case `u` differs from its inverse. -/
structure Choices (w u v : G) : Prop where
  /-- The first second-type letter differs from its inverse. -/
  distinct : u⁻¹ ≠ u
  /-- The signs are all distinct in the asymmetric case. The second
  letter is prescribed in the self-inverse case. -/
  cases : (w⁻¹ ≠ w ∧ v⁻¹ ≠ v ∧ v ≠ u ∧ v ≠ u⁻¹) ∨ (w⁻¹ = w ∧ v = u⁻¹)

/-- All eight readings are closed under rotation. -/
theorem reading_rotates : Rotates (Reading t u w v) := by
  intro i x y z r h
  cases h <;> constructor

/-- Reversing the word and inverting its turns gives an allowed reading when `t`
is self-inverse. -/
theorem Reading.reverse (ht : t⁻¹ = t) (h : Reading t u w v i x y z r) :
    Reading t u w v (!i) r⁻¹ z⁻¹ y⁻¹ x⁻¹ := by
  cases h <;> simp only [ht, inv_inv] <;> constructor

/-- The data of the four typed letters give typed readings when the
twists belong to their subgroups and `t` is self-inverse. -/
theorem typed_readings (hj : ∀ i h, j i h ∈ U i) (ht : t ∈ U false) (hw : w ∈ U false)
    (hu : u ∈ U true) (hv : v ∈ U true) (inv : t⁻¹ = t) :
    Typed U j (Reading t u w v) := by
  refine ⟨hj, ?_, fun _ _ _ _ _ => Reading.reverse inv⟩
  intro i x y z r h
  cases h <;> first | assumption | apply Subgroup.inv_mem; assumption

/-- The first turn at a first-type origin is one of three possible letters. -/
theorem Reading.first (h : Reading t u w v false x y z r) : x = t ∨ x = w ∨ x = w⁻¹ := by
  cases h <;> simp

/-- The first turn at a second-type origin is one of four signed letters. -/
theorem Reading.second (h : Reading t u w v true x y z r) :
    x = u ∨ x = u⁻¹ ∨ x = v ∨ x = v⁻¹ := by
  cases h <;> simp

/-- Under the side conditions, opposite first-type turns of a square cannot be
inverses. -/
theorem Reading.opposite {M : Subgroup G} (s : Sides M t w)
    (h : Reading t u w v false x y z r) : z ≠ x⁻¹ := by
  have e : w ≠ t := fun k => s.apart (congrArg (mk M M) k.symm)
  have f : w⁻¹ ≠ t := fun k => e (by rw [← inv_inv w, k, s.inv])
  cases h <;> simp [s.inv, e, f, Ne.symm e, Ne.symm f]

/-- With self-inverse `t` and the allowed choices, a pair of inverse second-type
letters determines two reverse readings at those letters. -/
theorem Choices.inverse (h : Choices w u v) (ht : t⁻¹ = t)
    (a : Reading t u w v true x y z r) (b : Reading t u w v true x' y' z' r')
    (e : x' = x⁻¹) : Reverses x y z r x' y' z' r' := by
  have hu := h.distinct
  rcases h.cases with ⟨_, hv, ne, ni⟩ | ⟨hw, rfl⟩
  · have h₁ : v⁻¹ ≠ u := fun k => ni (by rw [← inv_inv v, k])
    have h₂ : v⁻¹ ≠ u⁻¹ := fun k => ne (inv_injective k)
    cases a <;> cases b <;> simp only [Reverses, ht, inv_inv] at * <;> grind
  cases a <;> cases b <;> simp only [Reverses, ht, hw, inv_inv] at * <;> grind

/-- When `t` is self-inverse and the choices hold, inverse letters at first-type
corners both different from `t` determine reverse readings. -/
theorem Choices.first_inverse (h : Choices w u v) (ht : t⁻¹ = t)
    (a : Reading t u w v false x y z r) (b : Reading t u w v false x' y' z' r')
    (ne : x ≠ t) (ne' : x' ≠ t) (e : x' = x⁻¹) :
    Reverses x y z r x' y' z' r' := by
  rcases h.cases with ⟨hw, _⟩ | ⟨hw, rfl⟩
  · cases a <;> cases b <;> simp only [Reverses, ht, inv_inv] at * <;> grind
  cases a <;> cases b <;> simp only [Reverses, ht, hw, inv_inv] at * <;> grind

/-- Inverse second-type turns of one square enclose a turn squaring to
one, under the two allowed choices and self-inverseness of `t`. -/
theorem Choices.tip (h : Choices w u v) (ht : t⁻¹ = t)
    (a : Reading t u w v true x y z r) (e : z = x⁻¹) : y * y = 1 := by
  have ht' : t * t = 1 := by simpa only [ht] using inv_mul_cancel t
  rcases h.cases with ⟨_, _, _, ni⟩ | ⟨hw, rfl⟩
  · have h₁ : v⁻¹ ≠ u := fun k => ni (by rw [← inv_inv v, k])
    cases a <;> grind [inv_inv]
  have hw' : w * w = 1 := by simpa only [hw] using inv_mul_cancel w
  cases a <;> simp [hw, ht', hw']

end MathlibExt.GroupTheory.PeriodicStabilizer
