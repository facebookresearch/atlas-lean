/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.HomotopyChange.Descent

/-!
# The ambiguity of a cofiber descent

Two descents with the same target restriction differ by a homotopy loop
from zero to zero. Descending that loop gives their difference as an actual
chain map. The loop descent is injective, because the shifted-source
inclusions recover every relevant component. This gives a free and
transitive translation action on any nonempty fiber of the restriction.
Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.homotopyCofiber

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
variable {F G K L : HomologicalComplex C c} {φ : F ⟶ G}
variable [HasHomotopyCofiber φ]

/-- Descend a zero-to-zero homotopy through φ. Its target restriction is zero.
Source: derived here. -/
def loopDescent (k : Homotopy (0 : F ⟶ K) 0) : homotopyCofiber φ ⟶ K :=
  desc φ 0 ((Homotopy.ofEq (by simp only [comp_zero])).trans k)

/-- The shifted-source inclusion reads the loop component.
Source: derived here. -/
@[reassoc] theorem inlX_loopDescent (k : Homotopy (0 : F ⟶ K) 0)
    (i j : ι) (hji : c.Rel j i) :
    inlX φ i j hji ≫ (loopDescent (φ := φ) k).f j = k.hom i j := by
  rw [loopDescent, inlX_desc_f]
  change 0 + k.hom i j = _
  exact zero_add _

/-- The loop descent vanishes on the original target complex.
Source: derived here. -/
@[reassoc] theorem inr_loopDescent (k : Homotopy (0 : F ⟶ K) 0) :
    inr φ ≫ loopDescent (φ := φ) k = 0 := by
  exact inr_desc φ 0 _

/-- The componentwise target restriction of a loop descent is zero.
Source: derived here. -/
@[reassoc] theorem inrX_loopDescent (k : Homotopy (0 : F ⟶ K) 0) (j : ι) :
    inrX φ j ≫ (loopDescent (φ := φ) k).f j = 0 := by
  exact inrX_desc_f φ 0 _ j

/-- No nonzero loop is lost by native descent.
Source: derived here. -/
theorem loopDescent_injective :
    Function.Injective (fun k : Homotopy (0 : F ⟶ K) 0 => loopDescent (φ := φ) k) := by
  intro h k e
  ext i j
  by_cases hji : c.Rel j i
  · have q := congrArg (fun f : homotopyCofiber φ ⟶ K => inlX φ i j hji ≫ f.f j) e
    simpa only [inlX_loopDescent] using q
  · rw [h.zero i j hji, k.zero i j hji]

/-- The constant loop gives the zero chain map.
Source: derived here. -/
@[simp] theorem loopDescent_refl :
    loopDescent (φ := φ) (Homotopy.refl (0 : F ⟶ K)) = 0 := by
  rw [loopDescent, desc_eq_zero_iff]
  refine ⟨rfl, ?_⟩
  intro i j
  simp only [Homotopy.trans_hom, Homotopy.ofEq_hom, Homotopy.refl_hom,
    Pi.zero_apply, zero_add]

/-- Concatenation of zero loops adds their descents.
Source: derived here. -/
theorem loopDescent_trans (h k : Homotopy (0 : F ⟶ K) 0) :
    loopDescent (φ := φ) (h.trans k) = loopDescent (φ := φ) h + loopDescent (φ := φ) k := by
  ext j
  by_cases hj : c.Rel j (c.next j)
  · apply ext_from_X φ (c.next j) j hj
    · change _ = inlX φ (c.next j) j hj ≫
        ((loopDescent (φ := φ) h).f j + (loopDescent (φ := φ) k).f j)
      rw [Preadditive.comp_add, inlX_loopDescent, inlX_loopDescent, inlX_loopDescent]
      rfl
    · change _ = inrX φ j ≫
        ((loopDescent (φ := φ) h).f j + (loopDescent (φ := φ) k).f j)
      rw [Preadditive.comp_add, inrX_loopDescent, inrX_loopDescent, inrX_loopDescent, add_zero]
  · apply ext_from_X' φ j hj
    change _ = inrX φ j ≫
      ((loopDescent (φ := φ) h).f j + (loopDescent (φ := φ) k).f j)
    rw [Preadditive.comp_add, inrX_loopDescent, inrX_loopDescent, inrX_loopDescent, add_zero]

/-- Reversing a zero loop negates its descent.
Source: derived here. -/
theorem loopDescent_symm (k : Homotopy (0 : F ⟶ K) 0) :
    loopDescent (φ := φ) k.symm = -loopDescent (φ := φ) k := by
  have e : k.trans k.symm = Homotopy.refl (0 : F ⟶ K) := by
    ext i j
    change k.hom i j + -k.hom i j = 0
    exact add_neg_cancel _
  have q := loopDescent_trans (φ := φ) k k.symm
  rw [e, loopDescent_refl] at q
  calc
    loopDescent (φ := φ) k.symm =
        (loopDescent (φ := φ) k + loopDescent (φ := φ) k.symm) -
          loopDescent (φ := φ) k := by abel
    _ = -loopDescent (φ := φ) k := by rw [← q, zero_sub]

/-- Translating a chosen nullhomotopy adds the loop descent to the map.
Source: derived here. -/
theorem desc_translate (α : G ⟶ K) (h : Homotopy (φ ≫ α) 0)
    (k : Homotopy (0 : F ⟶ K) 0) :
    desc φ α (h.trans k) = desc φ α h + loopDescent (φ := φ) k := by
  ext j
  by_cases hj : c.Rel j (c.next j)
  · apply ext_from_X φ (c.next j) j hj
    · change _ = inlX φ (c.next j) j hj ≫
        ((desc φ α h).f j + (loopDescent (φ := φ) k).f j)
      rw [Preadditive.comp_add, inlX_desc_f, inlX_loopDescent, inlX_desc_f]
      rfl
    · change _ = inrX φ j ≫ ((desc φ α h).f j + (loopDescent (φ := φ) k).f j)
      rw [Preadditive.comp_add, inrX_desc_f, inrX_loopDescent, inrX_desc_f, add_zero]
  · apply ext_from_X' φ j hj
    change _ = inrX φ j ≫ ((desc φ α h).f j + (loopDescent (φ := φ) k).f j)
    rw [Preadditive.comp_add, inrX_desc_f, inrX_loopDescent, inrX_desc_f, add_zero]

/-- The exact difference of two descents is the descent of the difference
of their nullhomotopies. Source: derived here. -/
theorem desc_sub_eq_loopDescent (α : G ⟶ K) (h k : Homotopy (φ ≫ α) 0) :
    desc φ α k - desc φ α h = loopDescent (φ := φ) (h.symm.trans k) := by
  have e : h.trans (h.symm.trans k) = k := by
    ext i j
    change h.hom i j + (-h.hom i j + k.hom i j) = k.hom i j
    abel
  have q := desc_translate α h (h.symm.trans k)
  rw [e] at q
  rw [q]
  abel

/-- Equality of two descents with the same restriction is equality of their
nullhomotopies, not just equality of their endpoint maps.
Source: derived here. -/
theorem desc_eq_desc_iff (α : G ⟶ K) (h k : Homotopy (φ ≫ α) 0) :
    desc φ α h = desc φ α k ↔ h = k := by
  constructor
  · intro e
    ext i j
    by_cases hji : c.Rel j i
    · have q := congrArg (fun f : homotopyCofiber φ ⟶ K => inlX φ i j hji ≫ f.f j) e
      simpa only [inlX_desc_f] using q
    · rw [h.zero i j hji, k.zero i j hji]
  · rintro rfl
    rfl

end HomologicalComplex.homotopyCofiber
