/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.HomotopyChange.Loops

/-!
# The kernel and image of cofiber restriction

Restriction along the target inclusion is an additive map on Hom groups.
Its kernel is parametrized by zero-to-zero homotopy loops of the source
complex. Its image consists exactly of maps whose composite with φ has a
nullhomotopy. These descriptions concern actual maps and actual homotopy
data. They require neither an abelian category nor an exact coefficient
functor. The loop parameter is recovered from the native inclusion
nullhomotopy and the map in the restriction kernel.
Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.homotopyCofiber

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
variable {F G K : HomologicalComplex C c} {φ : F ⟶ G}
variable [HasHomotopyCofiber φ]

/-- The additive restriction along the actual cofiber target inclusion.
Source: derived here. -/
def targetRestriction : (homotopyCofiber φ ⟶ K) →+ (G ⟶ K) :=
  Preadditive.leftComp K (inr φ)

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. A map in the restriction
kernel determines a zero-to-zero homotopy by postcomposing the canonical inclusion
nullhomotopy. Source: derived here. -/
def restrictionKernelLoop (hc : ∀ j, ∃ i, c.Rel i j)
    (f : homotopyCofiber φ ⟶ K) (hf : inr φ ≫ f = 0) : Homotopy (0 : F ⟶ K) 0 :=
  (Homotopy.ofEq (by simp only [Category.assoc, hf, comp_zero])).trans
    (((inrCompHomotopy φ hc).compRight f).trans
      (Homotopy.ofEq (by simp only [zero_comp])))

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. Let
`f : homotopyCofiber φ ⟶ K` have zero target restriction, `inr φ ≫ f = 0`.
The recovered loop component is the original shifted-source inclusion followed by `f.f j`.
Source: derived here. -/
theorem restrictionKernelLoop_hom (hc : ∀ j, ∃ i, c.Rel i j)
    (f : homotopyCofiber φ ⟶ K) (hf : inr φ ≫ f = 0) (i j : ι) (hji : c.Rel j i) :
    (restrictionKernelLoop hc f hf).hom i j = inlX φ i j hji ≫ f.f j := by
  change 0 + ((inrCompHomotopy φ hc).hom i j ≫ f.f j + 0) = _
  rw [add_zero, zero_add, inrCompHomotopy_hom]

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. Descending the recovered loop
restores the original map in the kernel. Source: derived here. -/
theorem loopDescent_restrictionKernelLoop (hc : ∀ j, ∃ i, c.Rel i j)
    (f : homotopyCofiber φ ⟶ K) (hf : inr φ ≫ f = 0) :
    loopDescent (φ := φ) (restrictionKernelLoop hc f hf) = f := by
  ext j
  by_cases hj : c.Rel j (c.next j)
  · apply ext_from_X φ (c.next j) j hj
    · rw [inlX_loopDescent, restrictionKernelLoop_hom]
    · rw [inrX_loopDescent]
      have q := congrArg (fun t : G ⟶ K => t.f j) hf
      change (inrX φ j ≫ f.f j : G.X j ⟶ K.X j) = 0 at q
      exact q.symm
  · apply ext_from_X' φ j hj
    rw [inrX_loopDescent]
    have q := congrArg (fun t : G ⟶ K => t.f j) hf
    change (inrX φ j ≫ f.f j : G.X j ⟶ K.X j) = 0 at q
    exact q.symm

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. A zero-to-zero homotopy loop
of the source descends to a map in the kernel of restriction along `inr φ`. Conversely, a map f
in this kernel recovers a loop by postcomposing the canonical inclusion nullhomotopy with f and
identifying its zero endpoints. Each related component is the shifted-source restriction of f,
and descending the recovered loop restores f. Source: derived here. -/
def restrictionKernelEquiv (hc : ∀ j, ∃ i, c.Rel i j) :
    Homotopy (0 : F ⟶ K) 0 ≃ {f : homotopyCofiber φ ⟶ K // inr φ ≫ f = 0} where
  toFun k := ⟨loopDescent (φ := φ) k, inr_loopDescent k⟩
  invFun f := restrictionKernelLoop hc f.val f.property
  left_inv k := by
    apply loopDescent_injective (φ := φ)
    exact loopDescent_restrictionKernelLoop hc _ _
  right_inv f := by
    apply Subtype.ext
    exact loopDescent_restrictionKernelLoop hc f.val f.property

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. The image of loop descent is
exactly the restriction kernel. Source: derived here. -/
theorem mem_range_loopDescent_iff (hc : ∀ j, ∃ i, c.Rel i j)
    (f : homotopyCofiber φ ⟶ K) :
    f ∈ Set.range (fun k : Homotopy (0 : F ⟶ K) 0 => loopDescent (φ := φ) k) ↔
      inr φ ≫ f = 0 := by
  constructor
  · rintro ⟨k, rfl⟩
    exact inr_loopDescent k
  · intro hf
    exact ⟨restrictionKernelLoop hc f hf, loopDescent_restrictionKernelLoop hc f hf⟩

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. A target map α extends over
the cofiber of φ exactly when `φ ≫ α` has a nullhomotopy. An extension produces one by
postcomposing the canonical inclusion nullhomotopy; a chosen nullhomotopy produces the
extension by native descent. Source: derived here. -/
theorem mem_range_targetRestriction_iff (hc : ∀ j, ∃ i, c.Rel i j) (α : G ⟶ K) :
    α ∈ Set.range (targetRestriction (φ := φ) (K := K)) ↔ Nonempty (Homotopy (φ ≫ α) 0) := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨(Homotopy.ofEq (Category.assoc φ (inr φ) f).symm).trans
      (((inrCompHomotopy φ hc).compRight f).trans (Homotopy.ofEq (by simp)))⟩
  · rintro ⟨h⟩
    exact ⟨desc φ α h, inr_desc φ α h⟩

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. Every map with the same
restriction as a chosen descent has a unique loop parameter relative to that descent. Source:
derived here. -/
theorem unique_loop_of_same_restriction (hc : ∀ j, ∃ i, c.Rel i j)
    (α : G ⟶ K) (h : Homotopy (φ ≫ α) 0) (f : homotopyCofiber φ ⟶ K)
    (hf : inr φ ≫ f = α) :
    ∃! k : Homotopy (0 : F ⟶ K) 0, f = desc φ α h + loopDescent (φ := φ) k := by
  have hz : inr φ ≫ (f - desc φ α h) = 0 := by
    rw [Preadditive.comp_sub, hf, inr_desc, sub_self]
  let k := restrictionKernelLoop hc (f - desc φ α h) hz
  have hk : loopDescent (φ := φ) k = f - desc φ α h :=
    loopDescent_restrictionKernelLoop hc _ hz
  refine ⟨k, ?_, ?_⟩
  · calc
      f = desc φ α h + (f - desc φ α h) := by abel
      _ = desc φ α h + loopDescent (φ := φ) k :=
        congrArg (fun m : homotopyCofiber φ ⟶ K => desc φ α h + m) hk.symm
  · intro l hl
    apply loopDescent_injective (φ := φ)
    calc
      loopDescent (φ := φ) l =
          (desc φ α h + loopDescent (φ := φ) l) - desc φ α h := by abel
      _ = f - desc φ α h :=
        congrArg (fun m : homotopyCofiber φ ⟶ K => m - desc φ α h) hl.symm
      _ = loopDescent (φ := φ) k := hk.symm

end HomologicalComplex.homotopyCofiber
