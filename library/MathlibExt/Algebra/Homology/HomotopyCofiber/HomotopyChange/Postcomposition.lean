/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.HomotopyChange.Restriction

/-!
# Naturality of the loop description in the target

Postcomposition acts on zero loops by the native postcomposition of
homotopies. The loop descent and restriction diagrams commute. Thus the
kernel parametrization is compatible with target maps, including maps
which are neither monic nor epic. The equality criterion uses exactly the
postcomposed loop components and makes no faithfulness assumption.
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

/-- The native postcomposition of a zero loop, with its zero endpoints
identified explicitly. Source: derived here. -/
def loopPostcomp (k : Homotopy (0 : F ⟶ K) 0) (u : K ⟶ L) :
    Homotopy (0 : F ⟶ L) 0 :=
  (Homotopy.ofEq (by simp only [zero_comp])).trans
    ((k.compRight u).trans (Homotopy.ofEq (by simp only [zero_comp])))

omit [DecidableRel c.Rel] in
/-- Given a loop `k : Homotopy (0 : F ⟶ K) 0` and a postcomposing map `u : K ⟶ L`,
postcomposition sends its component `k.hom i j` to `k.hom i j ≫ u.f j`.
Source: derived here. -/
theorem loopPostcomp_hom (k : Homotopy (0 : F ⟶ K) 0) (u : K ⟶ L) (i j : ι) :
    (loopPostcomp k u).hom i j = k.hom i j ≫ u.f j := by
  change 0 + (k.hom i j ≫ u.f j + 0) = _
  simp only [zero_add, add_zero]

/-- Loop descent commutes with postcomposition as an equality of chain maps.
Source: derived here. -/
theorem loopDescent_postcomp (k : Homotopy (0 : F ⟶ K) 0) (u : K ⟶ L) :
    loopDescent (φ := φ) k ≫ u = loopDescent (φ := φ) (loopPostcomp k u) := by
  ext j
  by_cases hj : c.Rel j (c.next j)
  · apply ext_from_X φ (c.next j) j hj
    · change inlX φ (c.next j) j hj ≫ ((loopDescent (φ := φ) k).f j ≫ u.f j) = _
      rw [← Category.assoc, inlX_loopDescent, inlX_loopDescent, loopPostcomp_hom]
    · change inrX φ j ≫ ((loopDescent (φ := φ) k).f j ≫ u.f j) = _
      rw [← Category.assoc, inrX_loopDescent, zero_comp, inrX_loopDescent]
  · apply ext_from_X' φ j hj
    change inrX φ j ≫ ((loopDescent (φ := φ) k).f j ≫ u.f j) = _
    rw [← Category.assoc, inrX_loopDescent, zero_comp, inrX_loopDescent]

/-- The restriction diagram commutes with every target map.
Source: derived here. -/
theorem targetRestriction_postcomp (f : homotopyCofiber φ ⟶ K) (u : K ⟶ L) :
    targetRestriction (φ := φ) (f ≫ u) = targetRestriction (φ := φ) f ≫ u := by
  change inr φ ≫ (f ≫ u) = (inr φ ≫ f) ≫ u
  exact (Category.assoc _ _ _).symm

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. The recovered kernel loop is
natural under postcomposition. Source: derived here. -/
theorem restrictionKernelLoop_postcomp (hc : ∀ j, ∃ i, c.Rel i j)
    (f : homotopyCofiber φ ⟶ K) (hf : inr φ ≫ f = 0) (u : K ⟶ L) :
    restrictionKernelLoop (φ := φ) hc (f ≫ u) (by rw [← Category.assoc, hf, zero_comp]) =
      loopPostcomp (restrictionKernelLoop (φ := φ) hc f hf) u := by
  apply loopDescent_injective (φ := φ)
  calc
    loopDescent (φ := φ)
        (restrictionKernelLoop (φ := φ) hc (f ≫ u)
          (by rw [← Category.assoc, hf, zero_comp])) = f ≫ u :=
      loopDescent_restrictionKernelLoop (φ := φ) hc _ _
    _ = loopDescent (φ := φ) (loopPostcomp (restrictionKernelLoop (φ := φ) hc f hf) u) := by
      simpa only [loopDescent_restrictionKernelLoop] using
        (loopDescent_postcomp (φ := φ) (restrictionKernelLoop (φ := φ) hc f hf) u)

/-- A postcomposed loop descent is zero exactly when each postcomposed
loop component is zero. Source: derived here. -/
theorem loopDescent_postcomp_eq_zero_iff (k : Homotopy (0 : F ⟶ K) 0) (u : K ⟶ L) :
    loopDescent (φ := φ) k ≫ u = 0 ↔ ∀ i j, k.hom i j ≫ u.f j = 0 := by
  rw [loopDescent_postcomp, loopDescent, desc_eq_zero_iff]
  simp only [eq_self_iff_true, true_and, loopPostcomp_hom, Homotopy.trans_hom, Homotopy.ofEq_hom,
    Pi.zero_apply, zero_add]

/-- The difference between postcomposed descents is detected by the
postcomposed difference of their chosen nullhomotopies.
Source: derived here. -/
theorem desc_postcomp_eq_iff (α : G ⟶ K) (h k : Homotopy (φ ≫ α) 0) (u : K ⟶ L) :
    desc φ α h ≫ u = desc φ α k ≫ u ↔
      ∀ i j, (k.hom i j - h.hom i j) ≫ u.f j = 0 := by
  have e : (desc φ α h ≫ u = desc φ α k ≫ u) ↔
      (desc φ α k - desc φ α h) ≫ u = 0 := by
    constructor
    · intro q
      rw [Preadditive.sub_comp, q, sub_self]
    · intro q
      rw [Preadditive.sub_comp] at q
      exact (sub_eq_zero.mp q).symm
  rw [e, desc_sub_eq_loopDescent, loopDescent_postcomp_eq_zero_iff]
  change (∀ i j, (-h.hom i j + k.hom i j) ≫ u.f j = 0) ↔ _
  simp only [sub_eq_add_neg, add_comm]

end HomologicalComplex.homotopyCofiber
