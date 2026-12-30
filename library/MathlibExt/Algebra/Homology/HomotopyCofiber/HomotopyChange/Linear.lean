/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.HomotopyChange.Restriction
public import Mathlib.Algebra.Homology.Linear

/-!
# Scalar actions on cofiber descent ambiguity

In an R-linear category, the native scalar action on homotopies acts on
zero loops. Loop descent respects this action, and the kernel parameter
recovered from restriction respects scalar multiplication of the map.
The additive scalar law also gives the composition law for the resulting
shears of the cofiber of zero. Only a semiring and the given R-linear
category structure are required.
Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w uR

namespace HomologicalComplex.homotopyCofiber

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {R : Type uR} [Semiring R] [Linear R C]
variable {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
variable {F G K : HomologicalComplex C c} {φ : F ⟶ G}
variable [HasHomotopyCofiber φ]

/-- The native scalar multiplication of a zero loop, with its zero endpoints
identified. Source: derived here. -/
def loopScale (r : R) (k : Homotopy (0 : F ⟶ K) 0) : Homotopy (0 : F ⟶ K) 0 :=
  (Homotopy.ofEq (by simp only [smul_zero])).trans
    ((k.smul r).trans (Homotopy.ofEq (by simp only [smul_zero])))

omit [DecidableRel c.Rel] in
/-- The loop component is the actual scalar multiple.
Source: derived here. -/
theorem loopScale_hom (r : R) (k : Homotopy (0 : F ⟶ K) 0) (i j : ι) :
    (loopScale r k).hom i j = r • k.hom i j := by
  change 0 + (r • k.hom i j + 0) = _
  simp only [zero_add, add_zero]

/-- Native loop descent is R-linear in the loop parameter.
Source: derived here. -/
theorem loopDescent_loopScale (r : R) (k : Homotopy (0 : F ⟶ K) 0) :
    loopDescent (φ := φ) (loopScale r k) = r • loopDescent (φ := φ) k := by
  ext j
  by_cases hj : c.Rel j (c.next j)
  · apply ext_from_X φ (c.next j) j hj
    · change _ = inlX φ (c.next j) j hj ≫ (r • (loopDescent (φ := φ) k).f j)
      rw [inlX_loopDescent, loopScale_hom, Linear.comp_smul, inlX_loopDescent]
    · change _ = inrX φ j ≫ (r • (loopDescent (φ := φ) k).f j)
      rw [inrX_loopDescent, Linear.comp_smul, inrX_loopDescent, smul_zero]
  · apply ext_from_X' φ j hj
    change _ = inrX φ j ≫ (r • (loopDescent (φ := φ) k).f j)
    rw [inrX_loopDescent, Linear.comp_smul, inrX_loopDescent, smul_zero]

omit [DecidableRel c.Rel] in
/-- The scalar zero gives the constant loop.
Source: derived here. -/
@[simp] theorem loopScale_zero (k : Homotopy (0 : F ⟶ K) 0) :
    loopScale (0 : R) k = Homotopy.refl (0 : F ⟶ K) := by
  ext i j
  rw [loopScale_hom]
  change (0 : R) • k.hom i j = 0
  exact zero_smul _ _

omit [DecidableRel c.Rel] in
/-- The scalar one preserves the loop.
Source: derived here. -/
@[simp] theorem loopScale_one (k : Homotopy (0 : F ⟶ K) 0) : loopScale (1 : R) k = k := by
  ext i j
  rw [loopScale_hom, one_smul]

omit [DecidableRel c.Rel] in
/-- Adding scalars concatenates their scaled zero loops.
Source: derived here. -/
theorem loopScale_add (r s : R) (k : Homotopy (0 : F ⟶ K) 0) :
    loopScale (r + s) k = (loopScale r k).trans (loopScale s k) := by
  ext i j
  change (loopScale (r + s) k).hom i j = (loopScale r k).hom i j + (loopScale s k).hom i j
  rw [loopScale_hom, loopScale_hom, loopScale_hom, add_smul]

omit [DecidableRel c.Rel] in
/-- Multiplication of scalars gives the ordered iterated scalar action.
Source: derived here. -/
theorem loopScale_mul (r s : R) (k : Homotopy (0 : F ⟶ K) 0) :
    loopScale (r * s) k = loopScale r (loopScale s k) := by
  ext i j
  rw [loopScale_hom, loopScale_hom, loopScale_hom, mul_smul]

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. The actual kernel
parametrization respects scalar multiplication. The scaled kernel equation follows from
linearity. Source: derived here. -/
theorem restrictionKernelLoop_scale (r : R) (hc : ∀ j, ∃ i, c.Rel i j)
    (f : homotopyCofiber φ ⟶ K) (hf : inr φ ≫ f = 0) :
    restrictionKernelLoop (φ := φ) hc (r • f) (by rw [Linear.comp_smul, hf, smul_zero]) =
      loopScale r (restrictionKernelLoop (φ := φ) hc f hf) := by
  apply loopDescent_injective (φ := φ)
  calc
    loopDescent (φ := φ)
        (restrictionKernelLoop (φ := φ) hc (r • f)
          (by rw [Linear.comp_smul, hf, smul_zero])) = r • f :=
      loopDescent_restrictionKernelLoop (φ := φ) hc _ _
    _ = r • loopDescent (φ := φ) (restrictionKernelLoop (φ := φ) hc f hf) :=
      congrArg (fun t : homotopyCofiber φ ⟶ K => r • t)
        (loopDescent_restrictionKernelLoop (φ := φ) hc f hf).symm
    _ = loopDescent (φ := φ) (loopScale r (restrictionKernelLoop (φ := φ) hc f hf)) :=
      (loopDescent_loopScale (φ := φ) r (restrictionKernelLoop (φ := φ) hc f hf)).symm

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. Scaled zero-loop shears
compose according to addition of scalars. This is an identity of actual cofiber automorphisms.
Source: derived here. -/
theorem homotopyChangeMap_loopScale_add [HasHomotopyCofiber (0 : F ⟶ G)]
    (r s : R) (k : Homotopy (0 : F ⟶ G) 0) (hc : ∀ j, ∃ i, c.Rel i j) :
    homotopyChangeMap (loopScale (r + s) k) hc =
      homotopyChangeMap (loopScale r k) hc ≫ homotopyChangeMap (loopScale s k) hc := by
  rw [loopScale_add, homotopyChangeMap_trans]

end HomologicalComplex.homotopyCofiber
