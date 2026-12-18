/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplex.SourceClassQuotientComparison
public import Mathlib.Algebra.Module.Submodule.LinearMap

/-!
# Actual kernel components of original source class comparisons

For an original class source retract and arbitrary compatible coefficient maps,
the complementary class \(\xi-E(R\xi)\) is an actual element of the native
restriction kernel. The original larger class comparison induces a linear
map of these kernels, using the already earned source-retract squares.

The kernel inclusion and complementary projection commute with the original
comparison in every integer degree. The class quotients and shifts remain
the existing native objects.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.WeightedKernel

namespace CochainComplex.HomComplex

universe uC vC uA uB

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  (K P L : CochainComplex C ℤ) (n : ℤ)
  (r : Retract ((HomotopyCategory.quotient C (.up ℤ)).obj K)
    ((HomotopyCategory.quotient C (.up ℤ)).obj P))
  {A : Type uA} [Ring A]
  (ρ : A →+* Subring.centralizer ({retractEndProjector r} :
    Set (End ((HomotopyCategory.quotient C (.up ℤ)).obj P))))

/-- **The complementary original class gives a native coefficient-linear kernel component.**
Use \(\xi\mapsto\xi-E(R\xi)\), with kernel membership earned from \(RE=1\)
on the original reindexed class maps.

Source: derived here.
-/
def classKernelPart :
    letI := smallerClassCoefficients K P L n r ρ
    letI := largerClassCoefficients K P L n r ρ
    CohomologyClass P L n →ₗ[Aᵐᵒᵖ] (restrictClassCoefficients K P L n r ρ).ker := by
  letI := smallerClassCoefficients K P L n r ρ
  letI := largerClassCoefficients K P L n r ρ
  exact (LinearMap.id - (extendClassCoefficients K P L n r ρ).comp
    (restrictClassCoefficients K P L n r ρ)).codRestrict
      (restrictClassCoefficients K P L n r ρ).ker (fun x => by
        change restrictClassCoefficients K P L n r ρ
          (x - extendClassCoefficients K P L n r ρ (restrictClassCoefficients K P L n r ρ x)) = 0
        rw [map_sub, restrictClassCoefficients_extend, sub_self])

/-- **The original class kernel component retains its exact complementary value.**
The underlying class of \(K\xi\) is \(\xi-E(R\xi)\).

Source: derived here.
-/
theorem classKernelPart_val (x : CohomologyClass P L n) :
    letI := smallerClassCoefficients K P L n r ρ
    letI := largerClassCoefficients K P L n r ρ
    (classKernelPart K P L n r ρ x).val =
      x - extendClassCoefficients K P L n r ρ (restrictClassCoefficients K P L n r ρ x) :=
  rfl

/-- **The original class kernel projection is identity on actual kernel elements.**
For \(\xi\in\ker R\), projecting the original class inclusion returns \(\xi\).

Source: derived here.
-/
theorem classKernelPart_kernel :
    letI := smallerClassCoefficients K P L n r ρ
    letI := largerClassCoefficients K P L n r ρ
    ∀ x : (restrictClassCoefficients K P L n r ρ).ker,
      classKernelPart K P L n r ρ x.val = x := by
  letI := smallerClassCoefficients K P L n r ρ
  letI := largerClassCoefficients K P L n r ρ
  intro x
  apply Subtype.ext
  change x.val - extendClassCoefficients K P L n r ρ
    (restrictClassCoefficients K P L n r ρ x.val) = x.val
  rw [LinearMap.mem_ker.mp x.property, map_zero, sub_zero]

/-- **Each original class splits into its actual extended restriction and kernel component.**
The identity is \(\xi=E(R\xi)+K\xi\), in the existing original class group.

Source: derived here.
-/
theorem classKernelPart_decomposition (x : CohomologyClass P L n) :
    letI := smallerClassCoefficients K P L n r ρ
    letI := largerClassCoefficients K P L n r ρ
    x = extendClassCoefficients K P L n r ρ (restrictClassCoefficients K P L n r ρ x) +
      (classKernelPart K P L n r ρ x).val := by
  letI := smallerClassCoefficients K P L n r ρ
  letI := largerClassCoefficients K P L n r ρ
  change x = extendClassCoefficients K P L n r ρ (restrictClassCoefficients K P L n r ρ x) +
    (x - extendClassCoefficients K P L n r ρ (restrictClassCoefficients K P L n r ρ x))
  exact (sub_add_cancel _ _).symm.trans (add_comm _ _)

variable (K' P' : CochainComplex C ℤ)
  {u : (HomotopyCategory.quotient C (.up ℤ)).obj K ⟶
    (HomotopyCategory.quotient C (.up ℤ)).obj K'}
  {v : (HomotopyCategory.quotient C (.up ℤ)).obj P ⟶
    (HomotopyCategory.quotient C (.up ℤ)).obj P'}
  (h : RetractArrow u v)
  {B : Type uB} [Ring B]
  (ρ' : A →+* Subring.centralizer ({retractEndProjector h.left} :
    Set (End ((HomotopyCategory.quotient C (.up ℤ)).obj P))))
  (σ : B →+* Subring.centralizer ({retractEndProjector h.right} :
    Set (End ((HomotopyCategory.quotient C (.up ℤ)).obj P'))))
  (χ : A →+* B)
  (hv : ∀ a : A, (ρ' a).val.asHom ≫ v = v ≫ (σ (χ a)).val.asHom)

/-- **The actual original class comparison restricts to a native kernel map.**
Use native linear-map restriction on the earned class kernel compatibility,
for the supplied source and coefficient diagrams.

Source: derived here.
-/
def classKernelComparison :
    letI := smallerClassCoefficients K P L n h.left ρ'
    letI := largerClassCoefficients K P L n h.left ρ'
    letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
    letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
    (restrictClassCoefficients K' P' L n h.right (σ.comp χ)).ker →ₗ[Aᵐᵒᵖ]
      (restrictClassCoefficients K P L n h.left ρ').ker := by
  letI := smallerClassCoefficients K P L n h.left ρ'
  letI := largerClassCoefficients K P L n h.left ρ'
  letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
  letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
  exact (largerClassComparison K P K' P' L n h ρ' σ χ hv).restrict
    (fun x hx => classComparison_preserves_restriction_kernel K P L n K' P' h ρ' σ χ hv hx)

/-- **The original class kernel map has the original larger comparison reader.**
For a kernel class, its underlying image is the original larger class comparison.

Source: derived here.
-/
theorem classKernelComparison_val :
    letI := smallerClassCoefficients K P L n h.left ρ'
    letI := largerClassCoefficients K P L n h.left ρ'
    letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
    letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
    ∀ x : (restrictClassCoefficients K' P' L n h.right (σ.comp χ)).ker,
      (classKernelComparison K P L n K' P' h ρ' σ χ hv x).val =
        largerClassComparison K P K' P' L n h ρ' σ χ hv x.val := fun _ => rfl

/-- **The original class comparison commutes with complementary kernel projection.**
For every original larger class, \(K(v^*\xi)=v^*_{\ker}(K'\xi)\).
The original all-integer class and coefficient data are retained.

Source: derived here.
-/
theorem classKernelComparison_part (x : CohomologyClass P' L n) :
    letI := smallerClassCoefficients K P L n h.left ρ'
    letI := largerClassCoefficients K P L n h.left ρ'
    letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
    letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
    classKernelPart K P L n h.left ρ' (largerClassComparison K P K' P' L n h ρ' σ χ hv x) =
      classKernelComparison K P L n K' P' h ρ' σ χ hv
        (classKernelPart K' P' L n h.right (σ.comp χ) x) := by
  letI := smallerClassCoefficients K P L n h.left ρ'
  letI := largerClassCoefficients K P L n h.left ρ'
  letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
  letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
  apply Subtype.ext
  change largerClassComparison K P K' P' L n h ρ' σ χ hv x -
      extendClassCoefficients K P L n h.left ρ'
        (restrictClassCoefficients K P L n h.left ρ'
          (largerClassComparison K P K' P' L n h ρ' σ χ hv x)) =
    largerClassComparison K P K' P' L n h ρ' σ χ hv
      (x - extendClassCoefficients K' P' L n h.right (σ.comp χ)
        (restrictClassCoefficients K' P' L n h.right (σ.comp χ) x))
  rw [map_sub, classComparison_projector]

end CochainComplex.HomComplex
