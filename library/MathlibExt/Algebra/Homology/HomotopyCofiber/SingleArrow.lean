/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.LocalCriteria
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Kernel and cokernel homology for an arrow concentrated in degree zero

A morphism \(f:A\to B\) gives a chain map between the single complexes
in degree zero. Its cofiber has homology \(\operatorname{coker}f\) in degree
zero and \(\ker f\) in degree one, and zero homology elsewhere. The two
charts are constructed from the general cofiber row and the native
single-complex homology isomorphisms.
-/

@[expose] public noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A B : C} (f : A ⟶ B)

private lemma cofiberSingle_homologyMap_isIso_away (n : ℤ) (hn : n ≠ 0) :
    IsIso (homologyMap ((single C (ComplexShape.down ℤ) 0).map f) n) := by
  have hA := isZero_single_obj_homology (ComplexShape.down ℤ) 0 A n hn
  have hB := isZero_single_obj_homology (ComplexShape.down ℤ) 0 B n hn
  exact hA.isIso hB _

/-- The degree-zero cofiber homology chart is the actual cokernel of f.

Its first step inverts the cokernel inclusion because preceding homology
of both single complexes is zero; its second step transports the original
homology cokernel through the two single-complex charts. -/
def cofiberSingleHomologyCokernelIso :
    (homotopyCofiber ((single C (ComplexShape.down ℤ) 0).map f)).homology 0 ≅
      cokernel f := by
  let φ := (single C (ComplexShape.down ℤ) 0).map f
  haveI : Mono (homologyMap φ (-1)) := by
    haveI : IsIso (homologyMap φ (-1)) := by
      exact cofiberSingle_homologyMap_isIso_away f (-1) (by decide)
    infer_instance
  haveI : IsIso (cofiberHomologyCokernelInclusion φ 0) :=
    cofiberHomologyCokernelInclusion_isIso_of_mono φ 0
  exact (asIso (cofiberHomologyCokernelInclusion φ 0)).symm ≪≫
    cokernel.mapIso (homologyMap φ 0) f
      (singleObjHomologySelfIso (ComplexShape.down ℤ) 0 A)
      (singleObjHomologySelfIso (ComplexShape.down ℤ) 0 B)
      (by exact singleObjHomologySelfIso_hom_naturality (ComplexShape.down ℤ) 0 f)

/-- The degree-one cofiber homology chart is the actual kernel of f.

The homology map of the single complexes is epi in degree one, since
both objects vanish there. The canonical row projection is therefore an
isomorphism, followed by transport of its kernel endpoint. -/
def cofiberSingleHomologyKernelIso :
    (homotopyCofiber ((single C (ComplexShape.down ℤ) 0).map f)).homology 1 ≅ kernel f := by
  let φ := (single C (ComplexShape.down ℤ) 0).map f
  haveI : Epi (homologyMap φ 1) := by
    haveI : IsIso (homologyMap φ 1) := by
      exact cofiberSingle_homologyMap_isIso_away f 1 (by decide)
    infer_instance
  haveI : IsIso (cofiberHomologyKernelProjection φ 1) :=
    cofiberHomologyKernelProjection_isIso_of_epi φ 1
  exact asIso (cofiberHomologyKernelProjection φ 1) ≪≫
    kernel.mapIso (homologyMap φ 0) f
      (singleObjHomologySelfIso (ComplexShape.down ℤ) 0 A)
      (singleObjHomologySelfIso (ComplexShape.down ℤ) 0 B)
      (by exact singleObjHomologySelfIso_hom_naturality (ComplexShape.down ℤ) 0 f)

/-- A cofiber of degree-zero single complexes has no other homology degrees. -/
lemma cofiberSingle_isZero_away (n : ℤ) (h₀ : n ≠ 0) (h₁ : n ≠ 1) :
    IsZero ((homotopyCofiber ((single C (ComplexShape.down ℤ) 0).map f)).homology n) := by
  let φ := (single C (ComplexShape.down ℤ) 0).map f
  haveI : Epi (homologyMap φ n) := by
    haveI : IsIso (homologyMap φ n) := by
      exact cofiberSingle_homologyMap_isIso_away f n h₀
    infer_instance
  haveI : Mono (homologyMap φ (n - 1)) := by
    haveI : IsIso (homologyMap φ (n - 1)) := by
      exact cofiberSingle_homologyMap_isIso_away f (n - 1) (by omega)
    infer_instance
  exact cofiberHomology_isZero_of_epi_mono φ n

/-- A monic degree-zero arrow has zero degree-one cofiber homology. -/
lemma cofiberSingle_isZero_one_of_mono [Mono f] :
    IsZero ((homotopyCofiber ((single C (ComplexShape.down ℤ) 0).map f)).homology 1) :=
  (isZero_kernel_of_mono f).of_iso (cofiberSingleHomologyKernelIso f)

/-- An epic degree-zero arrow has zero degree-zero cofiber homology. -/
lemma cofiberSingle_isZero_zero_of_epi [Epi f] :
    IsZero ((homotopyCofiber ((single C (ComplexShape.down ℤ) 0).map f)).homology 0) :=
  (isZero_cokernel_of_epi f).of_iso (cofiberSingleHomologyCokernelIso f)

/-- A nonzero actual kernel gives a nonzero degree-one cofiber class. -/
lemma cofiberSingle_not_isZero_one_of_kernel (hK : ¬ IsZero (kernel f)) :
    ¬ IsZero ((homotopyCofiber ((single C (ComplexShape.down ℤ) 0).map f)).homology 1) := by
  intro h
  exact hK (h.of_iso (cofiberSingleHomologyKernelIso f).symm)

/-- A nonzero actual cokernel gives a nonzero degree-zero cofiber class. -/
lemma cofiberSingle_not_isZero_zero_of_cokernel (hC : ¬ IsZero (cokernel f)) :
    ¬ IsZero ((homotopyCofiber ((single C (ComplexShape.down ℤ) 0).map f)).homology 0) := by
  intro h
  exact hC (h.of_iso (cofiberSingleHomologyCokernelIso f).symm)

end HomologicalComplex
