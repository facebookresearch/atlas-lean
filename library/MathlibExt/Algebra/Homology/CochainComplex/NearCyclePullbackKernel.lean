/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.NearCyclePullback
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Comparing witnessed near cycles with the quotient-kernel model

In an abelian category a monomorphism is the kernel of its cokernel. Therefore
the actual near-cycle kernel has a unique later-filtration witness, and the
pullback model is isomorphic to the original quotient-kernel model. Monicity
is required only for that original later-filtration inclusion. The comparison
keeps the actual map into the filtration piece.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CochainComplex.DecreasingDiagram.PullbackModel

variable {C : Type u} [Category.{v} C] [Abelian C]
  (F : ℤᵒᵖ ⥤ CochainComplex C ℤ)

/-- The pullback's cycle component satisfies the original quotient test. -/
def toKernel (p : ℤ) (r : ℕ) (n : ℤ) : obj F p r n ⟶ nearCycles F p r n :=
  kernel.lift (nearCycleTest F p r n) (ι F p r n) (by
    change ι F p r n ≫ differential F p n ≫ cokernel.π (laterInclusion F p r n) = 0
    rw [← Category.assoc, condition, Category.assoc, cokernel.condition, comp_zero])

/-- The map to the kernel model commutes with the maps into the filtration piece. -/
@[reassoc (attr := simp)]
theorem toKernel_ι (p : ℤ) (r : ℕ) (n : ℤ) :
    toKernel F p r n ≫ CochainComplex.DecreasingDiagram.ι F p r n = ι F p r n := by
  simp only [toKernel, kernel.lift_ι]

/-- Normality of the actual mono produces the original later-filtration witness. -/
def kernelWitness (p : ℤ) (r : ℕ) (n : ℤ) [Mono (laterInclusion F p r n)] :
    nearCycles F p r n ⟶ (F.obj (op (p + (r : ℤ)))).X (n + 1) :=
  Abelian.monoLift (laterInclusion F p r n)
    (CochainComplex.DecreasingDiagram.ι F p r n ≫ differential F p n) (by
      have zeroTest : CochainComplex.DecreasingDiagram.ι F p r n ≫ differential F p n ≫
          cokernel.π (laterInclusion F p r n) = 0 := by
        change kernel.ι (nearCycleTest F p r n) ≫ nearCycleTest F p r n = 0
        exact kernel.condition (nearCycleTest F p r n)
      exact (Category.assoc (CochainComplex.DecreasingDiagram.ι F p r n)
        (differential F p n) (cokernel.π (laterInclusion F p r n))).trans zeroTest)

/-- The inclusion of the kernel witness is the differential of the near cycle. -/
@[reassoc (attr := simp)]
theorem kernelWitness_comp (p : ℤ) (r : ℕ) (n : ℤ)
    [Mono (laterInclusion F p r n)] :
    kernelWitness F p r n ≫ laterInclusion F p r n =
      CochainComplex.DecreasingDiagram.ι F p r n ≫ differential F p n :=
  Abelian.monoLift_comp _ _ _

/-- The kernel lifts to the pullback using its earned normal-mono witness. -/
def fromKernel (p : ℤ) (r : ℕ) (n : ℤ) [Mono (laterInclusion F p r n)] :
    nearCycles F p r n ⟶ obj F p r n :=
  pullback.lift (CochainComplex.DecreasingDiagram.ι F p r n)
    (kernelWitness F p r n) (kernelWitness_comp F p r n).symm

/-- The map from the kernel model commutes with the maps into the filtration piece. -/
@[reassoc (attr := simp)]
theorem fromKernel_ι (p : ℤ) (r : ℕ) (n : ℤ) [Mono (laterInclusion F p r n)] :
    fromKernel F p r n ≫ ι F p r n = CochainComplex.DecreasingDiagram.ι F p r n := by
  simp only [fromKernel, pullback.lift_fst]

/-- The witness of the map from the kernel model is the kernel witness. -/
@[reassoc (attr := simp)]
theorem fromKernel_witness (p : ℤ) (r : ℕ) (n : ℤ)
    [Mono (laterInclusion F p r n)] :
    fromKernel F p r n ≫ witness F p r n = kernelWitness F p r n := by
  simp only [fromKernel, pullback.lift_snd]

/-- The witnessed and quotient-kernel models agree under the actual mono hypothesis. -/
def kernelIso (p : ℤ) (r : ℕ) (n : ℤ) [Mono (laterInclusion F p r n)] :
    obj F p r n ≅ nearCycles F p r n where
  hom := toKernel F p r n
  inv := fromKernel F p r n
  hom_inv_id := by
    apply (cancel_mono (ι F p r n)).1
    simp only [Category.assoc, fromKernel_ι, toKernel_ι, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (CochainComplex.DecreasingDiagram.ι F p r n)).1
    simp only [Category.assoc, toKernel_ι, fromKernel_ι, Category.id_comp]

/-- The comparison isomorphism commutes with the maps into the filtration piece. -/
@[reassoc (attr := simp)]
theorem kernelIso_hom_ι (p : ℤ) (r : ℕ) (n : ℤ)
    [Mono (laterInclusion F p r n)] :
    (kernelIso F p r n).hom ≫ CochainComplex.DecreasingDiagram.ι F p r n = ι F p r n :=
  toKernel_ι F p r n

/-- The inverse of the comparison isomorphism commutes with the maps into the filtration piece. -/
@[reassoc (attr := simp)]
theorem kernelIso_inv_ι (p : ℤ) (r : ℕ) (n : ℤ)
    [Mono (laterInclusion F p r n)] :
    (kernelIso F p r n).inv ≫ ι F p r n = CochainComplex.DecreasingDiagram.ι F p r n :=
  fromKernel_ι F p r n

/-- The comparison keeps the original offset and filtration maps. -/
theorem toKernel_map (p q : ℤ) (r s : ℕ) (hpq : p ≤ q)
    (hcut : p + (r : ℤ) ≤ q + (s : ℤ)) (n : ℤ) :
    map F p q r s hpq hcut n ≫ toKernel F p r n =
      toKernel F q s n ≫ CochainComplex.DecreasingDiagram.map F p q r s hpq hcut n := by
  apply (cancel_mono (CochainComplex.DecreasingDiagram.ι F p r n)).1
  simp only [Category.assoc, toKernel_ι, toKernel_ι_assoc, map_ι,
    CochainComplex.DecreasingDiagram.map_ι, CochainComplex.DecreasingDiagram.map_ι_assoc]

end CochainComplex.DecreasingDiagram.PullbackModel
