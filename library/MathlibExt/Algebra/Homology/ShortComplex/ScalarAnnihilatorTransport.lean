/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarAnnihilatorQuotientCharts
public import MathlibExt.Algebra.Homology.ShortComplex.ScalarTorsionBocksteinNaturality

/-!
# Original homomorphisms on scalar annihilators and quotient Bocksteins

The subgroup and quotient maps act on original representatives. Their identity
and composition laws make the annihilator and mod-scalar constructions functorial.
The concrete charts intertwine them with native scalar kernel and cokernel maps,
so an original morphism of short exact rows preserves the Bockstein value in the
actual subgroup and quotient models, not only in abstract categorical kernels.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace CategoryTheory.ShortComplex.ScalarTorsion

open CategoryTheory CategoryTheory.Limits

variable {G H K : AddCommGrpCat.{u}} (n : ℤ)

/-- The annihilator identity acts identically on the original subgroup. -/
@[simp]
theorem annihilatorMap_id : annihilatorMap n (𝟙 G) = 𝟙 (annihilatorGroup G n) := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  rfl

/-- Annihilator maps compose in the order of the original homomorphisms. -/
theorem annihilatorMap_comp (f : G ⟶ H) (g : H ⟶ K) :
    annihilatorMap n f ≫ annihilatorMap n g = annihilatorMap n (f ≫ g) := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  rfl

/-- The scalar quotient identity acts identically on every representative. -/
@[simp]
theorem scalarQuotientMap_id :
    scalarQuotientMap n (𝟙 G) = 𝟙 (scalarQuotientGroup G n) := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  refine Quotient.inductionOn x ?_
  intro x
  rfl

/-- Scalar quotient maps compose in the order of the original homomorphisms. -/
theorem scalarQuotientMap_comp (f : G ⟶ H) (g : H ⟶ K) :
    scalarQuotientMap n f ≫ scalarQuotientMap n g = scalarQuotientMap n (f ≫ g) := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  refine Quotient.inductionOn x ?_
  intro x
  rfl

/-- The inverse annihilator chart intertwines the original subgroup map. -/
@[reassoc]
theorem annihilatorKernelIso_inv_naturality (f : G ⟶ H) :
    annihilatorMap n f ≫ (annihilatorKernelIso H n).inv =
      (annihilatorKernelIso G n).inv ≫ scalarKernelMap n f := by
  apply (cancel_mono (kernel.ι (groupScalar H n))).1
  rw [Category.assoc, annihilatorKernelIso_inv_ι,
    Category.assoc, scalarKernelMap_ι, ← Category.assoc, annihilatorKernelIso_inv_ι]
  rfl

/-- The scalar quotient chart intertwines the original quotient map. -/
@[reassoc]
theorem scalarQuotientIso_hom_naturality (f : G ⟶ H) :
    scalarCokernelMap n f ≫ (scalarQuotientIso H n).hom =
      (scalarQuotientIso G n).hom ≫ scalarQuotientMap n f := by
  apply (cancel_epi (cokernel.π (groupScalar G n))).1
  rw [← Category.assoc, scalarCokernelMap_π, Category.assoc,
    scalarQuotientIso_π_hom, ← Category.assoc, scalarQuotientIso_π_hom]
  rfl

variable {R T : ShortComplex AddCommGrpCat.{u}}
  (hR : R.ShortExact) (hT : T.ShortExact)

/-- An original row map preserves the Bockstein in its annihilator/quotient models. -/
@[reassoc]
theorem annihilatorBockstein_naturality (α : R ⟶ T) :
    annihilatorMap n α.τ₃ ≫ annihilatorBockstein T hT n =
      annihilatorBockstein R hR n ≫ scalarQuotientMap n α.τ₁ := by
  calc
    _ = (annihilatorMap n α.τ₃ ≫ (annihilatorKernelIso T.X₃ n).inv) ≫
        bockstein T hT n ≫ (scalarQuotientIso T.X₁ n).hom := by
      simp only [annihilatorBockstein, Category.assoc]
    _ = (annihilatorKernelIso R.X₃ n).inv ≫
        (scalarKernelMap n α.τ₃ ≫ bockstein T hT n) ≫
          (scalarQuotientIso T.X₁ n).hom := by
      rw [annihilatorKernelIso_inv_naturality]
      simp only [Category.assoc]
    _ = (annihilatorKernelIso R.X₃ n).inv ≫ bockstein R hR n ≫
        (scalarCokernelMap n α.τ₁ ≫ (scalarQuotientIso T.X₁ n).hom) := by
      rw [bockstein_naturality hR hT]
      simp only [Category.assoc]
    _ = _ := by
      rw [scalarQuotientIso_hom_naturality]
      simp only [annihilatorBockstein, Category.assoc]

/-- The naturality square also holds on each original annihilator element. -/
theorem annihilatorBockstein_naturality_apply (α : R ⟶ T) (x : annihilatorGroup R.X₃ n) :
    annihilatorBockstein T hT n (annihilatorMap n α.τ₃ x) =
      scalarQuotientMap n α.τ₁ (annihilatorBockstein R hR n x) := by
  exact congrArg (fun f : annihilatorGroup R.X₃ n ⟶ scalarQuotientGroup T.X₁ n => f x)
    (annihilatorBockstein_naturality n hR hT α)

/-- Original row transport preserves every vanishing Bockstein value. -/
theorem annihilatorBockstein_zero_value_map (α : R ⟶ T)
    (x : annihilatorGroup R.X₃ n) (hx : annihilatorBockstein R hR n x = 0) :
    annihilatorBockstein T hT n (annihilatorMap n α.τ₃ x) = 0 := by
  rw [annihilatorBockstein_naturality_apply n hR hT, hx]
  exact (scalarQuotientMap n α.τ₁).hom.map_zero

end CategoryTheory.ShortComplex.ScalarTorsion
