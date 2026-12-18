/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.OriginalProductTailCoordinates
public import MathlibExt.Algebra.Homology.CountableProductTail
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Actual cochain tail terms and original absolute product coordinates

The original cochain $K$ is equipped with its actual termwise product chart
$\chi_n:K^n\cong\prod_i X_{n,i}$ and original prefix projection. Its actual tail
is the cochain kernel of that projection. Evaluation preserves the native kernel;
then the original product chart transports that component kernel to the native
product-prefix kernel. The earned tail-coordinate product comparison gives the
actual absolute tail coordinates $i\ge p$, retaining the original inclusion.
No term or cycle lift is an input.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uI

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type uI} {c : ComplexShape I}
  (K : HomologicalComplex C c) (X : I → ℕ → C)
  [∀ i, HasProduct (X i)] (χ : ∀ i, K.X i ≅ ∏ᶜ X i)
  (b : ∀ i j n, X i n ⟶ X j n)
  (a : ∀ i j n, (k : Fin n) → X i k.val ⟶ X j n)
  (hrow : ∀ i j n, K.d i j ≫ (χ j).hom ≫ Pi.π (X j) n =
    (χ i).hom ≫ (Pi.π (X i) n ≫ b i j n +
      ∑ k : Fin n, Pi.π (X i) k.val ≫ a i j n k))
  (p : ℕ) (n : I)

local notation "pr" => countableProductPrefixProjection K X χ b a hrow p
local notation "tail" => kernel pr

/-- **The actual component kernel comparison.** Evaluation at the original
cochain degree $n$ preserves the original prefix-kernel universal property.

Source: derived here. -/
def originalCochainTailComponentKernelIso :
    tail.X n ≅ kernel (pr.f n) := PreservesKernel.iso (eval C c n) pr

/-- **The original product chart transports the component prefix kernel.**
The exact component of the original prefix map is $\chi_n$ followed by the
original finite product-prefix projection.

Source: derived here. -/
def originalCochainTailProductKernelIso :
    kernel (pr.f n) ≅ kernel (Pi.finitePrefixProjection p (X n)) :=
  kernel.mapIso (pr.f n) (Pi.finitePrefixProjection p (X n)) (χ n) (Iso.refl _) (by
    simp only [Iso.refl_hom, Category.comp_id, countableProductPrefixProjection_f])

local instance originalCochainTailCoordinateProduct :
    HasProduct (fun i : {i : ℕ // p ≤ i} => X n i.val) :=
  Pi.originalProductTailCoordinatesHasProduct (X n) p

/-- **The actual original tail-term coordinate isomorphism.** Compose native
evaluation-kernel preservation, the original product-prefix square, and the
earned native kernel-to-absolute-product coordinate comparison.

Source: derived here. -/
def originalCochainTailTermCoordinateIso :
    tail.X n ≅ ∏ᶜ (fun i : {i : ℕ // p ≤ i} => X n i.val) :=
  originalCochainTailComponentKernelIso K X χ b a hrow p n ≪≫
    originalCochainTailProductKernelIso K X χ b a hrow p n ≪≫
      Pi.originalProductTailCoordinateIso (X n) p

/-- **Original inclusion retains the original full product coordinate.** The
actual component-kernel map is the evaluation comparison; its inverse followed
by original tail inclusion is the native component kernel inclusion.

Source: derived here. -/
@[reassoc]
lemma originalCochainTailComponentKernelIso_inv_inclusion :
    (originalCochainTailComponentKernelIso K X χ b a hrow p n).inv ≫ (kernel.ι pr).f n =
      kernel.ι (pr.f n) :=
  PreservesKernel.iso_inv_ι (eval C c n) pr

/-- **The product-kernel comparison retains the original chart.** Its forward
map followed by the native product-prefix kernel inclusion is the actual
component kernel inclusion followed by the original $\chi_n$.

Source: derived here. -/
@[reassoc]
lemma originalCochainTailProductKernelIso_hom_inclusion :
    (originalCochainTailProductKernelIso K X χ b a hrow p n).hom ≫
        kernel.ι (Pi.finitePrefixProjection p (X n)) =
      kernel.ι (pr.f n) ≫ (χ n).hom :=
  by simp only [originalCochainTailProductKernelIso, kernel.mapIso_hom, kernel.map, kernel.lift_ι]

/-- **The actual tail coordinate retains the original total projection.**
At absolute index $i\ge p$, the computed tail-term chart equals original tail
inclusion followed by the original product chart and original coordinate map.

Source: derived here. -/
@[reassoc]
lemma originalCochainTailTermCoordinateIso_hom_π (i : {i : ℕ // p ≤ i}) :
    (originalCochainTailTermCoordinateIso K X χ b a hrow p n).hom ≫ Pi.π _ i =
      (kernel.ι pr).f n ≫ (χ n).hom ≫ Pi.π (X n) i.val := by
  let e := originalCochainTailComponentKernelIso K X χ b a hrow p n
  have he : e.hom ≫ kernel.ι (pr.f n) = (kernel.ι pr).f n := by
    apply (cancel_epi e.inv).1
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    exact (originalCochainTailComponentKernelIso_inv_inclusion K X χ b a hrow p n).symm
  change e.hom ≫ (originalCochainTailProductKernelIso K X χ b a hrow p n).hom ≫
    (Pi.originalProductTailCoordinateIso (X n) p).hom ≫ Pi.π _ i = _
  calc
    e.hom ≫ (originalCochainTailProductKernelIso K X χ b a hrow p n).hom ≫
        (Pi.originalProductTailCoordinateIso (X n) p).hom ≫ Pi.π _ i =
        e.hom ≫ (originalCochainTailProductKernelIso K X χ b a hrow p n).hom ≫
          kernel.ι (Pi.finitePrefixProjection p (X n)) ≫ Pi.π (X n) i.val := by
      exact congrArg
        (fun f => e.hom ≫ (originalCochainTailProductKernelIso K X χ b a hrow p n).hom ≫ f)
        (Pi.originalProductTailToCoordinates_π (X n) p i)
    _ = e.hom ≫ kernel.ι (pr.f n) ≫ (χ n).hom ≫ Pi.π (X n) i.val := by
      exact congrArg (fun f => e.hom ≫ f)
        (originalCochainTailProductKernelIso_hom_inclusion_assoc K X χ b a hrow p n
          (Pi.π (X n) i.val))
    _ = (kernel.ι pr).f n ≫ (χ n).hom ≫ Pi.π (X n) i.val := by
      rw [← Category.assoc e.hom (kernel.ι (pr.f n)) ((χ n).hom ≫ Pi.π (X n) i.val), he]

end HomologicalComplex
