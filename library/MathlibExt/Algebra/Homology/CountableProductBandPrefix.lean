/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CountableProductBandQuotient
public import MathlibExt.Algebra.Homology.CountableProductPrefixCoherence

/-!
# The original zero-based band and its product prefix

The zero-based band has the same finite coordinates as the prefix,
indexed by the subtype of `Fin N` whose entries are at least zero.
The original epimorphic band projection proves compatibility with
the original differentials. Native product coordinates retain the
upper-cutoff maps as well.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.Limits.Pi

variable {C : Type u} [Category.{v} C] (X : ℕ → C) (N : ℕ)
    [HasProduct (fun k : finiteBandIndex 0 N => X k.1.val)]
    [HasProduct (fun k : Fin N => X k.val)]

/-- Reindex the actual zero-based finite product by its original `Fin N` coordinate. -/
def finiteBandZeroPrefixIso :
    (∏ᶜ fun k : finiteBandIndex 0 N => X k.1.val) ≅ ∏ᶜ (fun k : Fin N => X k.val) where
  hom := Pi.lift (fun k => Pi.π _ ⟨k, Nat.zero_le k.val⟩)
  inv := Pi.lift (fun k => Pi.π _ k.1)
  hom_inv_id := by
    apply Pi.hom_ext
    intro k
    simp only [Category.assoc, Pi.lift_comp_π, Category.id_comp]
  inv_hom_id := by
    apply Pi.hom_ext
    intro k
    simp only [Category.assoc, Pi.lift_comp_π, Category.id_comp]

/-- The native product comparison retains each original coordinate. -/
@[reassoc (attr := simp)]
theorem finiteBandZeroPrefixIso_hom_π (k : Fin N) :
    (finiteBandZeroPrefixIso X N).hom ≫ Pi.π (fun k : Fin N => X k.val) k =
      Pi.π (fun k : finiteBandIndex 0 N => X k.1.val) ⟨k, Nat.zero_le k.val⟩ :=
  Pi.lift_comp_π _ _

end CategoryTheory.Limits.Pi

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
    {I : Type w} {c : ComplexShape I}
    (K : HomologicalComplex C c) (X : I → ℕ → C)
    [∀ i, HasProduct (X i)] (χ : ∀ i, K.X i ≅ ∏ᶜ X i)
    (b : ∀ i j n, X i n ⟶ X j n)
    (a : ∀ i j n, (k : Fin n) → X i k.val ⟶ X j n)
    (hrow : ∀ i j n, K.d i j ≫ (χ j).hom ≫ Pi.π (X j) n =
      (χ i).hom ≫ (Pi.π (X i) n ≫ b i j n +
        ∑ k : Fin n, Pi.π (X i) k.val ≫ a i j n k))

/-- Original zero-based band projection agrees with the original prefix projection. -/
theorem zeroBandProjectionComponent_prefix (N : ℕ) (i : I) :
    countableProductBandProjectionComponent K X χ 0 N i ≫
        (Pi.finiteBandZeroPrefixIso (X i) N).hom = productPrefixProjection K X χ N i := by
  apply Pi.hom_ext
  intro k
  simp only [Category.assoc, Pi.finiteBandZeroPrefixIso_hom_π,
    countableProductBandProjectionComponent_π, productPrefixProjection,
    Pi.finitePrefixProjection, Pi.map'_comp_π, Category.comp_id]

/-- The original tail-zero projection gives the same original prefix chain-map component. -/
theorem countableProductZeroBandPrefix_projectionComponent (N : ℕ) (i : I) :
    (countableProductBandProjection K X χ b a hrow 0 N).f i ≫
        (Pi.finiteBandZeroPrefixIso (X i) N).hom =
      (kernel.ι (countableProductPrefixProjection K X χ b a hrow 0) ≫
        countableProductPrefixProjection K X χ b a hrow N).f i := by
  simpa only [countableProductBandProjection_f, HomologicalComplex.comp_f, Category.assoc,
    countableProductPrefixProjection_f, productPrefixProjection] using
      congrArg (fun t => (kernel.ι
        (countableProductPrefixProjection K X χ b a hrow 0)).f i ≫ t)
        (zeroBandProjectionComponent_prefix K X χ N i)

/-- The actual epimorphic band projection earns the differential comparison. -/
theorem countableProductZeroBandPrefixComponent_comm (N : ℕ) (i j : I) :
    (Pi.finiteBandZeroPrefixIso (X i) N).hom ≫
        (countableProductPrefix K X χ b a hrow N).d i j =
      (countableProductBand K X χ b a hrow 0 N).d i j ≫
        (Pi.finiteBandZeroPrefixIso (X j) N).hom := by
  let δ := countableProductBandProjection K X χ b a hrow 0 N
  let g := kernel.ι (countableProductPrefixProjection K X χ b a hrow 0) ≫
    countableProductPrefixProjection K X χ b a hrow N
  have h (k : I) : δ.f k ≫ (Pi.finiteBandZeroPrefixIso (X k) N).hom = g.f k :=
    countableProductZeroBandPrefix_projectionComponent K X χ b a hrow N k
  haveI : Epi (δ.f i) := by infer_instance
  apply (cancel_epi (δ.f i)).mp
  calc
    _ = (δ.f i ≫ (Pi.finiteBandZeroPrefixIso (X i) N).hom) ≫
        (countableProductPrefix K X χ b a hrow N).d i j := (Category.assoc _ _ _).symm
    _ = g.f i ≫ (countableProductPrefix K X χ b a hrow N).d i j := by rw [h i]
    _ = (kernel (countableProductPrefixProjection K X χ b a hrow 0)).d i j ≫ g.f j :=
      g.comm i j
    _ = (kernel (countableProductPrefixProjection K X χ b a hrow 0)).d i j ≫
        (δ.f j ≫ (Pi.finiteBandZeroPrefixIso (X j) N).hom) := by rw [h j]
    _ = ((kernel (countableProductPrefixProjection K X χ b a hrow 0)).d i j ≫ δ.f j) ≫
        (Pi.finiteBandZeroPrefixIso (X j) N).hom := (Category.assoc _ _ _).symm
    _ = (δ.f i ≫ (countableProductBand K X χ b a hrow 0 N).d i j) ≫
        (Pi.finiteBandZeroPrefixIso (X j) N).hom := by rw [δ.comm i j]
    _ = _ := Category.assoc _ _ _

/-- The same original zero-based band is canonically its computed prefix complex. -/
def countableProductZeroBandPrefixIso (N : ℕ) :
    countableProductBand K X χ b a hrow 0 N ≅ countableProductPrefix K X χ b a hrow N :=
  HomologicalComplex.Hom.isoOfComponents (fun i => Pi.finiteBandZeroPrefixIso (X i) N)
    (fun i j _ => countableProductZeroBandPrefixComponent_comm K X χ b a hrow N i j)

/-- The complex comparison retains the original tail-zero projection. -/
@[reassoc]
theorem countableProductZeroBandPrefixIso_projection (N : ℕ) :
    countableProductBandProjection K X χ b a hrow 0 N ≫
        (countableProductZeroBandPrefixIso K X χ b a hrow N).hom =
      kernel.ι (countableProductPrefixProjection K X χ b a hrow 0) ≫
        countableProductPrefixProjection K X χ b a hrow N := by
  apply HomologicalComplex.hom_ext
  intro i
  exact countableProductZeroBandPrefix_projectionComponent K X χ b a hrow N i

/-- Native original product coordinates earn the actual upper-cutoff comparison square. -/
@[reassoc]
theorem countableProductZeroBandPrefixIso_restriction (M N : ℕ) (hMN : M ≤ N) :
    countableProductBandRestriction K X χ b a hrow 0 M N hMN ≫
        (countableProductZeroBandPrefixIso K X χ b a hrow M).hom =
      (countableProductZeroBandPrefixIso K X χ b a hrow N).hom ≫
        countableProductPrefixRestriction K X χ b a hrow M N hMN := by
  apply HomologicalComplex.hom_ext
  intro i
  apply Pi.hom_ext
  intro k
  change productBandRestrictionComponent X 0 M N hMN i ≫
      (Pi.finiteBandZeroPrefixIso (X i) M).hom ≫ Pi.π (fun k : Fin M => X i k.val) k =
    (Pi.finiteBandZeroPrefixIso (X i) N).hom ≫ productPrefixRestrictionComponent X M N hMN i ≫
      Pi.π (fun k : Fin M => X i k.val) k
  simp only [Category.assoc, Pi.finiteBandZeroPrefixIso_hom_π,
    productBandRestrictionComponent, Pi.finiteBandRestriction_π,
    productPrefixRestrictionComponent_π]

end HomologicalComplex
