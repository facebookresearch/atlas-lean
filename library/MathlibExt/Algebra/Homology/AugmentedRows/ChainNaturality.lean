/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.AugmentedRows.SignedChainIso
public import MathlibExt.Algebra.Homology.AugmentedRows.DegreeNaturality

/-!
# Naturality of the signed cofiber chain isomorphism

A compatible augmentation square gives the original and augmented
total maps and the cofiber map. The signed chain isomorphism commutes
with these maps in both directions. The target-row chain inclusion is
natural in the same square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂.NatRowAugmentation

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {P Q : ChainComplex (ChainComplex C ℤ) ℕ}
  {A B : ChainComplex C ℤ}
  {ε : P.X 0 ⟶ A} {δ : Q.X 0 ⟶ B}
  {hε : P.d 1 0 ≫ ε = 0} {hδ : Q.d 1 0 ≫ δ = 0}
  [(originalBicomplex P).HasTotal (ComplexShape.down ℤ)]
  [(originalBicomplex Q).HasTotal (ComplexShape.down ℤ)]
  [∀ n : ℤ, HasBinaryBiproduct ((originalTotal P).X (n - 1)) (A.X n)]
  [∀ n : ℤ, HasBinaryBiproduct ((originalTotal Q).X (n - 1)) (B.X n)]

/-- The forward signed chain isomorphism is natural under a compatible square. -/
@[reassoc]
theorem chainIso_hom_naturality (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) :
    augmentedTotalMap (hε := hε) (hδ := hδ) u v w ≫ (chainIso Q B δ hδ).hom =
      (chainIso P A ε hε).hom ≫ cofiberMap (hε := hε) (hδ := hδ) u v w := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f, chainIso_hom_f]
  exact augmentedTotalMap_toCofiber u v w n

/-- The inverse signed chain isomorphism is natural under the same square. -/
@[reassoc]
theorem chainIso_inv_naturality (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) :
    cofiberMap (hε := hε) (hδ := hδ) u v w ≫ (chainIso Q B δ hδ).inv =
      (chainIso P A ε hε).inv ≫ augmentedTotalMap (hε := hε) (hδ := hδ) u v w := by
  apply (cancel_epi (chainIso P A ε hε).hom).1
  rw [← chainIso_hom_naturality_assoc]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

/-- Compatible squares map the target subcomplex inclusions naturally. -/
@[reassoc]
theorem targetInclusionChainMap_naturality (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) :
    v ≫ targetInclusionChainMap Q B δ hδ =
      targetInclusionChainMap P A ε hε ≫
        augmentedTotalMap (hε := hε) (hδ := hδ) u v w := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f, targetInclusionChainMap_f]
  exact targetInclusion_naturality u v w n

/-- The cofiber square is the conjugate of the augmented-total square. -/
theorem cofiberMap_eq_chainIso_conjugate (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) :
    cofiberMap (hε := hε) (hδ := hδ) u v w =
      (chainIso P A ε hε).inv ≫
        augmentedTotalMap (hε := hε) (hδ := hδ) u v w ≫ (chainIso Q B δ hδ).hom := by
  rw [chainIso_hom_naturality, Iso.inv_hom_id_assoc]

/-- The augmented-total square is the conjugate of the cofiber square. -/
theorem augmentedTotalMap_eq_chainIso_conjugate (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) :
    augmentedTotalMap (hε := hε) (hδ := hδ) u v w =
      (chainIso P A ε hε).hom ≫
        cofiberMap (hε := hε) (hδ := hδ) u v w ≫ (chainIso Q B δ hδ).inv := by
  rw [← Category.assoc, ← chainIso_hom_naturality, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end HomologicalComplex₂.NatRowAugmentation
