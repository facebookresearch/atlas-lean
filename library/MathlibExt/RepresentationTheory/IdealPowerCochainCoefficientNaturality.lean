/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.IdealPowerCochainMultiplication

/-!
# Algebra coefficient naturality of filtered cochain multiplication

An equivariant algebra map carrying `I` into `J` gives maps on all ideal-power
cochain complexes and their quotient coefficient complexes. These maps commute
with the cup pairing after coefficient multiplication, with the
filtration embeddings, and with the quotient projections.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace groupCohomology.IdealPowerFiltration

open CategoryTheory MonoidalCategory
open Representation.StableIdealPowerProducts
open scoped TensorProduct

variable (k : Type u) [CommRing k] {R : Type u} [CommRing R] [Algebra k R]
  (G : Type u) [Group G] (α : G →* (R ≃ₐ[k] R)) (I : Ideal R)
  (hI : ∀ g : G, ∀ ⦃x : R⦄, x ∈ I → α g x ∈ I)
  {S : Type u} [CommRing S] [Algebra k S] (β : G →* (S ≃ₐ[k] S)) (J : Ideal S)
  (hJ : ∀ g : G, ∀ ⦃x : S⦄, x ∈ J → β g x ∈ J)
  (f : R →ₐ[k] S) (hIJ : Ideal.map f.toRingHom I ≤ J)
  (hf : ∀ g : G, ∀ x : R, f (α g x) = β g (f x))

/-- The equivariant algebra coefficient map. -/
def algebraMapRep : algebraCoefficient k G α ⟶ algebraCoefficient k G β :=
  Rep.ofHom
    { toLinearMap := f.toLinearMap
      isIntertwining' g := by
        apply LinearMap.ext
        intro x
        exact hf g x }

/-- The coefficient map on an ideal power. -/
abbrev powerCoefficientMap (a : ℕ) :
    powerCoefficient k α I hI a ⟶ powerCoefficient k β J hJ a :=
  Rep.ofHom (powerMapIntertwining k α I hI β J hJ f hIJ hf a)

/-- The map on ideal-power cochain complexes induced by the algebra coefficient map. -/
def cochainCoefficientMap (a : ℕ) :
    powerCochains k G α I hI a ⟶ powerCochains k G β J hJ a :=
  (cochainsFunctor k G).map (powerCoefficientMap k G α I hI β J hJ f hIJ hf a)

/-- The induced map on quotient-coefficient cochain complexes. -/
def cochainGradedMap (a : ℕ) :
    gradedCochains k G α I hI a ⟶ gradedCochains k G β J hJ a :=
  (cochainsFunctor k G).map (gradedCoefficientMap k G α I hI β J hJ f hIJ hf a)

/-- The coefficient map commutes with the ideal-power embeddings into the algebra. -/
theorem coefficientMap_embedding (a : ℕ) :
    powerCoefficientMap k G α I hI β J hJ f hIJ hf a ≫ coefficientEmbedding k G β J hJ a =
      coefficientEmbedding k G α I hI a ≫ algebraMapRep k G α β f hf := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  rfl

/-- The coefficient maps preserve the multiplication of ideal powers. -/
theorem coefficientMap_product (a b : ℕ) :
    powerMultiplication k G α I hI a b ≫
        powerCoefficientMap k G α I hI β J hJ f hIJ hf (a + b) =
      (powerCoefficientMap k G α I hI β J hJ f hIJ hf a ⊗ₘ
        powerCoefficientMap k G α I hI β J hJ f hIJ hf b) ≫
        powerMultiplication k G β J hJ a b := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply TensorProduct.ext
  intro x y
  apply Subtype.ext
  simp only [powerProduct_tmul_val, powerMap_val]
  exact f.map_mul (x : R) (y : R)

/-- The algebra coefficient maps preserve the filtered cochain cup pairing. -/
theorem cochainCoefficientMap_pairing (a b p q : ℕ) :
    (powerPairing k G α I hI a b).pair p q ≫
        (cochainCoefficientMap k G α I hI β J hJ f hIJ hf (a + b)).f (p + q) =
      ((cochainCoefficientMap k G α I hI β J hJ f hIJ hf a).f p ⊗ₘ
        (cochainCoefficientMap k G α I hI β J hJ f hIJ hf b).f q) ≫
        (powerPairing k G β J hJ a b).pair p q := by
  simpa only [powerPairing, cochainCoefficientMap] using
    contractedCochainPairing_naturality k G (powerMultiplication k G α I hI a b)
      (powerMultiplication k G β J hJ a b)
      (powerCoefficientMap k G α I hI β J hJ f hIJ hf a)
      (powerCoefficientMap k G α I hI β J hJ f hIJ hf b)
      (powerCoefficientMap k G α I hI β J hJ f hIJ hf (a + b))
      (coefficientMap_product k G α I hI β J hJ f hIJ hf a b) p q

/-- The ideal-power quotient projections commute with coefficient maps. -/
theorem coefficientMap_projection (a : ℕ) :
    powerCoefficientMap k G α I hI β J hJ f hIJ hf a ≫ coefficientProjection k G β J hJ a =
      coefficientProjection k G α I hI a ≫ gradedCoefficientMap k G α I hI β J hJ f hIJ hf a := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  rfl

/-- The cochain quotient projections commute with coefficient maps. -/
theorem cochainCoefficientMap_projection (a : ℕ) :
    cochainCoefficientMap k G α I hI β J hJ f hIJ hf a ≫ cochainProjection k G β J hJ a =
      cochainProjection k G α I hI a ≫ cochainGradedMap k G α I hI β J hJ f hIJ hf a := by
  rw [cochainCoefficientMap, cochainProjection, cochainGradedMap,
    ← (cochainsFunctor k G).map_comp, ← (cochainsFunctor k G).map_comp,
    coefficientMap_projection]

/-- The algebra coefficient maps commute with restrictions of the ideal-power degree. -/
theorem coefficientMap_restriction {a b : ℕ} (h : a ≤ b) :
    powerCoefficientMap k G α I hI β J hJ f hIJ hf b ≫ coefficientRestriction k G β J hJ h =
      coefficientRestriction k G α I hI h ≫
        powerCoefficientMap k G α I hI β J hJ f hIJ hf a := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  rfl

/-- The algebra coefficient cochain maps commute with every ideal-degree restriction. -/
theorem cochainCoefficientMap_restriction {a b : ℕ} (h : a ≤ b) :
    cochainCoefficientMap k G α I hI β J hJ f hIJ hf b ≫ cochainRestriction k G β J hJ h =
      cochainRestriction k G α I hI h ≫
        cochainCoefficientMap k G α I hI β J hJ f hIJ hf a := by
  rw [cochainCoefficientMap, cochainRestriction,
    ← (cochainsFunctor k G).map_comp, ← (cochainsFunctor k G).map_comp,
    coefficientMap_restriction]

/-- An equivariant algebra coefficient map is a natural transformation of the original
 decreasing cochain filtrations. -/
def filtrationCoefficientNatTrans :
    filtrationFunctor k G α I hI ⟶ filtrationFunctor k G β J hJ where
  app a := cochainCoefficientMap k G α I hI β J hJ f hIJ hf a
  naturality a b h :=
    (cochainCoefficientMap_restriction k G α I hI β J hJ f hIJ hf h.le).symm

end groupCohomology.IdealPowerFiltration
