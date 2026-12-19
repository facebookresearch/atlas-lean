/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.IdealPowerCochainMultiplication
public import MathlibExt.RepresentationTheory.CochainCupGroupNaturality

/-!
# Group pullback of filtered ideal-power cochains

A group homomorphism `φ : H → G` and an algebra coefficient map intertwining
`α ∘ φ` with `β` give the cochain pullback maps on ideal powers and on
their quotients. The power maps preserve coefficient multiplication through the
restriction tensor comparison, and hence preserve the filtered cochain
pairing in every pair of degrees.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace groupCohomology.IdealPowerFiltration

open CategoryTheory MonoidalCategory
open Representation.StableIdealPowerProducts
open scoped TensorProduct

variable (k : Type u) [CommRing k]
  {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  (G H : Type u) [Group G] [Group H]
  (α : G →* (R ≃ₐ[k] R)) (β : H →* (S ≃ₐ[k] S))
  (I : Ideal R) (J : Ideal S)
  (hI : ∀ g : G, ∀ ⦃x : R⦄, x ∈ I → α g x ∈ I)
  (hJ : ∀ h : H, ∀ ⦃x : S⦄, x ∈ J → β h x ∈ J)
  (f : R →ₐ[k] S) (hIJ : Ideal.map f.toRingHom I ≤ J) (φ : H →* G)
  (hf : ∀ h : H, ∀ x : R, f (α (φ h) x) = β h (f x))

/-- The ideal-power algebra map as a coefficient morphism after group restriction. -/
def powerGroupMap (a : ℕ) :
    Rep.res φ (powerCoefficient k α I hI a) ⟶ powerCoefficient k β J hJ a :=
  Rep.ofHom
    { toLinearMap := powerMap k f I J hIJ a
      isIntertwining' h := by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change f (α (φ h) (x : R)) = β h (f (x : R))
        exact hf h (x : R) }

/-- The filtered cochain pullback with the algebra coefficient map. -/
def powerGroupCochainsMap (a : ℕ) :
    powerCochains k G α I hI a ⟶ powerCochains k H β J hJ a :=
  cochainsMap φ (powerGroupMap k G H α β I J hI hJ f hIJ φ hf a)

/-- The quotient-coefficient cochain pullback with the algebra coefficient map. -/
def gradedGroupCochainsMap (a : ℕ) :
    gradedCochains k G α I hI a ⟶ gradedCochains k H β J hJ a :=
  cochainsMap φ (Rep.ofHom (gradedMapIntertwining k α β I J hI hJ f hIJ φ hf a))

/-- The restricted coefficient multiplication square uses the public tensor comparison
 and the algebra multiplication map. -/
theorem powerGroupMap_product (a b : ℕ) :
    (Rep.resFunctor φ).map (powerMultiplication k G α I hI a b) ≫
        powerGroupMap k G H α β I J hI hJ f hIJ φ hf (a + b) =
      ((Rep.resTensorIso φ (powerCoefficient k α I hI a)
          (powerCoefficient k α I hI b)).inv ≫
        (powerGroupMap k G H α β I J hI hJ f hIJ φ hf a ⊗ₘ
          powerGroupMap k G H α β I J hI hJ f hIJ φ hf b)) ≫
        powerMultiplication k H β J hJ a b := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply TensorProduct.ext
  intro x y
  apply Subtype.ext
  simp only [powerProduct_tmul_val, powerMap_val]
  exact f.map_mul (x : R) (y : R)

/-- Group pullback and algebra coefficient transport preserve the filtered cochain pairing. -/
theorem powerGroupCochainsMap_pairing (a b p q : ℕ) :
    (powerPairing k G α I hI a b).pair p q ≫
        (powerGroupCochainsMap k G H α β I J hI hJ f hIJ φ hf (a + b)).f (p + q) =
      ((powerGroupCochainsMap k G H α β I J hI hJ f hIJ φ hf a).f p ⊗ₘ
        (powerGroupCochainsMap k G H α β I J hI hJ f hIJ φ hf b).f q) ≫
        (powerPairing k H β J hJ a b).pair p q := by
  simpa only [powerPairing, powerGroupCochainsMap] using
    contractedCochainPairing_naturality_of_hom k φ
      (powerMultiplication k G α I hI a b) (powerMultiplication k H β J hJ a b)
      (powerGroupMap k G H α β I J hI hJ f hIJ φ hf a)
      (powerGroupMap k G H α β I J hI hJ f hIJ φ hf b)
      (powerGroupMap k G H α β I J hI hJ f hIJ φ hf (a + b))
      (powerGroupMap_product k G H α β I J hI hJ f hIJ φ hf a b) p q

/-- The filtered and quotient cochain pullbacks commute with quotient projection. -/
theorem powerGroupCochainsMap_projection (a : ℕ) :
    powerGroupCochainsMap k G H α β I J hI hJ f hIJ φ hf a ≫
        cochainProjection k H β J hJ a =
      cochainProjection k G α I hI a ≫
        gradedGroupCochainsMap k G H α β I J hI hJ f hIJ φ hf a := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

end groupCohomology.IdealPowerFiltration
