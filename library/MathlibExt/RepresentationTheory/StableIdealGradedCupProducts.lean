/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.StableIdealPowerQuotientRows
public import MathlibExt.RepresentationTheory.StableIdealGradedScalarBounds
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CupProductNaturality

/-!
# Cup products with ideal-power quotient coefficients

For a group action preserving `I`, multiplication of the ideal-power quotients
contracts the cup product to
`H^p(G,I^a/I^(a+1)) ⊗ H^q(G,I^b/I^(b+1)) → H^(p+q)(G,I^(a+b)/I^(a+b+1))`.
Equivariant algebra maps preserve this product. A nilpotence bound makes it zero
when the output ideal degree reaches the bound.

The coefficient ring, algebra and group share the universe of the cup-product
interface used here. The underlying ideal-power and coefficient-map constructions
retain independent carrier universes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace Representation.StableIdealPowerProducts

open CategoryTheory MonoidalCategory

variable (k : Type u) [CommRing k] {R : Type u} [CommRing R] [Algebra k R]
  (G : Type u) [Group G] (α : G →* (R ≃ₐ[k] R)) (I : Ideal R)
  (hI : ∀ g : G, ∀ ⦃x : R⦄, x ∈ I → α g x ∈ I)

/-- The cup product contracted by multiplication of ideal-power quotient coefficients. -/
def gradedCup (a b p q : ℕ) :
    groupCohomology (gradedCoefficient k α I hI a) p ⊗
        groupCohomology (gradedCoefficient k α I hI b) q ⟶
      groupCohomology (gradedCoefficient k α I hI (a + b)) (p + q) :=
  groupCohomology.cup G k (gradedCoefficient k α I hI a)
      (gradedCoefficient k α I hI b) p q ≫
    (groupCohomology.functor k G (p + q)).map
      (Rep.ofHom (gradedProductIntertwining α I hI a b))

variable {S : Type u} [CommRing S] [Algebra k S]
  (β : G →* (S ≃ₐ[k] S)) (J : Ideal S)
  (hJ : ∀ g : G, ∀ ⦃x : S⦄, x ∈ J → β g x ∈ J)
  (f : R →ₐ[k] S) (hIJ : Ideal.map f.toRingHom I ≤ J)
  (hf : ∀ g : G, ∀ x : R, f (α g x) = β g (f x))

/-- The representation morphism on quotient coefficients induced by the equivariant algebra map. -/
abbrev gradedCoefficientMap (n : ℕ) :
    gradedCoefficient k α I hI n ⟶ gradedCoefficient k β J hJ n :=
  Rep.ofHom (gradedMapIntertwining k α β I J hI hJ f hIJ (MonoidHom.id G) hf n)

/-- Equivariant algebra coefficient maps preserve the contracted ideal-power cup product. -/
theorem gradedCup_naturality (a b p q : ℕ) :
    gradedCup k G α I hI a b p q ≫
        (groupCohomology.functor k G (p + q)).map
          (gradedCoefficientMap k G α I hI β J hJ f hIJ hf (a + b)) =
      ((groupCohomology.functor k G p).map
          (gradedCoefficientMap k G α I hI β J hJ f hIJ hf a) ⊗ₘ
        (groupCohomology.functor k G q).map
          (gradedCoefficientMap k G α I hI β J hJ f hIJ hf b)) ≫
        gradedCup k G β J hJ a b p q := by
  let A := gradedCoefficient k α I hI a
  let B := gradedCoefficient k α I hI b
  let A' := gradedCoefficient k β J hJ a
  let B' := gradedCoefficient k β J hJ b
  let Fa := gradedCoefficientMap k G α I hI β J hJ f hIJ hf a
  let Fb := gradedCoefficientMap k G α I hI β J hJ f hIJ hf b
  let Fo := gradedCoefficientMap k G α I hI β J hJ f hIJ hf (a + b)
  let μI : A ⊗ B ⟶ gradedCoefficient k α I hI (a + b) :=
    Rep.ofHom (gradedProductIntertwining α I hI a b)
  let μJ : A' ⊗ B' ⟶ gradedCoefficient k β J hJ (a + b) :=
    Rep.ofHom (gradedProductIntertwining β J hJ a b)
  let F := groupCohomology.functor k G (p + q)
  have hm : μI ≫ Fo = (Fa ⊗ₘ Fb) ≫ μJ := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    exact gradedMap_product k f I J hIJ a b
  change (groupCohomology.cup G k A B p q ≫ F.map μI) ≫ F.map Fo =
    ((groupCohomology.functor k G p).map Fa ⊗ₘ
      (groupCohomology.functor k G q).map Fb) ≫
      (groupCohomology.cup G k A' B' p q ≫ F.map μJ)
  calc
    (groupCohomology.cup G k A B p q ≫ F.map μI) ≫ F.map Fo =
        groupCohomology.cup G k A B p q ≫ F.map (μI ≫ Fo) := by
          rw [F.map_comp, Category.assoc]
    _ = groupCohomology.cup G k A B p q ≫ F.map ((Fa ⊗ₘ Fb) ≫ μJ) := by rw [hm]
    _ = (groupCohomology.cup G k A B p q ≫ F.map (Fa ⊗ₘ Fb)) ≫ F.map μJ := by
      rw [F.map_comp, Category.assoc]
    _ = (((groupCohomology.functor k G p).map Fa ⊗ₘ
          (groupCohomology.functor k G q).map Fb) ≫
          groupCohomology.cup G k A' B' p q) ≫ F.map μJ :=
      congrArg (fun h => h ≫ F.map μJ) (groupCohomology.cup_naturality Fa Fb p q)
    _ = _ := by rw [Category.assoc]

/-- A cup product with output ideal degree at least a nilpotence bound is zero. -/
theorem gradedCup_zero_of_power_zero {N a b : ℕ}
    (hN : I ^ N = ⊥) (hab : N ≤ a + b) (p q : ℕ) :
    gradedCup k G α I hI a b p q = 0 := by
  have hm : (Rep.ofHom (gradedProductIntertwining α I hI a b) :
      gradedCoefficient k α I hI a ⊗ gradedCoefficient k α I hI b ⟶
        gradedCoefficient k α I hI (a + b)) = 0 := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    exact gradedProduct_zero_of_power_zero k I hN hab
  simp only [gradedCup, hm, Functor.map_zero, Limits.comp_zero]

end Representation.StableIdealPowerProducts
