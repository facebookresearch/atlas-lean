/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.StableIdealGradedCupProducts
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence

/-!
# Connecting maps of ideal-power quotient coefficients

The short exact quotient row of a stable ideal gives a connecting map from
`H^p(G,I^n/I^(n+1))` to `H^(p+1)(G,I^(n+1))`. The first coefficient in the quotient
row is identified with the next ideal power by its canonical submodule
equivalence. Equivariant algebra coefficient maps commute with these connecting
maps, through the morphism of quotient rows.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace Representation.StableIdealPowerProducts

open CategoryTheory

variable (k : Type u) [CommRing k] {R : Type u} [CommRing R] [Algebra k R]
  (G : Type u) [Group G] (α : G →* (R ≃ₐ[k] R)) (I : Ideal R)
  (hI : ∀ g : G, ∀ ⦃x : R⦄, x ∈ I → α g x ∈ I)

/-- The connecting map of the ideal-power quotient row, with target the next ideal power. -/
abbrev gradedBoundary (n p : ℕ) :
    groupCohomology (gradedCoefficient k α I hI n) p ⟶
      groupCohomology (powerCoefficient k α I hI (n + 1)) (p + 1) :=
  groupCohomology.δ (powerQuotientRow_shortExact k α I hI n) p (p + 1) rfl ≫
    (groupCohomology.functor k G (p + 1)).map (nextPowerIso k α I hI n).hom

variable {S : Type u} [CommRing S] [Algebra k S]
  (β : G →* (S ≃ₐ[k] S)) (J : Ideal S)
  (hJ : ∀ g : G, ∀ ⦃x : S⦄, x ∈ J → β g x ∈ J)
  (f : R →ₐ[k] S) (hIJ : Ideal.map f.toRingHom I ≤ J)
  (hf : ∀ g : G, ∀ x : R, f (α g x) = β g (f x))

/-- Algebra coefficient maps preserve the connecting maps between successive ideal powers. -/
theorem gradedBoundary_naturality (n p : ℕ) :
    gradedBoundary k G α I hI n p ≫
        (groupCohomology.functor k G (p + 1)).map
          (Rep.ofHom (powerMapIntertwining k α I hI β J hJ f hIJ hf (n + 1))) =
      (groupCohomology.functor k G p).map
          (gradedCoefficientMap k G α I hI β J hJ f hIJ hf n) ≫
        gradedBoundary k G β J hJ n p := by
  let T := powerQuotientRowMap k α I hI β J hJ f hIJ hf n
  let eI := (nextPowerIso k α I hI n).hom
  let eJ := (nextPowerIso k β J hJ n).hom
  let Pf := Rep.ofHom (powerMapIntertwining k α I hI β J hJ f hIJ hf (n + 1))
  let F := groupCohomology.functor k G (p + 1)
  let δI := groupCohomology.δ (powerQuotientRow_shortExact k α I hI n) p (p + 1) rfl
  let δJ := groupCohomology.δ (powerQuotientRow_shortExact k β J hJ n) p (p + 1) rfl
  have he : T.τ₁ ≫ eJ = eI ≫ Pf :=
    nextPowerIso_naturality k α I hI β J hJ f hIJ hf n
  have hd : δI ≫ F.map T.τ₁ = (groupCohomology.functor k G p).map T.τ₃ ≫ δJ :=
    groupCohomology.δ_naturality (powerQuotientRow_shortExact k α I hI n)
      (powerQuotientRow_shortExact k β J hJ n) T p (p + 1) rfl
  change (δI ≫ F.map eI) ≫ F.map Pf =
    (groupCohomology.functor k G p).map T.τ₃ ≫ (δJ ≫ F.map eJ)
  calc
    (δI ≫ F.map eI) ≫ F.map Pf = δI ≫ F.map (eI ≫ Pf) := by
      rw [F.map_comp, Category.assoc]
    _ = δI ≫ F.map (T.τ₁ ≫ eJ) := by rw [he]
    _ = (δI ≫ F.map T.τ₁) ≫ F.map eJ := by rw [F.map_comp, Category.assoc]
    _ = ((groupCohomology.functor k G p).map T.τ₃ ≫ δJ) ≫ F.map eJ := by rw [hd]
    _ = _ := by rw [Category.assoc]

end Representation.StableIdealPowerProducts
