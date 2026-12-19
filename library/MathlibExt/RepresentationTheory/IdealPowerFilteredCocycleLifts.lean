/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.IdealPowerCochainFiltration
public import Mathlib.Algebra.Homology.ConcreteCategory

/-!
# cocycle lifts in an ideal-power cochain filtration

An algebra-valued cochain whose values lie in `I^a` has its coefficientwise lift
to the `I^a`-valued cochain complex. If its ambient differential is zero,
the lifted differential is zero because the cochain embedding is monic.
The resulting cocycle is uniquely determined by its image in the ambient
cochain complex.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace groupCohomology.IdealPowerFiltration

open CategoryTheory
open Representation.StableIdealPowerProducts

variable (k : Type u) [CommRing k] {R : Type u} [CommRing R] [Algebra k R]
  (G : Type u) [Group G] (α : G →* (R ≃ₐ[k] R)) (I : Ideal R)
  (hI : ∀ g : G, ∀ ⦃x : R⦄, x ∈ I → α g x ∈ I)

/-- The coefficientwise cochain lift through the ideal-power embedding. -/
def filteredCochainLift (a n : ℕ) (z : (algebraCochains k G α).X n)
    (hz : ∀ g : Fin n → G, z g ∈ I ^ a) : (powerCochains k G α I hI a).X n :=
  fun g => ⟨z g, hz g⟩

/-- The coefficientwise lift maps to the given ambient cochain. -/
@[simp] theorem filteredCochainLift_embedding (a n : ℕ)
    (z : (algebraCochains k G α).X n) (hz : ∀ g : Fin n → G, z g ∈ I ^ a) :
    ((cochainEmbedding k G α I hI a).f n).hom
      (filteredCochainLift k G α I hI a n z hz) = z := by
  funext g
  rfl

/-- A zero ambient differential gives a zero differential of the filtered lift. -/
theorem filteredCochainLift_d_zero (a n : ℕ)
    (z : (algebraCochains k G α).X n) (hz : ∀ g : Fin n → G, z g ∈ I ^ a)
    (hd : ((algebraCochains k G α).d n (n + 1)).hom z = 0) :
    ((powerCochains k G α I hI a).d n (n + 1)).hom
      (filteredCochainLift k G α I hI a n z hz) = 0 := by
  let x := filteredCochainLift k G α I hI a n z hz
  have hm : Mono ((cochainEmbedding k G α I hI a).f (n + 1)) := by
    change Mono ((cochainsMap (MonoidHom.id G) (coefficientEmbedding k G α I hI a)).f
      (n + 1))
    infer_instance
  apply (ModuleCat.mono_iff_injective ((cochainEmbedding k G α I hI a).f (n + 1))).mp hm
  have hc := congrArg
    (fun f : (powerCochains k G α I hI a).X n ⟶ (algebraCochains k G α).X (n + 1) => f.hom x)
    ((cochainEmbedding k G α I hI a).comm n (n + 1))
  change ((algebraCochains k G α).d n (n + 1)).hom
      (((cochainEmbedding k G α I hI a).f n).hom x) =
    ((cochainEmbedding k G α I hI a).f (n + 1)).hom
      (((powerCochains k G α I hI a).d n (n + 1)).hom x) at hc
  rw [filteredCochainLift_embedding, hd] at hc
  simpa only [map_zero] using hc.symm

/-- The filtered cocycle whose cochain maps to the given ambient cocycle. -/
def filteredCocycleLift (a n : ℕ)
    (z : (algebraCochains k G α).X n) (hz : ∀ g : Fin n → G, z g ∈ I ^ a)
    (hd : ((algebraCochains k G α).d n (n + 1)).hom z = 0) :
    (powerCochains k G α I hI a).cycles n :=
  (powerCochains k G α I hI a).cyclesMk
    (filteredCochainLift k G α I hI a n z hz) (n + 1) rfl
    (filteredCochainLift_d_zero k G α I hI a n z hz hd)

/-- The filtered cocycle has the coefficientwise lifted cochain. -/
@[simp] theorem filteredCocycleLift_i (a n : ℕ)
    (z : (algebraCochains k G α).X n) (hz : ∀ g : Fin n → G, z g ∈ I ^ a)
    (hd : ((algebraCochains k G α).d n (n + 1)).hom z = 0) :
    ((powerCochains k G α I hI a).iCycles n).hom
      (filteredCocycleLift k G α I hI a n z hz hd) =
      filteredCochainLift k G α I hI a n z hz :=
  (powerCochains k G α I hI a).i_cyclesMk _ (n + 1) rfl _

/-- A filtered cocycle with the prescribed ambient cochain is the cocycle lift. -/
theorem filteredCocycleLift_unique (a n : ℕ)
    (z : (algebraCochains k G α).X n) (hz : ∀ g : Fin n → G, z g ∈ I ^ a)
    (hd : ((algebraCochains k G α).d n (n + 1)).hom z = 0)
    (y : (powerCochains k G α I hI a).cycles n)
    (hy : ((cochainEmbedding k G α I hI a).f n).hom
      (((powerCochains k G α I hI a).iCycles n).hom y) = z) :
    y = filteredCocycleLift k G α I hI a n z hz hd := by
  apply (ModuleCat.mono_iff_injective ((powerCochains k G α I hI a).iCycles n)).mp
    (inferInstance : Mono ((powerCochains k G α I hI a).iCycles n))
  have hm : Mono ((cochainEmbedding k G α I hI a).f n) := by
    change Mono ((cochainsMap (MonoidHom.id G) (coefficientEmbedding k G α I hI a)).f n)
    infer_instance
  apply (ModuleCat.mono_iff_injective ((cochainEmbedding k G α I hI a).f n)).mp hm
  rw [hy, filteredCocycleLift_i, filteredCochainLift_embedding]

end groupCohomology.IdealPowerFiltration
