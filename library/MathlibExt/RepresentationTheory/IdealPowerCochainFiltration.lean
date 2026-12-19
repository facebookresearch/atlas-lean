/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.StableIdealGradedCupProducts
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Ideal-power filtrations of coefficient cochains

Let `G` act on the commutative `k`-algebra `R` by algebra automorphisms and preserve
an ideal `I`. The complexes `C^*(G,I^a)` embed in `C^*(G,R)`. Their restriction maps
for `a ≤ b` give the decreasing filtration `C^*(G,I^b) → C^*(G,I^a)`, represented
as subobjects and as a functor from the opposite order of `ℕ`.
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

/-- The algebra with its given coefficient action. -/
abbrev algebraCoefficient : Rep k G := Rep.of (algebraAction α)

/-- The coefficient cochain complex with values in an ideal power. -/
abbrev powerCochains (a : ℕ) : CochainComplex (ModuleCat k) ℕ :=
  inhomogeneousCochains (powerCoefficient k α I hI a)

/-- The ambient algebra-valued cochain complex. -/
abbrev algebraCochains : CochainComplex (ModuleCat k) ℕ :=
  inhomogeneousCochains (algebraCoefficient k G α)

/-- The ideal-power coefficient inclusion into the algebra coefficient. -/
def coefficientEmbedding (a : ℕ) : powerCoefficient k α I hI a ⟶ algebraCoefficient k G α :=
  Rep.ofHom
    { toLinearMap := (powerSubmodule k I a).subtype
      isIntertwining' g := by
        apply LinearMap.ext
        intro x
        rfl }

/-- The ideal-power inclusion is monic because its underlying map is a subtype inclusion. -/
instance coefficientEmbedding_mono (a : ℕ) : Mono (coefficientEmbedding k G α I hI a) :=
  (Rep.mono_iff_injective _).mpr (powerSubmodule k I a).subtype_injective

/-- The coefficient inclusion of a finer ideal power into a coarser one. -/
def coefficientRestriction {a b : ℕ} (h : a ≤ b) :
    powerCoefficient k α I hI b ⟶ powerCoefficient k α I hI a :=
  Rep.ofHom
    { toLinearMap := Submodule.inclusion
        (show powerSubmodule k I b ≤ powerSubmodule k I a from Ideal.pow_le_pow_right h)
      isIntertwining' g := by
        apply LinearMap.ext
        intro x
        rfl }

/-- A reflexive ideal-degree restriction is the identity coefficient map. -/
@[simp] theorem coefficientRestriction_refl (a : ℕ) :
    coefficientRestriction k G α I hI (le_refl a) = 𝟙 _ := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  rfl

/-- Coefficient restrictions compose in the order of ideal inclusions. -/
theorem coefficientRestriction_comp {a b c : ℕ} (h : a ≤ b) (h' : b ≤ c) :
    coefficientRestriction k G α I hI h' ≫ coefficientRestriction k G α I hI h =
      coefficientRestriction k G α I hI (h.trans h') := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  rfl

/-- Restricting the coefficient ideal power does not change its embedding into the algebra. -/
theorem coefficientEmbedding_square {a b : ℕ} (h : a ≤ b) :
    coefficientRestriction k G α I hI h ≫ coefficientEmbedding k G α I hI a =
      coefficientEmbedding k G α I hI b := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  rfl

/-- The cochain map induced by the ideal-power coefficient inclusion. -/
def cochainEmbedding (a : ℕ) : powerCochains k G α I hI a ⟶ algebraCochains k G α :=
  (cochainsFunctor k G).map (coefficientEmbedding k G α I hI a)

/-- The cochain inclusion is monic degree by degree. -/
instance cochainEmbedding_mono (a : ℕ) : Mono (cochainEmbedding k G α I hI a) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  change Mono ((cochainsMap (MonoidHom.id G) (coefficientEmbedding k G α I hI a)).f n)
  infer_instance

/-- The cochain map induced by restriction to a coarser ideal power. -/
def cochainRestriction {a b : ℕ} (h : a ≤ b) :
    powerCochains k G α I hI b ⟶ powerCochains k G α I hI a :=
  (cochainsFunctor k G).map (coefficientRestriction k G α I hI h)

/-- Cochain restrictions compose because the coefficient maps do. -/
theorem cochainRestriction_comp {a b c : ℕ} (h : a ≤ b) (h' : b ≤ c) :
    cochainRestriction k G α I hI h' ≫ cochainRestriction k G α I hI h =
      cochainRestriction k G α I hI (h.trans h') := by
  rw [cochainRestriction, cochainRestriction, ← (cochainsFunctor k G).map_comp,
    coefficientRestriction_comp]

/-- The cochain embedding commutes with every ideal-degree restriction. -/
theorem cochainEmbedding_square {a b : ℕ} (h : a ≤ b) :
    cochainRestriction k G α I hI h ≫ cochainEmbedding k G α I hI a =
      cochainEmbedding k G α I hI b := by
  rw [cochainRestriction, cochainEmbedding, ← (cochainsFunctor k G).map_comp,
    coefficientEmbedding_square]

/-- The ideal-power cochain complex as a subobject of the algebra cochain complex. -/
def filtrationSubobject (a : ℕ) : Subobject (algebraCochains k G α) :=
  Subobject.mk (cochainEmbedding k G α I hI a)

/-- The cochain filtration decreases when the ideal-power degree increases. -/
theorem filtrationSubobject_antitone : Antitone (filtrationSubobject k G α I hI) := by
  intro a b h
  exact Subobject.mk_le_mk_of_comm (cochainRestriction k G α I hI h)
    (cochainEmbedding_square k G α I hI h)

/-- The decreasing ideal-power cochain family as a functor of the opposite ideal-degree order. -/
def filtrationFunctor : OrderDual ℕ ⥤ CochainComplex (ModuleCat k) ℕ where
  obj a := powerCochains k G α I hI a
  map h := cochainRestriction k G α I hI h.le
  map_id a := by
    simp only [cochainRestriction, coefficientRestriction_refl, Functor.map_id]
  map_comp h h' :=
    (cochainRestriction_comp k G α I hI h'.le h.le).symm

end groupCohomology.IdealPowerFiltration
