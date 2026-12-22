/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.StableIdealGradedActionMaps
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Exact ideal-power quotient rows of representations

For a stable ideal `I`, the inverse image of `I ^ (n + 1)` inside `I ^ n`, the
current ideal power, and its quotient form a short exact sequence of
representations. The inverse-image coefficient is canonically the next ideal
power. Equivariant algebra maps induce morphisms of these exact rows, compatible
with that identification of their first objects.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uK uR uS uG

namespace Representation.StableIdealPowerProducts

open CategoryTheory

variable (k : Type uK) [CommRing k]
  {R : Type uR} [CommRing R] [Algebra k R]
  {G : Type uG} [Monoid G]
  (α : G →* (R ≃ₐ[k] R)) (I : Ideal R)
  (hI : ∀ g : G, ∀ ⦃x : R⦄, x ∈ I → α g x ∈ I)

/-- The representation on the current ideal power. -/
abbrev powerCoefficient (n : ℕ) : Rep.{uR} k G :=
  Rep.of (powerSubrepresentation α I hI n).toRepresentation

/-- The inverse image of the next power as a subrepresentation of the current power. -/
abbrev nextCoefficient (n : ℕ) : Rep.{uR} k G :=
  Rep.of (nextSubrepresentation α I hI n).toRepresentation

/-- The representation on the quotient of two successive ideal powers. -/
abbrev gradedCoefficient (n : ℕ) : Rep.{uR} k G := Rep.of (gradedAction α I hI n)

private theorem next_stable (n : ℕ) (g : G) :
    nextSubmodule k I n ≤
      (nextSubmodule k I n).comap ((powerCoefficient k α I hI n).ρ g) :=
  (nextSubrepresentation α I hI n).apply_mem_toSubmodule g

/-- The inclusion and quotient short complex for the current ideal power. -/
def powerQuotientRow (n : ℕ) : ShortComplex (Rep.{uR} k G) :=
  ShortComplex.mk
    (Rep.subtype (powerCoefficient k α I hI n) (nextSubmodule k I n)
      (by intro g; exact next_stable k α I hI n g))
    (Rep.mkQ (powerCoefficient k α I hI n) (nextSubmodule k I n)
      (by intro g; exact next_stable k α I hI n g)) (by
        apply Rep.hom_ext
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext
        intro x
        exact Submodule.Quotient.mk_eq_zero.mpr x.property)

/-- The ideal-power inclusion and quotient sequence is short exact. -/
theorem powerQuotientRow_shortExact (n : ℕ) : (powerQuotientRow k α I hI n).ShortExact := by
  refine ⟨?_, ?_, ?_⟩
  · apply (ShortComplex.exact_map_iff_of_faithful _
      (forget₂ (Rep.{uR} k G) (ModuleCat.{uR} k))).mp
    apply (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
    change LinearMap.range (nextSubmodule k I n).subtype =
      LinearMap.ker (nextSubmodule k I n).mkQ
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  · exact (Rep.mono_iff_injective _).mpr (nextSubmodule k I n).subtype_injective
  · exact (Rep.epi_iff_surjective _).mpr (nextSubmodule k I n).mkQ_surjective

/-- Identify the inverse-image first coefficient with the next ideal power. -/
def nextPowerIso (n : ℕ) :
    nextCoefficient k α I hI n ≅ powerCoefficient k α I hI (n + 1) :=
  Rep.mkIso (Representation.Equiv.mk
    (Submodule.comapSubtypeEquivOfLe
      (show powerSubmodule k I (n + 1) ≤ powerSubmodule k I n from
        Ideal.pow_le_pow_right (Nat.le_succ n))) (by
          intro g
          apply LinearMap.ext
          intro x
          apply Subtype.ext
          rfl))

variable {S : Type uS} [CommRing S] [Algebra k S]
  (β : G →* (S ≃ₐ[k] S)) (J : Ideal S)
  (hJ : ∀ g : G, ∀ ⦃x : S⦄, x ∈ J → β g x ∈ J)
  (f : R →ₐ[k] S) (hIJ : Ideal.map f.toRingHom I ≤ J)
  (hf : ∀ g : G, ∀ x : R, f (α g x) = β g (f x))

/-- The algebra map on the degree-`n` ideal powers is an intertwining map. -/
def powerMapIntertwining (n : ℕ) :
    (powerSubrepresentation α I hI n).toRepresentation.IntertwiningMap
      (powerSubrepresentation β J hJ n).toRepresentation where
  toLinearMap := powerMap k f I J hIJ n
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change f (α g (x : R)) = β g (f (x : R))
    exact hf g (x : R)

/-- The algebra map on the inverse images of the next ideal powers. -/
def nextPowerMap (n : ℕ) : nextSubmodule k I n →ₗ[k] nextSubmodule k J n :=
  ((powerMap k f I J hIJ n).comp (nextSubmodule k I n).subtype).codRestrict
    (nextSubmodule k J n) (by
      intro x
      change (powerMap k f I J hIJ n x.val : S) ∈ J ^ (n + 1)
      rw [powerMap_val]
      have hx : (x.val : R) ∈ I ^ (n + 1) := x.property
      have hm := (powerMap k f I J hIJ (n + 1)
        (⟨(x.val : R), hx⟩ : powerSubmodule k I (n + 1))).property
      simpa only [powerMap_val] using hm)

/-- The map on inverse-image coefficients intertwines the restricted actions. -/
def nextPowerMapIntertwining (n : ℕ) :
    (nextSubrepresentation α I hI n).toRepresentation.IntertwiningMap
      (nextSubrepresentation β J hJ n).toRepresentation where
  toLinearMap := nextPowerMap k I J f hIJ n
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    change f (α g (x.val : R)) = β g (f (x.val : R))
    exact hf g (x.val : R)

/-- An equivariant algebra coefficient map gives a morphism of the ideal-power exact rows. -/
def powerQuotientRowMap (n : ℕ) :
    powerQuotientRow k α I hI n ⟶ powerQuotientRow k β J hJ n where
  τ₁ := Rep.ofHom (nextPowerMapIntertwining k α I hI β J hJ f hIJ hf n)
  τ₂ := Rep.ofHom (powerMapIntertwining k α I hI β J hJ f hIJ hf n)
  τ₃ := Rep.ofHom (gradedMapIntertwining k α β I J hI hJ f hIJ (MonoidHom.id G) hf n)
  comm₁₂ := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    rfl
  comm₂₃ := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    rfl

/-- The row-map first component commutes with the identification of the next ideal power. -/
theorem nextPowerIso_naturality (n : ℕ) :
    (powerQuotientRowMap k α I hI β J hJ f hIJ hf n).τ₁ ≫ (nextPowerIso k β J hJ n).hom =
      (nextPowerIso k α I hI n).hom ≫
        Rep.ofHom (powerMapIntertwining k α I hI β J hJ f hIJ hf (n + 1)) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

end Representation.StableIdealPowerProducts
