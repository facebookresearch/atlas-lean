/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeComparisonElements
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The original-preimage chart for the filtered-range cokernel

The original map sends its target-filtration preimage onto `range f ∩ G`.
After quotienting by the filtered image, its kernel is exactly the original
source filtration plus the kernel of f. Native quotient lifting and the
first-isomorphism construction therefore identify the existing strictness
obstruction with the chosen native range-comparison cokernel. The chart
retains original source representatives and commutes with original squares.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uM

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M N : Type uM} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  (f : M →ₗ[R] N) (F : Submodule R M) (G : Submodule R N) (h : F ≤ G.comap f)

/-- The original map from its target-filtration preimage to its filtered range. -/
def filteredPreimageRangeMap : (G.comap f) →ₗ[R] (f.range ⊓ G) :=
  (f.comp (G.comap f).subtype).codRestrict (f.range ⊓ G)
    (fun x => ⟨⟨(x : M), rfl⟩, x.property⟩)

/-- Every original filtered-range vector has an original preimage in the target filtration. -/
theorem filteredPreimageRangeMap_surjective :
    Function.Surjective (f.filteredPreimageRangeMap G) := by
  intro y
  obtain ⟨x, hx⟩ := y.property.1
  have hg : x ∈ G.comap f := by
    change f x ∈ G
    rw [hx]
    exact y.property.2
  refine ⟨⟨x, hg⟩, ?_⟩
  apply Subtype.ext
  exact hx

/-- The original preimage map followed by quotienting its filtered image. -/
def filteredPreimageRangeQuotientMap : (G.comap f) →ₗ[R]
    (f.range ⊓ G) ⧸ (f.filteredRangeComparison F G h).range :=
  (f.filteredRangeComparison F G h).range.mkQ.comp (f.filteredPreimageRangeMap G)

/-- The preimage-to-range quotient map is surjective by its two native surjections. -/
theorem filteredPreimageRangeQuotientMap_surjective :
    Function.Surjective (f.filteredPreimageRangeQuotientMap F G h) := by
  exact (LinearMap.range_eq_top.mp (Submodule.range_mkQ _)).comp
    (f.filteredPreimageRangeMap_surjective G)

/-- The quotient map kills exactly the source filtration plus the original kernel. -/
theorem filteredPreimageRangeQuotientMap_ker :
    (f.filteredPreimageRangeQuotientMap F G h).ker =
      (F ⊔ f.ker).comap (G.comap f).subtype := by
  apply Submodule.ext
  intro x
  change (f.filteredRangeComparison F G h).range.mkQ (f.filteredPreimageRangeMap G x) = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    f.filteredRangeComparison_range F G h]
  change f (x : M) ∈ F.map f ↔ (x : M) ∈ F ⊔ f.ker
  constructor
  · rintro ⟨a, ha, hax⟩
    refine Submodule.mem_sup.mpr ⟨a, ha, (x : M) - a, ?_, ?_⟩
    · change f ((x : M) - a) = 0
      rw [map_sub, hax, sub_self]
    · simpa only [sub_eq_add_neg, add_assoc] using (add_sub_cancel_left a (x : M))
  · intro hx
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
    refine ⟨a, ha, ?_⟩
    have hb0 : f b = 0 := hb
    rw [← hab, map_add, hb0, add_zero]

/-- Native quotient lifting identifies the existing obstruction with the range-image quotient. -/
def filteredPreimageRangeObstructionEquiv : f.StrictnessObstruction F G ≃ₗ[R]
    (f.range ⊓ G) ⧸ (f.filteredRangeComparison F G h).range := by
  let L := f.filteredPreimageRangeQuotientMap F G h
  let P := (F ⊔ f.ker).comap (G.comap f).subtype
  have hk : L.ker = P := f.filteredPreimageRangeQuotientMap_ker F G h
  refine LinearEquiv.ofBijective (P.liftQ L hk.ge) ⟨?_, ?_⟩
  · exact LinearMap.ker_eq_bot.mp (P.ker_liftQ_eq_bot L hk.ge hk.le)
  · apply LinearMap.range_eq_top.mp
    rw [Submodule.range_liftQ]
    exact LinearMap.range_eq_top.mpr (f.filteredPreimageRangeQuotientMap_surjective F G h)

/-- The preimage quotient chart retains every original source representative. -/
@[simp]
theorem filteredPreimageRangeObstructionEquiv_mk (x : G.comap f) :
    f.filteredPreimageRangeObstructionEquiv F G h (Submodule.Quotient.mk x) =
      (f.filteredRangeComparison F G h).range.mkQ (f.filteredPreimageRangeMap G x) := rfl

/-- The existing strictness obstruction is the chosen native range-comparison cokernel. -/
def filteredRangeObstructionIso : ModuleCat.of R (f.StrictnessObstruction F G) ≅
    f.filteredRangeCokernel F G h :=
  ModuleCat.isoOfLinearEquiv (f.filteredPreimageRangeObstructionEquiv F G h) ≪≫
    (f.filteredRangeCokernelQuotientIso F G h).symm

/-- The native obstruction chart sends a source class to its original image class. -/
theorem filteredRangeObstructionIso_mk (x : G.comap f) :
    (f.filteredRangeObstructionIso F G h).hom (Submodule.Quotient.mk x) =
      cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G h))
        (f.filteredPreimageRangeMap G x) := by
  change (f.filteredRangeCokernelQuotientIso F G h).inv
    (f.filteredPreimageRangeObstructionEquiv F G h (Submodule.Quotient.mk x)) = _
  rw [filteredPreimageRangeObstructionEquiv_mk]
  exact f.filteredRangeCokernelQuotientIso_inv_apply_mk F G h _

variable {M' N' : Type uM} [AddCommGroup M'] [AddCommGroup N']
  [Module R M'] [Module R N']
  {f' : M' →ₗ[R] N'} {F' : Submodule R M'} {G' : Submodule R N'}
  (S : StrictnessSquare f F G f' F' G') (h' : F' ≤ G'.comap f')

/-- Original squares commute with the constructed preimage-to-native-cokernel charts. -/
@[reassoc]
theorem filteredRangeObstructionIso_naturality :
    ModuleCat.ofHom S.obstructionMap ≫ (f'.filteredRangeObstructionIso F' G' h').hom =
      (f.filteredRangeObstructionIso F G h).hom ≫ S.filteredRangeCokernelMap h h' := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  refine Submodule.Quotient.induction_on _ z ?_
  intro x
  change (f'.filteredRangeObstructionIso F' G' h').hom
      (S.obstructionMap (Submodule.Quotient.mk x)) =
    S.filteredRangeCokernelMap h h'
      ((f.filteredRangeObstructionIso F G h).hom (Submodule.Quotient.mk x))
  rw [StrictnessSquare.obstructionMap_mk, filteredRangeObstructionIso_mk,
    filteredRangeObstructionIso_mk, filteredRangeCokernelMap_apply_π]
  apply congrArg (cokernel.π (ModuleCat.ofHom (f'.filteredRangeComparison F' G' h')))
  apply Subtype.ext
  exact LinearMap.congr_fun S.comm (x : M)

end LinearMap
