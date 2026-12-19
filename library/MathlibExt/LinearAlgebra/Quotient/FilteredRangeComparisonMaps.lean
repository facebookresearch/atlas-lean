/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeComparison
public import MathlibExt.LinearAlgebra.Quotient.FilteredStrictnessNaturality

/-!
# Natural filtered-range comparisons and their quotient models

A square preserving the source and target filtrations maps the filtered
source to the filtered source and `range f ∩ G` to `range f' ∩ G'`. These maps
commute with the original range comparison. The native induced cokernel map
agrees, through the canonical module cokernel chart, with the induced map of
the quotients by the comparison ranges.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uM

namespace LinearMap.StrictnessSquare

variable {R : Type uR} [Ring R]
  {M M' : Type uM} [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']
  {N N' : Type uM} [AddCommGroup N] [AddCommGroup N'] [Module R N] [Module R N']
  {f : M →ₗ[R] N} {F : Submodule R M} {G : Submodule R N}
  {f' : M' →ₗ[R] N'} {F' : Submodule R M'} {G' : Submodule R N'}
  (S : StrictnessSquare f F G f' F' G')

/-- The original source map restricted to the two source filtrations. -/
def filteredSourceMap : F →ₗ[R] F' :=
  (S.source.comp F.subtype).codRestrict F' (fun x => S.map_source x.property)

/-- The original target map restricted to the two filtered ranges. -/
def filteredRangeMap : (f.range ⊓ G) →ₗ[R] (f'.range ⊓ G') :=
  (S.target.comp (f.range ⊓ G).subtype).codRestrict (f'.range ⊓ G') (fun y => by
    refine ⟨?_, S.map_target y.property.2⟩
    obtain ⟨x, hx⟩ := y.property.1
    refine ⟨S.source x, ?_⟩
    simpa only [LinearMap.comp_apply, hx] using LinearMap.congr_fun S.comm x)

/-- The restricted source map retains the original source value. -/
@[simp]
theorem filteredSourceMap_coe (x : F) :
    (S.filteredSourceMap x : M') = S.source (x : M) := rfl

/-- The restricted range map retains the original target value. -/
@[simp]
theorem filteredRangeMap_coe (y : f.range ⊓ G) :
    (S.filteredRangeMap y : N') = S.target (y : N) := rfl

/-- The original square intertwines the two actual filtered-range comparisons. -/
theorem filteredRangeComparison_square (h : F ≤ G.comap f) (h' : F' ≤ G'.comap f') :
    S.filteredRangeMap.comp (f.filteredRangeComparison F G h) =
      (f'.filteredRangeComparison F' G' h').comp S.filteredSourceMap := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact (LinearMap.congr_fun S.comm (x : M)).symm

/-- The actual native cokernel map of the filtered-range comparison square. -/
def filteredRangeCokernelMap (h : F ≤ G.comap f) (h' : F' ≤ G'.comap f') :
    f.filteredRangeCokernel F G h ⟶ f'.filteredRangeCokernel F' G' h' :=
  cokernel.map _ _ (ModuleCat.ofHom S.filteredSourceMap)
    (ModuleCat.ofHom S.filteredRangeMap) (by
      apply ModuleCat.hom_ext
      exact S.filteredRangeComparison_square h h')

/-- The native cokernel map has the prescribed range projection. -/
@[reassoc (attr := simp)]
theorem filteredRangeCokernelMap_π (h : F ≤ G.comap f) (h' : F' ≤ G'.comap f') :
    cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G h)) ≫
        S.filteredRangeCokernelMap h h' =
      ModuleCat.ofHom S.filteredRangeMap ≫
        cokernel.π (ModuleCat.ofHom (f'.filteredRangeComparison F' G' h')) := by
  simp only [filteredRangeCokernelMap, cokernel.map, cokernel.π_desc]

/-- The range map sends the comparison image into the target comparison image. -/
theorem filteredRangeMap_comparison_range
    (h : F ≤ G.comap f) (h' : F' ≤ G'.comap f') :
    (f.filteredRangeComparison F G h).range ≤
      ((f'.filteredRangeComparison F' G' h').range).comap S.filteredRangeMap := by
  rintro y ⟨x, rfl⟩
  refine ⟨S.filteredSourceMap x, ?_⟩
  exact (LinearMap.congr_fun (S.filteredRangeComparison_square h h') x).symm

/-- The induced quotient map by the two actual comparison-image submodules. -/
def filteredRangeQuotientMap (h : F ≤ G.comap f) (h' : F' ≤ G'.comap f') :
    (f.range ⊓ G) ⧸ (f.filteredRangeComparison F G h).range →ₗ[R]
      (f'.range ⊓ G') ⧸ (f'.filteredRangeComparison F' G' h').range :=
  (f.filteredRangeComparison F G h).range.mapQ
    (f'.filteredRangeComparison F' G' h').range S.filteredRangeMap
      (S.filteredRangeMap_comparison_range h h')

/-- A quotient class is transported by the original target-side range map. -/
@[simp]
theorem filteredRangeQuotientMap_mk
    (h : F ≤ G.comap f) (h' : F' ≤ G'.comap f') (y : f.range ⊓ G) :
    S.filteredRangeQuotientMap h h'
        ((f.filteredRangeComparison F G h).range.mkQ y) =
      (f'.filteredRangeComparison F' G' h').range.mkQ (S.filteredRangeMap y) := rfl

/-- The identity filtered square retains every source-filtration vector. -/
theorem filteredSourceMap_identity : (identity f F G).filteredSourceMap = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

/-- The identity filtered square retains every filtered-range vector. -/
theorem filteredRangeMap_identity : (identity f F G).filteredRangeMap = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

/-- The identity square induces the identity of the native comparison cokernel. -/
theorem filteredRangeCokernelMap_identity (h : F ≤ G.comap f) :
    (identity f F G).filteredRangeCokernelMap h h = 𝟙 _ := by
  apply (cancel_epi
    (cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G h)))).1
  rw [filteredRangeCokernelMap_π, filteredRangeMap_identity,
    show ModuleCat.ofHom (LinearMap.id : (f.range ⊓ G) →ₗ[R] (f.range ⊓ G)) = 𝟙 _ by rfl,
    Category.id_comp, Category.comp_id]

/-- The zero square gives the zero map between the filtered ranges. -/
theorem filteredRangeMap_zero :
    (zero f F G f' F' G').filteredRangeMap = 0 := by
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  rfl

/-- Adding original squares adds their maps of the filtered ranges. -/
theorem filteredRangeMap_add (T : StrictnessSquare f F G f' F' G') :
    (S.add T).filteredRangeMap = S.filteredRangeMap + T.filteredRangeMap := by
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  rfl

/-- The zero square induces the zero native comparison-cokernel map. -/
theorem filteredRangeCokernelMap_zero
    (h : F ≤ G.comap f) (h' : F' ≤ G'.comap f') :
    (zero f F G f' F' G').filteredRangeCokernelMap h h' = 0 := by
  apply (cancel_epi
    (cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G h)))).1
  rw [filteredRangeCokernelMap_π, filteredRangeMap_zero]
  change (0 : ModuleCat.of R (f.range ⊓ G) ⟶ ModuleCat.of R (f'.range ⊓ G')) ≫
      cokernel.π (ModuleCat.ofHom (f'.filteredRangeComparison F' G' h')) =
    cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G h)) ≫ 0
  simp

/-- Adding original squares adds their native comparison-cokernel maps. -/
theorem filteredRangeCokernelMap_add
    (T : StrictnessSquare f F G f' F' G')
    (h : F ≤ G.comap f) (h' : F' ≤ G'.comap f') :
    (S.add T).filteredRangeCokernelMap h h' =
      S.filteredRangeCokernelMap h h' + T.filteredRangeCokernelMap h h' := by
  apply (cancel_epi
    (cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G h)))).1
  rw [Preadditive.comp_add, filteredRangeCokernelMap_π,
    filteredRangeCokernelMap_π, filteredRangeCokernelMap_π, filteredRangeMap_add]
  change (ModuleCat.ofHom S.filteredRangeMap + ModuleCat.ofHom T.filteredRangeMap) ≫
      cokernel.π (ModuleCat.ofHom (f'.filteredRangeComparison F' G' h')) = _
  exact Preadditive.add_comp _ _ _

variable {M'' N'' : Type uM} [AddCommGroup M''] [AddCommGroup N'']
  [Module R M''] [Module R N'']
  {f'' : M'' →ₗ[R] N''} {F'' : Submodule R M''} {G'' : Submodule R N''}

/-- Successive original source maps give successive source-filtration maps. -/
theorem filteredSourceMap_comp (T : StrictnessSquare f' F' G' f'' F'' G'') :
    (S.comp T).filteredSourceMap = T.filteredSourceMap.comp S.filteredSourceMap := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

/-- Successive original target maps give successive filtered-range maps. -/
theorem filteredRangeMap_comp (T : StrictnessSquare f' F' G' f'' F'' G'') :
    (S.comp T).filteredRangeMap = T.filteredRangeMap.comp S.filteredRangeMap := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

/-- Native comparison-cokernel maps respect composition of the original squares. -/
theorem filteredRangeCokernelMap_comp
    (T : StrictnessSquare f' F' G' f'' F'' G'')
    (h : F ≤ G.comap f) (h' : F' ≤ G'.comap f') (h'' : F'' ≤ G''.comap f'') :
    (S.comp T).filteredRangeCokernelMap h h'' =
      S.filteredRangeCokernelMap h h' ≫ T.filteredRangeCokernelMap h' h'' := by
  have ht : ModuleCat.ofHom (S.comp T).filteredRangeMap =
      ModuleCat.ofHom S.filteredRangeMap ≫ ModuleCat.ofHom T.filteredRangeMap :=
    ModuleCat.hom_ext (S.filteredRangeMap_comp T)
  apply (cancel_epi
    (cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G h)))).1
  rw [filteredRangeCokernelMap_π, ← Category.assoc, filteredRangeCokernelMap_π,
    Category.assoc, filteredRangeCokernelMap_π, ht, Category.assoc]

end LinearMap.StrictnessSquare

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M N : Type uM} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  (f : M →ₗ[R] N) (F : Submodule R M) (G : Submodule R N)

/-- The native module cokernel chart for the actual filtered-range comparison. -/
def filteredRangeCokernelQuotientIso (h : F ≤ G.comap f) :
    f.filteredRangeCokernel F G h ≅ ModuleCat.of R
      ((f.range ⊓ G) ⧸ (f.filteredRangeComparison F G h).range) :=
  ModuleCat.cokernelIsoRangeQuotient (ModuleCat.ofHom (f.filteredRangeComparison F G h))

/-- The native quotient chart retains its comparison-image projection. -/
@[reassoc (attr := simp)]
theorem filteredRangeCokernelQuotientIso_π (h : F ≤ G.comap f) :
    cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G h)) ≫
        (f.filteredRangeCokernelQuotientIso F G h).hom =
      ModuleCat.ofHom (f.filteredRangeComparison F G h).range.mkQ :=
  ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom _

variable {M' N' : Type uM} [AddCommGroup M'] [AddCommGroup N']
  [Module R M'] [Module R N']
  {f' : M' →ₗ[R] N'} {F' : Submodule R M'} {G' : Submodule R N'}

/-- Coefficient/source squares commute with the actual comparison-range quotient charts. -/
@[reassoc]
theorem filteredRangeCokernelQuotientIso_naturality
    (S : StrictnessSquare f F G f' F' G') (h : F ≤ G.comap f) (h' : F' ≤ G'.comap f') :
    S.filteredRangeCokernelMap h h' ≫ (f'.filteredRangeCokernelQuotientIso F' G' h').hom =
      (f.filteredRangeCokernelQuotientIso F G h).hom ≫
        ModuleCat.ofHom (S.filteredRangeQuotientMap h h') := by
  apply (cancel_epi
    (cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G h)))).1
  rw [← Category.assoc, StrictnessSquare.filteredRangeCokernelMap_π, Category.assoc,
    filteredRangeCokernelQuotientIso_π, ← Category.assoc,
    filteredRangeCokernelQuotientIso_π]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  rfl

end LinearMap
