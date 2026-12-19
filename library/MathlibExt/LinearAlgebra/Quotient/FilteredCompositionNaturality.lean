/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionCriteria

/-!
# Naturality in a commuting pair of filtered arrows

A triple of linear maps commuting with f and g and preserving F, G and H
acts on the composition contribution and residual quotients. Together with
the existing obstruction maps, these maps give the squares of the
composition four-term sequence.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN uP uM' uN' uP' uM'' uN'' uP''

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {P : Type uP} [AddCommGroup P] [Module R P]
  {M' : Type uM'} [AddCommGroup M'] [Module R M']
  {N' : Type uN'} [AddCommGroup N'] [Module R N']
  {P' : Type uP'} [AddCommGroup P'] [Module R P']
  {M'' : Type uM''} [AddCommGroup M''] [Module R M'']
  {N'' : Type uN''} [AddCommGroup N''] [Module R N'']
  {P'' : Type uP''} [AddCommGroup P''] [Module R P'']

/-- A composition square is a triple of compatible linear maps.
Its fields express the two commuting squares and filtration preservation. -/
structure FilteredCompositionSquare (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (F : Submodule R M) (G : Submodule R N) (H : Submodule R P)
    (f' : M' →ₗ[R] N') (g' : N' →ₗ[R] P')
    (F' : Submodule R M') (G' : Submodule R N') (H' : Submodule R P') where
  source : M →ₗ[R] M'
  middle : N →ₗ[R] N'
  target : P →ₗ[R] P'
  comm_first : f'.comp source = middle.comp f
  comm_second : g'.comp middle = target.comp g
  map_source : F ≤ F'.comap source
  map_middle : G ≤ G'.comap middle
  map_target : H ≤ H'.comap target

namespace FilteredCompositionSquare

variable {f : M →ₗ[R] N} {g : N →ₗ[R] P}
  {F : Submodule R M} {G : Submodule R N} {H : Submodule R P}
  {f' : M' →ₗ[R] N'} {g' : N' →ₗ[R] P'}
  {F' : Submodule R M'} {G' : Submodule R N'} {H' : Submodule R P'}
  {f'' : M'' →ₗ[R] N''} {g'' : N'' →ₗ[R] P''}
  {F'' : Submodule R M''} {G'' : Submodule R N''} {H'' : Submodule R P''}
  (S : FilteredCompositionSquare f g F G H f' g' F' G' H')

/-- A composition square is determined by its three component maps. -/
theorem ext (T : FilteredCompositionSquare f g F G H f' g' F' G' H')
    (hu : S.source = T.source) (hv : S.middle = T.middle) (hw : S.target = T.target) :
    S = T := by
  cases S
  cases T
  dsimp at hu hv hw
  cases hu
  cases hv
  cases hw
  rfl

/-- The first two component maps give a strictness square for f. -/
def firstSquare : StrictnessSquare f F G f' F' G' where
  source := S.source
  target := S.middle
  comm := S.comm_first
  map_source := S.map_source
  map_target := S.map_middle

/-- The outer component maps give a strictness square for g ∘ f. -/
def compositeSquare : StrictnessSquare (g.comp f) F H (g'.comp f') F' H' where
  source := S.source
  target := S.target
  comm := by
    apply LinearMap.ext
    intro x
    have hf : f' (S.source x) = S.middle (f x) :=
      congrArg (fun a => a x) S.comm_first
    have hg : g' (S.middle (f x)) = S.target (g (f x)) :=
      congrArg (fun a => a (f x)) S.comm_second
    change g' (f' (S.source x)) = S.target (g (f x))
    rw [hf, hg]
  map_source := S.map_source
  map_target := S.map_target

/-- The source map preserves the first preimage. -/
theorem map_firstPreimage : G.comap f ≤ (G'.comap f').comap S.source := by
  intro x hx
  have he : f' (S.source x) = S.middle (f x) :=
    congrArg (fun a => a x) S.comm_first
  change f' (S.source x) ∈ G'
  rw [he]
  exact S.map_middle hx

/-- The source map preserves the larger composition denominator. -/
theorem map_imageDenominator :
    G.comap f ⊔ (F ⊔ (g.comp f).ker) ≤
      (G'.comap f' ⊔ (F' ⊔ (g'.comp f').ker)).comap S.source := by
  apply sup_le
  · intro x hx
    exact (le_sup_left : G'.comap f' ≤ G'.comap f' ⊔ (F' ⊔ (g'.comp f').ker))
      (S.map_firstPreimage hx)
  · intro x hx
    exact (le_sup_right : F' ⊔ (g'.comp f').ker ≤
      G'.comap f' ⊔ (F' ⊔ (g'.comp f').ker)) (S.compositeSquare.map_sup_kernel hx)

/-- A composition square induces the residual map by its outer source component. -/
def residualMap : f.CompositionResidual g F G H →ₗ[R]
    f'.CompositionResidual g' F' G' H' :=
  ((G.comap f ⊔ (F ⊔ (g.comp f).ker)).comap
    (H.comap (g.comp f)).subtype).mapQ
    ((G'.comap f' ⊔ (F' ⊔ (g'.comp f').ker)).comap
      (H'.comap (g'.comp f')).subtype) S.compositeSquare.preimageMap (by
        intro x hx
        exact S.map_imageDenominator hx)

/-- Residual maps preserve represented source elements. -/
theorem residualMap_mk (x : H.comap (g.comp f)) :
    S.residualMap (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk (S.compositeSquare.preimageMap x) :
        f'.CompositionResidual g' F' G' H') := rfl

/-- Restrict the first preimage map to the composite-kernel contribution submodule. -/
def contributionPreimageMap :
    (F ⊔ (g.comp f).ker).comap (G.comap f).subtype →ₗ[R]
      (F' ⊔ (g'.comp f').ker).comap (G'.comap f').subtype where
  toFun x := ⟨S.firstSquare.preimageMap (x : G.comap f),
    S.compositeSquare.map_sup_kernel x.property⟩
  map_add' x y := by apply Subtype.ext; exact S.firstSquare.preimageMap.map_add x y
  map_smul' r x := by apply Subtype.ext; exact S.firstSquare.preimageMap.map_smul r x

/-- A composition square induces the kernel-contribution map. -/
def contributionMap : f.CompositionKernelContribution g F G →ₗ[R]
    f'.CompositionKernelContribution g' F' G' :=
  (((F ⊔ f.ker).comap (G.comap f).subtype).comap
    ((F ⊔ (g.comp f).ker).comap (G.comap f).subtype).subtype).mapQ
    (((F' ⊔ f'.ker).comap (G'.comap f').subtype).comap
      ((F' ⊔ (g'.comp f').ker).comap (G'.comap f').subtype).subtype)
      S.contributionPreimageMap (by
        intro x hx
        exact S.firstSquare.map_sup_kernel hx)

/-- Contribution maps preserve their represented composite-kernel elements. -/
theorem contributionMap_mk
    (x : (F ⊔ (g.comp f).ker).comap (G.comap f).subtype) :
    S.contributionMap (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk (S.contributionPreimageMap x) :
        f'.CompositionKernelContribution g' F' G') := rfl

/-- The first and composite obstruction maps commute with the composition comparison. -/
theorem obstructionMap_comparison (hG : G ≤ H.comap g) (hG' : G' ≤ H'.comap g') :
    S.compositeSquare.obstructionMap.comp (f.compositionObstructionMap g F G H hG) =
      (f'.compositionObstructionMap g' F' G' H' hG').comp S.firstSquare.obstructionMap := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := ((F ⊔ f.ker).comap (G.comap f).subtype).mkQ_surjective x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, f.compositionObstructionMap_mk,
    StrictnessSquare.obstructionMap_mk, StrictnessSquare.obstructionMap_mk,
    f'.compositionObstructionMap_mk]
  all_goals rfl

/-- Residual maps commute with residual projection. -/
theorem residualMap_projection :
    S.residualMap.comp (f.compositionResidualProjection g F G H) =
      (f'.compositionResidualProjection g' F' G' H').comp S.compositeSquare.obstructionMap := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ :=
    ((F ⊔ (g.comp f).ker).comap (H.comap (g.comp f)).subtype).mkQ_surjective x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, f.compositionResidualProjection_mk,
    S.residualMap_mk, StrictnessSquare.obstructionMap_mk,
    f'.compositionResidualProjection_mk]
  all_goals rfl

/-- Contribution maps commute with their injections into the first obstruction. -/
theorem contributionMap_inclusion :
    S.firstSquare.obstructionMap.comp (f.compositionImageRow g F G).f.hom =
      (f'.compositionImageRow g' F' G').f.hom.comp S.contributionMap := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ :=
    (((F ⊔ f.ker).comap (G.comap f).subtype).comap
      ((F ⊔ (g.comp f).ker).comap (G.comap f).subtype).subtype).mkQ_surjective x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, f.compositionImageRow_f_mk,
    StrictnessSquare.obstructionMap_mk, S.contributionMap_mk,
    f'.compositionImageRow_f_mk]
  all_goals rfl

/-- Identity maps give the identity composition square. -/
def identity (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (F : Submodule R M) (G : Submodule R N) (H : Submodule R P) :
    FilteredCompositionSquare f g F G H f g F G H where
  source := LinearMap.id
  middle := LinearMap.id
  target := LinearMap.id
  comm_first := by ext x; rfl
  comm_second := by ext x; rfl
  map_source := by intro x hx; exact hx
  map_middle := by intro x hx; exact hx
  map_target := by intro x hx; exact hx

/-- Compatible composition squares compose by their three component maps. -/
def comp (T : FilteredCompositionSquare f' g' F' G' H' f'' g'' F'' G'' H'') :
    FilteredCompositionSquare f g F G H f'' g'' F'' G'' H'' where
  source := T.source.comp S.source
  middle := T.middle.comp S.middle
  target := T.target.comp S.target
  comm_first := by
    ext x
    have hs := congrArg (fun a => a x) S.comm_first
    have ht := congrArg (fun a => a (S.source x)) T.comm_first
    change f'' (T.source (S.source x)) = T.middle (S.middle (f x))
    change f' (S.source x) = S.middle (f x) at hs
    change f'' (T.source (S.source x)) = T.middle (f' (S.source x)) at ht
    rw [ht, hs]
  comm_second := by
    ext x
    have hs := congrArg (fun a => a x) S.comm_second
    have ht := congrArg (fun a => a (S.middle x)) T.comm_second
    change g'' (T.middle (S.middle x)) = T.target (S.target (g x))
    change g' (S.middle x) = S.target (g x) at hs
    change g'' (T.middle (S.middle x)) = T.target (g' (S.middle x)) at ht
    rw [ht, hs]
  map_source := by intro x hx; exact T.map_source (S.map_source hx)
  map_middle := by intro x hx; exact T.map_middle (S.map_middle hx)
  map_target := by intro x hx; exact T.map_target (S.map_target hx)

/-- The identity composition square induces the identity residual map. -/
theorem residualMap_identity : (identity f g F G H).residualMap = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ :=
    ((G.comap f ⊔ (F ⊔ (g.comp f).ker)).comap
      (H.comap (g.comp f)).subtype).mkQ_surjective x
  rw [residualMap_mk]
  all_goals rfl

/-- Residual maps respect composition of the three component maps. -/
theorem residualMap_comp
    (T : FilteredCompositionSquare f' g' F' G' H' f'' g'' F'' G'' H'') :
    (S.comp T).residualMap = T.residualMap.comp S.residualMap := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ :=
    ((G.comap f ⊔ (F ⊔ (g.comp f).ker)).comap
      (H.comap (g.comp f)).subtype).mkQ_surjective x
  rw [LinearMap.comp_apply, S.residualMap_mk, T.residualMap_mk, residualMap_mk]
  all_goals rfl

end FilteredCompositionSquare
end LinearMap
