/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.CoherentExtensionOpen
public import MathlibExt.CategoryTheory.Abelian.ArtinReesExtensions
public import MathlibExt.CategoryTheory.Abelian.LocalizationLiftHom

/-!
# Restriction of coherent sheaves to an open subscheme

For an open subscheme `U` of a Noetherian scheme `X`, the restriction functor satisfies the
condition `MathlibExt.ArtinRees.IsArtinReesLocalization` for the coherent sheaves on `X` and on `U`.
In particular, every coherent sheaf on `U` is isomorphic to the restriction of a coherent sheaf on
`X`, and every map between the restrictions of two coherent sheaves on `X` comes from a map defined
on a coherent subsheaf of the first one whose inclusion restricts to an isomorphism on `U`.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- Let `f : Y ⟶ X` be an open immersion to a locally Noetherian scheme. The restriction along `f`
of a sheaf of modules which is zero or finitely presented is zero or finitely presented. -/
private theorem ZeroOrFP.restrict [IsLocallyNoetherian X] (f : Y ⟶ X) [IsOpenImmersion f]
    {F : X.Modules} (hF : ZeroOrFP F) : ZeroOrFP (F.restrict f) := by
  have := isLocallyNoetherian_of_isOpenImmersion f
  refine Or.inr (isFinitePresentation_of_charts _ fun y => ?_)
  obtain ⟨W, hW, h⟩ := hF.exists_nhd (f y)
  obtain ⟨R, g, hg, hy, hle⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show y ∈ f ⁻¹ᵁ W from hW)
  refine ⟨R, g, hg, hy, (h (g ≫ f) ?_).of_iso ((restrictFunctorComp g f).app F)⟩
  rintro _ ⟨z, rfl⟩
  exact hle ⟨z, rfl⟩

private lemma ZeroOrFP.of_iso {F G : X.Modules} (e : F ≅ G) (h : ZeroOrFP F) : ZeroOrFP G :=
  h.imp (fun h => h.of_iso e.symm)
    (fun h => (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso e h)

/-- **Restriction of coherent sheaves to an open subscheme.** Let `U` be an open subscheme of a
Noetherian scheme `X`. The restriction functor to `U` satisfies the condition
`MathlibExt.ArtinRees.IsArtinReesLocalization` for the sheaves of modules on `X` and on `U` which
are zero or finitely presented. -/
theorem isArtinReesLocalization_restrictFunctor [IsNoetherian X] (U : X.Opens) :
    MathlibExt.ArtinRees.IsArtinReesLocalization (fun F : X.Modules => ZeroOrFP F)
      (fun F : (U : Scheme.{u}).Modules => ZeroOrFP F) (restrictFunctor U.ι) where
  zero _ h := Or.inl h
  iso e h := h.of_iso e
  kernel f hA hB := have := hB.isQuasicoherent; hA.kernel f
  cokernel f hA hB := hA.cokernel f hB
  biprod hA hB := hA.biprod hB
  lift_obj V hV := exists_extension U V hV
  lift_hom hA hB φ := by
    refine Abelian.exists_lift_hom_of_avoid (fun F : X.Modules => ZeroOrFP F)
      (fun F : (U : Scheme.{u}).Modules => ZeroOrFP F) (restrictFunctor U.ι) (pushforward U.ι)
      (restrictAdjunction U.ι) (fun hA hB => hA.biprod hB) (fun {A V} m hA hV => ?_)
      (fun {A B} f hA hB => have := hB.isQuasicoherent; hA.kernel f) (fun _ h => h.restrict U.ι)
      (fun k _ => exists_avoiding_subsheaf U k) hA hB φ
    have := hV.isQuasicoherent
    have := isQuasicoherent_pushforward_ι U V
    exact hA.kernel m
  avoid k _ := exists_avoiding_subsheaf U k

end AlgebraicGeometry.Scheme.Modules
