/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeBaseCases
public import MathlibExt.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.CategoryTheory.Limits.MonoCoprod

/-!
# When relative homology vanishes in degrees zero and one

The inclusion of a subspace controls relative homology through both its map on path components
and its map on first homology. No local path connectedness, or connectedness of either space,
is needed.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.1,
  Exercise 16(a,b), p. 132. Page numbers here are those of that edition.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicTopology

private lemma coproduct_faithful (G : AddCommGrpCat.{u}) [Nontrivial G] :
    (sigmaConst.{u}.obj G).Faithful where
  map_injective {I J} f g he := by
    classical
    ext i
    by_contra hn
    have h := congrArg (fun a : (∐ fun _ : I => G) ⟶ (∐ fun _ : J => G) =>
      Sigma.ι (fun _ : I => G) i ≫ a ≫ Sigma.π (fun _ : J => G) (f i)) he
    let t := fun (j : J) => G
    let s := fun (a : I) => G
    change Sigma.ι s i ≫ Sigma.map' (g := s) (f := t) f (fun _ => 𝟙 G) ≫ Sigma.π t (f i) =
      Sigma.ι s i ≫ Sigma.map' (g := s) (f := t) g (fun _ => 𝟙 G) ≫ Sigma.π t (f i) at h
    simp only [s, t, Sigma.ι_comp_map'_assoc, Category.id_comp, Sigma.ι_π_eq_id] at h
    have hne : g i ≠ f i := fun heq => hn heq.symm
    have hz : 𝟙 G = 0 := h.trans (Sigma.ι_π_of_ne (fun _ : J => G) hne)
    obtain ⟨x, hx⟩ := exists_ne (0 : G)
    exact hx (ConcreteCategory.congr_hom hz x)

private noncomputable def degreeZeroArrowIso (G : AddCommGrpCat.{u}) {X Y : TopCat.{u}}
    (f : X ⟶ Y) : Arrow.mk (((singularHomologyFunctor.{u} AddCommGrpCat.{u} 0).obj G).map f) ≅
      Arrow.mk ((sigmaConst.obj G).map (↾(TopCat.zerothHomotopyMap f))) :=
  Arrow.isoMk (X.singularHomology₀Iso G) (Y.singularHomology₀Iso G)
    (TopCat.singularHomologyMap_comp_singularHomology₀Iso_hom f G).symm

private lemma epi_h0_iff (G : AddCommGrpCat.{u}) [Nontrivial G] {X Y : TopCat.{u}} (f : X ⟶ Y) :
    Epi (((singularHomologyFunctor.{u} AddCommGrpCat.{u} 0).obj G).map f) ↔
      Function.Surjective (TopCat.zerothHomotopyMap f) := by
  let F := sigmaConst.{u}.obj G
  have : F.Faithful := coproduct_faithful G
  have : F.ReflectsEpimorphisms := F.reflectsEpimorphisms_of_faithful
  exact ((MorphismProperty.epimorphisms _).arrow_mk_iso_iff (degreeZeroArrowIso G f)).trans
    ((F.epi_map_iff_epi _).trans (ofHom_epi_iff_surjective _))

private lemma mono_h0_iff (G : AddCommGrpCat.{u}) [Nontrivial G] {X Y : TopCat.{u}} (f : X ⟶ Y) :
    Mono (((singularHomologyFunctor.{u} AddCommGrpCat.{u} 0).obj G).map f) ↔
      Function.Injective (TopCat.zerothHomotopyMap f) := by
  let F := sigmaConst.{u}.obj G
  have : F.Faithful := coproduct_faithful G
  have : F.ReflectsMonomorphisms := F.reflectsMonomorphisms_of_faithful
  exact ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff (degreeZeroArrowIso G f)).trans
    ((F.mono_map_iff_mono _).trans (ofHom_mono_iff_injective _))

/-- **When zeroth relative homology vanishes.** For a topological pair $(X,A)$ and a nonzero
abelian coefficient group $G$, the group $H_0(X,A;G)$ is zero if and only if $A$ meets every
path component of $X$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Exercise 16(a), p. 132, for integral coefficients. -/
theorem isZero_relativeH0_iff_surjective_components (G : AddCommGrpCat.{u}) [Nontrivial G]
    (P : TopPair.{u}) : IsZero ((relativeSingularHomologyFunctor _ G 0).obj P) ↔
      Function.Surjective (TopCat.zerothHomotopyMap P.map) := by
  let S := (singularPairShortComplexFunctor AddCommGrpCat.{u} G).obj P
  have hs := singularPairShortComplex_shortExact AddCommGrpCat.{u} G P
  have : Epi S.g := hs.epi_g
  have he := HomologicalComplex.epi_homologyMap_of_epi_of_not_rel S.g 0 (by simp)
  change IsZero (S.X₃.homology 0) ↔ _
  rw [← epi_h0_iff G P.map]
  change _ ↔ Epi (HomologicalComplex.homologyMap S.f 0)
  rw [(hs.homology_exact₂ 0).epi_f_iff]
  constructor
  · exact fun hz => hz.eq_of_tgt _ _
  · intro hg
    have : Epi (0 : S.X₂.homology 0 ⟶ S.X₃.homology 0) := hg ▸ he
    exact IsZero.of_epi_zero (S.X₂.homology 0) (S.X₃.homology 0)

/-- **When first relative homology vanishes.** For a topological pair $(X,A)$ and a nonzero
abelian coefficient group $G$, the group $H_1(X,A;G)$ vanishes precisely when the inclusion
induces a surjection $H_1(A;G)\to H_1(X;G)$ and no two distinct path components of $A$ lie
in the same path component of $X$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Exercise 16(b), p. 132, for integral coefficients. -/
theorem isZero_relativeH1_iff_surjective_h1_and_injective_components
    (G : AddCommGrpCat.{u}) [Nontrivial G] (P : TopPair.{u}) :
    IsZero ((relativeSingularHomologyFunctor _ G 1).obj P) ↔
      Function.Surjective (((singularHomologyFunctor.{u} AddCommGrpCat.{u} 1).obj G).map P.map) ∧
        Function.Injective (TopCat.zerothHomotopyMap P.map) := by
  let S := (singularPairShortComplexFunctor AddCommGrpCat.{u} G).obj P
  have hs := singularPairShortComplex_shortExact AddCommGrpCat.{u} G P
  rw [← AddCommGrpCat.epi_iff_surjective, ← mono_h0_iff G P.map]
  change IsZero (S.X₃.homology 1) ↔
    Epi (HomologicalComplex.homologyMap S.f 1) ∧ Mono (HomologicalComplex.homologyMap S.f 0)
  exact (hs.homology_exact₃ 1 0 rfl).isZero_X₂_iff.trans <|
    (hs.homology_exact₂ 1).epi_f_iff.symm.and (hs.homology_exact₁ 1 0 rfl).mono_g_iff.symm

end AlgebraicTopology
