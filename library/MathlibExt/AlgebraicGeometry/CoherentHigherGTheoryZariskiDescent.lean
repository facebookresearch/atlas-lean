/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.CoherentGTheory
public import MathlibExt.AlgebraicGeometry.CoherentOpenImmersion
public import MathlibExt.AlgebraicGeometry.ModulesTwoOpenCover
public import MathlibExt.AlgebraicGeometry.WaldhausenExcision

/-!
# Zariski descent for the coherent S-construction

Suppose that the restriction of sheaves of modules along open immersions is additive and exact and
preserves finite presentation, in the sense of `OpenRestrictionFinitePresentation`. For a Noetherian
scheme covered by two open subschemes, the realization of the S-construction of the coherent sheaves
on the scheme is homotopy equivalent to the homotopy pullback of the restriction maps from the
realizations for the two open subschemes to that for their intersection.

Let `U` and `V` be open subschemes covering the Noetherian scheme `X`, with intersection `W`. The
restrictions from `X` to `V` and from `U` to `W` satisfy the Artin–Rees condition of the
localization theorem for coherent sheaves. The restriction from `X` to `U` identifies the coherent
sheaves on `X` which vanish on `V` with the coherent sheaves on `U` which vanish on `W`, and the
direct image is its inverse on these sheaves. So the four restrictions form a square of exact
functors to which the theorem on homotopy pullback squares of S-constructions applies.

Sources: Quillen, *Higher algebraic K-theory I* (1973), §5, localization;
Waldhausen, *Algebraic K-theory of spaces* (1985), §1.3.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.CoherentHigherGTheoryWanted

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentGTheory
open MathlibExt.AlgebraicGeometry.WaldhausenExactFlags
open MathlibExt.AlgebraicGeometry.WaldhausenExactFlags.Internal
open MathlibExt.ArtinRees
open _root_.AlgebraicGeometry.Scheme.Modules
open _root_.AlgebraicGeometry.Scheme.Modules.Internal

section Square

variable {X U V W : Scheme.{0}} {i : U ⟶ X} {j : V ⟶ X} {p : W ⟶ U} {q : W ⟶ V}
  [IsOpenImmersion i] [IsOpenImmersion j] [IsOpenImmersion p] [IsOpenImmersion q]

/-- The two ways of restricting a sheaf of modules on `X` to `W` agree. -/
private def restrictSquare (square : IsPullback p q i j) :
    restrictFunctor i ⋙ restrictFunctor p ≅ restrictFunctor j ⋙ restrictFunctor q :=
  (restrictFunctorComp p i).symm ≪≫ restrictFunctorCongr square.w ≪≫ restrictFunctorComp q j

/-- The restriction to `U` sends coherent sheaves killed on `V` to coherent sheaves killed on
`W`. -/
private lemma killed_restrict [IsLocallyNoetherian X] (square : IsPullback p q i j) (F : X.Modules)
    (h : killed (finitelyPresented X) (restrictFunctor j) F) :
    killed (finitelyPresented U) (restrictFunctor p) ((restrictFunctor i).obj F) := by
  rcases h with h | ⟨h, h'⟩
  · exact .inl ((restrictFunctor i).map_isZero h)
  · exact .inr ⟨ZeroOrFP.restrict i h, ((restrictFunctor q).map_isZero h').of_iso
      ((restrictSquare square).app F)⟩

omit [IsOpenImmersion q] in
/-- The direct image on `X` of a coherent sheaf on `U` killed on `W` is a coherent sheaf killed on
`V`. -/
private lemma killed_pushforward [IsLocallyNoetherian X] (square : IsPullback p q i j)
    (cover : Set.range i ∪ Set.range j = Set.univ) (M : U.Modules)
    (h : killed (finitelyPresented U) (restrictFunctor p) M) :
    killed (finitelyPresented X) (restrictFunctor j) ((pushforward i).obj M) := by
  have hz : IsZero (M.restrict p) := h.elim (fun h => (restrictFunctor p).map_isZero h) And.right
  have hj : IsZero (((pushforward i).obj M).restrict j) := isZero_restrict_pushforward square hz
  have hM : ZeroOrFP M := h.elim Or.inl And.left
  let ε : ((pushforward i).obj M).restrict i ≅ M := (restrictFunctorAdjCounitIso i).app M
  refine .inr ⟨zeroOrFP_of_cover cover ?_ (.inl hj), hj⟩
  exact hM.imp (fun h => h.of_iso ε)
    (fun h => (SheafOfModules.isFinitePresentation U.ringCatSheaf).prop_of_iso ε.symm h)

private lemma shortExact_of_isZero {C : Type*} [Category* C] [Abelian C] {S : ShortComplex C}
    (h₁ : IsZero S.X₁) (h₂ : IsZero S.X₂) (h₃ : IsZero S.X₃) : S.ShortExact :=
  .mk' (S.exact_of_isZero_X₂ h₂) (h₁.mono _) (h₃.epi _)

omit [IsOpenImmersion q] in
/-- The direct images on `X` of an exact flag of coherent sheaves on `U` killed on `W` form an exact
flag of coherent sheaves killed on `V`. -/
private lemma preservesFlags_pushforward [IsLocallyNoetherian X] (square : IsPullback p q i j)
    (cover : Set.range i ∪ Set.range j = Set.univ) :
    PreservesFlags (killed (finitelyPresented U) (restrictFunctor p))
      (killed (finitelyPresented X) (restrictFunctor j)) (pushforward i) := by
  intro k A hA
  have hz (a) : IsZero (((pushforward i).obj (A.obj a)).restrict j) :=
    isZero_restrict_pushforward square
      ((hA.1 a).elim (fun h => (restrictFunctor p).map_isZero h) And.right)
  refine ⟨fun a => killed_pushforward square cover _ (hA.1 a),
    fun a => (pushforward i).map_isZero (hA.2.1 a), fun a b c h h' => ?_⟩
  obtain ⟨w, hw⟩ := hA.2.2 a b c h h'
  have w' : (pushforward i).map (A.map (first h h')) ≫ (pushforward i).map (A.map (second h h')) =
      0 := by rw [← Functor.map_comp, w, Functor.map_zero]
  refine ⟨w', shortExact_of_cover cover ?_ (shortExact_of_isZero (hz _) (hz _) (hz _))⟩
  let ε := restrictFunctorAdjCounitIso i
  exact ShortComplex.shortExact_of_iso (ShortComplex.isoMk (ε.app _) (ε.app _) (ε.app _)
    (ε.hom.naturality _).symm (ε.hom.naturality _).symm).symm hw

/-- A coherent sheaf on `X` killed on `V` is the direct image of its restriction to `U`. -/
private lemma isIso_unit [IsLocallyNoetherian X] (square : IsPullback p q i j)
    (cover : Set.range i ∪ Set.range j = Set.univ) (F : X.Modules)
    (h : killed (finitelyPresented X) (restrictFunctor j) F) :
    IsIso ((restrictAdjunction i).unit.app F) := by
  have hz : IsZero (F.restrict j) := h.elim (fun h => (restrictFunctor j).map_isZero h) And.right
  have hz' : IsZero (((pushforward i).obj (F.restrict i)).restrict j) :=
    isZero_restrict_pushforward square ((killed_restrict square F h).elim
      (fun h => (restrictFunctor p).map_isZero h) And.right)
  refine isIso_of_cover cover _ ?_ ?_
  · have h1 := (restrictAdjunction i).left_triangle_components F
    have h2 : IsIso ((restrictFunctor i).map ((restrictAdjunction i).unit.app F) ≫
        (restrictAdjunction i).counit.app ((restrictFunctor i).obj F)) := by
      rw [h1]; infer_instance
    exact IsIso.of_isIso_comp_right _
      ((restrictAdjunction i).counit.app ((restrictFunctor i).obj F))
  · exact ⟨0, hz.eq_of_src _ _, hz'.eq_of_src _ _⟩

end Square

/-- Zariski descent for coherent G-theory: let $X$, $U$, $V$, $W$ be Noetherian schemes, with open
immersions $i : U \to X$ and $j : V \to X$ whose images cover $X$, and open immersions $p : W \to U$
and $q : W \to V$ forming a pullback square with $i$ and $j$. Then the realization of the
S-construction of coherent sheaves on $X$ is homotopy equivalent to the homotopy pullback of the
restriction maps along $p$ and $q$, by a homotopy equivalence whose composites with the two
projections are homotopic to restriction along $i$ and along $j$. -/
@[nolint unusedArguments] -- The proof uses neither `IsNoetherian V` nor `IsNoetherian W`.
theorem zariski_descent (X U V W : Scheme.{0})
    [IsNoetherian X] [IsNoetherian U] [IsNoetherian V] [IsNoetherian W]
    (i : U ⟶ X) (j : V ⟶ X) (p : W ⟶ U) (q : W ⟶ V)
    [IsOpenImmersion i] [IsOpenImmersion j]
    [IsOpenImmersion p] [IsOpenImmersion q]
    (square : IsPullback p q i j)
    (cover : Set.range i.base ∪ Set.range j.base = Set.univ)
    (hO : ∀ {Y V : Scheme.{0}} (k : V ⟶ Y) [IsOpenImmersion k],
      OpenRestrictionFinitePresentation k) :
    ∃ e : ContinuousMap.HomotopyEquiv (gSpace X)
        (homotopyPullback (@openRestriction _ _ p _ (hO p)) (@openRestriction _ _ q _ (hO q))),
      Nonempty ((pullbackFirst (@openRestriction _ _ p _ (hO p))
          (@openRestriction _ _ q _ (hO q))).comp e.toFun |>.Homotopy
        (@openRestriction _ _ i _ (hO i)).hom) ∧
      Nonempty ((pullbackSecond (@openRestriction _ _ p _ (hO p))
          (@openRestriction _ _ q _ (hO q))).comp e.toFun |>.Homotopy
        (@openRestriction _ _ j _ (hO j)).hom) := by
  have := hO i
  have := hO j
  have := hO p
  have := hO q
  have hK : PreservesFlags (killed (finitelyPresented X) (restrictFunctor j))
      (killed (finitelyPresented U) (restrictFunctor p)) (restrictFunctor i) :=
    preservesFlags_of_exact _ (killed_restrict square)
  have hj := isArtinReesLocalization_restrictFunctor_of_isOpenImmersion j
  have hp := isArtinReesLocalization_restrictFunctor_of_isOpenImmersion p
  have hE : SSet.RealizationEquiv (mapFlags (restrictFunctor i) hK) :=
    realizationEquiv_mapFlags hK (preservesFlags_pushforward square cover) (killed_iso hj.iso)
      (killed_iso hp.iso) (restrictAdjunction i).unit (restrictAdjunction i).counit
      (isIso_unit square cover) fun _ _ => inferInstance
  obtain ⟨e, he⟩ := overEquiv_pathPullback (restrictSquare square)
    (OpenRestrictionFinitePresentation.preserves (i := i))
    (OpenRestrictionFinitePresentation.preserves (i := j))
    (OpenRestrictionFinitePresentation.preserves (i := p))
    (OpenRestrictionFinitePresentation.preserves (i := q)) hj hp hK hE
  exact ⟨e, ContinuousMap.Homotopic.comp (.refl .fst) he,
    ContinuousMap.Homotopic.comp (.refl .snd) he⟩

end WantedExt.AlgebraicGeometry.CoherentHigherGTheoryWanted
