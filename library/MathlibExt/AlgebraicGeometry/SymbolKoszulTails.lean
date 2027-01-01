/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SymbolKoszulSheaves
public import MathlibExt.AlgebraicGeometry.SymbolShiftComparison
public import MathlibExt.AlgebraicGeometry.SymbolTriangleTransport

/-!
# Comparing the sheaf triangles of the Koszul filtration

Restrict the full comparison to the retained degrees. Its maps on consecutive
tails commute with inclusion and with the quotient onto the bottom term.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open HomologicalComplex DerivedCategory
open _root_.AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.DeligneSymbolModels.FilteredKoszulSource

open FourierMukai RelativeDeterminantPairings CanonicalKoszulDeterminants

-- The model uses these universe-zero derived functors.
set_option linter.concreteInstances false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] HasDerivedCategory.standard

variable [HasDerivedPullbacks.{0}] [HasDerivedPushforwards.{0}]
  [∀ R : CommRingCat.{0}, PreservesFiniteLimits (tilde.functor R)]
  {Z Y : Scheme.{0}} {f : Z ⟶ Y} {m : ℕ} {N : Fin m → Z.Modules}
  {s : ∀ i : Fin m, Γ(N i, ⊤)} {A B : FullSectionKoszul N s}
  {R : CommRingCat.{0}} {a : Spec R ⟶ Y} {P : Presentations f N R a}
  {M M' : TotalTermModel R (fun t ↦ (P t).complex)}
  (S : FilteredKoszulSource f N s A R a P M)
  (T : FilteredKoszulSource f N s B R a P M') (p : ℤ)

/-- For a filtered Koszul source and a degree `i` at least `p`, the map from step `p` of its
filtration to the Koszul complex is the identification of the terms of degree `i`. -/
theorem retained (i : ℤ) (h : p ≤ i) :
    (S.sheafInFull p).f i = eqToHom (S.sheafTerms p i h) :=
  eq_of_heq ((S.sheafInFull_normalized p i h).trans (eqToHom_heq_id_cod _ _ _).symm)

private theorem tail_mono (i : ℤ) : Mono ((S.sheafInFull p).f i) := by
  by_cases h : p ≤ i
  · rw [S.retained p i h]
    infer_instance
  exact ⟨fun _ _ _ ↦ (S.sheafZero p i (lt_of_not_ge h)).eq_of_tgt _ _⟩

private def tailComponent (i : ℤ) : (S.sheaf p).X i ⟶ (T.sheaf p).X i :=
  if h : p ≤ i then (S.sheafInFull p).f i ≫ (A.comparison B).hom.f i ≫
    eqToHom (T.sheafTerms p i h).symm else 0

private theorem tailComponent_inFull (i : ℤ) :
    S.tailComponent T p i ≫ (T.sheafInFull p).f i =
      (S.sheafInFull p).f i ≫ (A.comparison B).hom.f i := by
  by_cases h : p ≤ i
  · simp [tailComponent, h, T.retained p i h]
  exact (S.sheafZero p i (lt_of_not_ge h)).eq_of_src _ _

/-- For two filtered affine presentations on the same subset data, restrict the
full Koszul comparison to the sheaf tails beginning at degree `p`. -/
def tailMap : S.sheaf p ⟶ T.sheaf p where
  f := S.tailComponent T p
  comm' i j _ := by
    have := T.tail_mono p j
    rw [← cancel_mono ((T.sheafInFull p).f j), assoc, ← (T.sheafInFull p).comm,
      ← assoc, tailComponent_inFull, assoc, Hom.comm, assoc, tailComponent_inFull,
      ← Hom.comm_assoc]

@[reassoc]
private theorem tailMap_inFull :
    S.tailMap T p ≫ T.sheafInFull p = S.sheafInFull p ≫ (A.comparison B).hom := by
  ext i : 1
  exact S.tailComponent_inFull T p i

private theorem tail_inclusion :
    S.tailMap T (p + 1) ≫ T.sheafInclusion p = S.sheafInclusion p ≫ S.tailMap T p := by
  have : Mono (T.sheafInFull p) := by
    constructor
    intro W u v e
    ext i : 1
    have := T.tail_mono p i
    exact (cancel_mono _).mp (congrArg (fun k ↦ k.f i) e)
  rw [← cancel_mono (T.sheafInFull p), assoc, T.sheafInclusion_normalized,
    tailMap_inFull, assoc, tailMap_inFull, ← assoc, S.sheafInclusion_normalized]

/-- For a filtered Koszul source, the quotient map of step `p` of its filtration is, in degree `p`,
the map to the Koszul complex followed by the identification of the term of degree `p` with that of
the complex concentrated in this degree. -/
theorem quotient_f :
    (S.sheafQuotient p).f p = (S.sheafInFull p).f p ≫
      (singleObjXSelf (.up ℤ) p (A.cochain.X p)).inv := by
  rw [S.retained p p le_rfl]
  exact (conj_eqToHom_iff_heq _ (𝟙 (A.cochain.X p)) (S.sheafTerms p p le_rfl)
    (single_obj_X_self (.up ℤ) p (A.cochain.X p))).mpr (S.sheafQuotient_normalized p)
    |>.trans (by rw [id_comp]; rfl)

private theorem tail_quotient :
    S.tailMap T p ≫ T.sheafQuotient p = S.sheafQuotient p ≫
      (CochainComplex.singleFunctor Z.Modules p).map ((A.comparison B).hom.f p) := by
  apply to_single_hom_ext
  change ((S.tailMap T p).f p ≫ (T.sheafQuotient p).f p) =
    (S.sheafQuotient p).f p ≫ ((single Z.Modules (.up ℤ) p).map _).f p
  rw [T.quotient_f, S.quotient_f, single_map_f_self, assoc, Iso.inv_hom_id_assoc,
    ← assoc]
  exact congrArg (fun k ↦ k ≫ _) (S.tailComponent_inFull T p p) |>.trans (by rw [assoc])

private def sheafDiagram :
    ShortComplex.mk _ _ (S.sheaf_zero p) ⟶ ShortComplex.mk _ _ (T.sheaf_zero p) :=
  ⟨S.tailMap T (p + 1), S.tailMap T p,
    (CochainComplex.singleFunctor Z.Modules p).map ((A.comparison B).hom.f p),
    S.tail_inclusion T p, S.tail_quotient T p⟩

open AffineDerivedCoefficientModules

section Field

variable {K : Type} [Field K] {b : Spec (.of K) ⟶ Y}
  {U : Presentations f N (.of K) b}
  {D D' : TotalTermModel K (fun t ↦ (U t).complex)}
  (V : FilteredKoszulSource f N s A (.of K) b U D)
  (W : FilteredKoszulSource f N s B (.of K) b U D')

private def tailTriangle (p : ℤ) : V.sheafTriangle p ⟶ W.sheafTriangle p := by
  letI := V.shifts
  let G := derivedPushforward f ⋙ derivedPullback b
  let w := G.mapTriangle.map
    (triangleOfSES.map (V.sheafExact p) (W.sheafExact p) (V.sheafDiagram W p))
  refine ⟨w.hom₁, w.hom₂, w.hom₃, w.comm₁, w.comm₂, ?_⟩
  have h : (W.sheafTriangle p).mor₃ =
      (G.mapTriangle.obj (triangleOfSES (W.sheafExact p))).mor₃ := by
    unfold sheafTriangle
    rw [W.shifts.unique V.shifts]
  rw [h]
  exact w.comm₃

/-- At a field point, a cochain isomorphism between the degree-`p` tails realizes
the comparison if it induces the same cohomology maps in all degrees as the
pushed sheaf tail map under the two specified affine comparisons. -/
@[expose] def Realizes (p : ℤ) (e : (V.coefficient p).complex.cochain ≅
    (W.coefficient p).complex.cochain) : Prop :=
  ∀ i, (DerivedCategory.homologyFunctor _ i).map
      ((V.comparison p).hom ≫
        (derivedPushforward f ⋙ derivedPullback b).map (Q.map (V.tailMap W p)) ≫
        (W.comparison p).inv) =
    (DerivedCategory.homologyFunctor _ i).map ((derivedTilde (.of K)).map (Q.map e.hom))

/-- Over a field, extend an isomorphism realizing the comparison on the tail at
`p + 1`, given a cochain isomorphism of the graded quotients at `p` compatible
in the derived category with the comparison on the single sheaf term. The lift
respects both strict arrows and realizes the specified comparison at `p`. -/
theorem lift_tail (p : ℤ)
    (e : (V.coefficient (p + 1)).complex.cochain ≅ (W.coefficient (p + 1)).complex.cochain)
    (g : (V.gradedCoefficient p).complex.cochain ≅ (W.gradedCoefficient p).complex.cochain)
    (he : V.Realizes W (p + 1) e)
    (hg : (derivedTilde (.of K)).map (Q.map g.hom) ≫ (W.gradedComparison p).hom =
      (V.gradedComparison p).hom ≫ (derivedPushforward f ⋙ derivedPullback b).map
        ((DerivedCategory.singleFunctor Z.Modules p).map ((A.comparison B).hom.f p))) :
    ∃ d : (V.coefficient p).complex.cochain ≅ (W.coefficient p).complex.cochain,
      V.inclusion p ≫ d.hom = e.hom ≫ W.inclusion p ∧
      d.hom ≫ W.quotient p = V.quotient p ≫ g.hom ∧ V.Realizes W p d := by
  refine V.lift_step W p (V.tailTriangle W p) e g he ?_
  intro i
  apply congrArg (DerivedCategory.homologyFunctor _ i).map
  change (V.gradedComparison p).hom ≫ (derivedPushforward f ⋙ derivedPullback b).map
    ((DerivedCategory.singleFunctor Z.Modules p).map ((A.comparison B).hom.f p)) ≫ _ = _
  rw [← assoc, ← hg, assoc, Iso.hom_inv_id, comp_id]

end Field

end MathlibExt.AlgebraicGeometry.DeligneSymbolModels.FilteredKoszulSource
