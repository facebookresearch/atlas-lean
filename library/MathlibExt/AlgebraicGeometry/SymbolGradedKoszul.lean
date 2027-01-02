/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SymbolKoszulTails

/-!
# Graded comparison of Koszul filtrations

The original shifted summands form a direct sum in the category of cochain
complexes. Their inclusions detect maps even after additive functors, so the
normalization on each summand fixes the affine graded comparison.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category CategoryTheory.Preadditive
open HomologicalComplex DerivedCategory
open _root_.AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.DeligneSymbolModels.FilteredKoszulSource

open FourierMukai RelativeDeterminantPairings CanonicalKoszulDeterminants
open AffineDerivedCoefficientModules

set_option backward.isDefEq.respectTransparency false
attribute [local instance] HasDerivedCategory.standard

section Sums

variable {R : CommRingCat.{0}} {m : ℕ}
  {Q₀ : Finset (Fin m) → BoundedProjectiveDeterminants.Complex R} {i : ℤ}

private theorem sum_ext (ss : List (Finset (Fin m))) (hs : ss.Nodup)
    {M : ModuleCat.{0} R} (f g : sumTerms R Q₀ i ss ⟶ M)
    (h : ∀ t ∈ ss, ModuleCat.ofHom (sumInclusion R Q₀ i t ss) ≫ f =
      ModuleCat.ofHom (sumInclusion R Q₀ i t ss) ≫ g) : f = g := by
  induction ss with
  | nil =>
    have : Subsingleton (sumTerms R Q₀ i []) := inferInstanceAs (Subsingleton PUnit)
    exact (ModuleCat.isZero_of_subsingleton _).eq_of_src _ _
  | cons t ss ih =>
    obtain ⟨ht, hs⟩ := List.nodup_cons.mp hs
    let A := (Q₀ t).cochain.X (i - subsetDegree t)
    let B := sumTerms R Q₀ i ss
    let r : B ⟶ sumTerms R Q₀ i (t :: ss) := ModuleCat.ofHom (LinearMap.inr R A B)
    have hr : r ≫ f = r ≫ g := by
      apply ih hs
      intro u hu
      have ne : t ≠ u := by rintro rfl; contradiction
      have e : ModuleCat.ofHom (sumInclusion R Q₀ i u ss) ≫ r =
          ModuleCat.ofHom (sumInclusion R Q₀ i u (t :: ss)) := by
        rw [sumInclusion, dite_eq_right ne]
        rfl
      rw [← assoc, ← assoc, e]
      exact h u (List.mem_cons_of_mem _ hu)
    have hl := h t (by simp)
    rw [sumInclusion, dite_eq_left rfl] at hl
    ext x
    change A × B at x
    obtain ⟨x, y⟩ := x
    have e : (x, y) = LinearMap.inl R A B x + LinearMap.inr R A B y := by simp
    rw [e, map_add, map_add]
    exact congrArg₂ (· + ·) (congrArg (fun k ↦ k x) hl) (congrArg (fun k ↦ k y) hr)

private theorem projection_self (ss : List (Finset (Fin m))) (t : Finset (Fin m)) (ht : t ∈ ss)
    (x : (Q₀ t).cochain.X (i - subsetDegree t)) :
    sumProjection R Q₀ i t ss (sumInclusion R Q₀ i t ss x) = x := by
  induction ss with
  | nil => simp at ht
  | cons u ss ih =>
    by_cases e : u = t
    · subst u
      rw [sumProjection, sumInclusion, dite_eq_left rfl, dite_eq_left rfl]
      rfl
    rw [sumProjection, sumInclusion, dite_eq_right e, dite_eq_right e]
    exact ih ((List.mem_cons.mp ht).resolve_left (Ne.symm e))

private theorem projection_other (ss : List (Finset (Fin m))) (t u : Finset (Fin m))
    (htu : t ≠ u) (x : (Q₀ t).cochain.X (i - subsetDegree t)) :
    sumProjection R Q₀ i u ss (sumInclusion R Q₀ i t ss x) = 0 := by
  induction ss with
  | nil => simp [sumProjection]
  | cons v ss ih =>
    by_cases h : v = t
    · subst v
      rw [sumProjection, sumInclusion, dite_eq_right htu, dite_eq_left rfl]
      exact map_zero (sumProjection R Q₀ i u ss)
    by_cases e : v = u
    · subst v
      rw [sumProjection, sumInclusion, dite_eq_left rfl, dite_eq_right h]
      rfl
    rw [sumProjection, sumInclusion, dite_eq_right e, dite_eq_right h]
    exact ih

end Sums

-- The filtered sources fix the derived functors and tilde in universe zero.
set_option linter.concreteInstances false

variable [HasDerivedPullbacks.{0}] [HasDerivedPushforwards.{0}]
  [∀ R : CommRingCat.{0}, PreservesFiniteLimits (tilde.functor R)]
  {Z Y : Scheme.{0}} {f : Z ⟶ Y} {m : ℕ} {N : Fin m → Z.Modules}
  {s : ∀ i : Fin m, Γ(N i, ⊤)} {A B : FullSectionKoszul N s}
  {R : CommRingCat.{0}} {a : Spec R ⟶ Y} {P : Presentations f N R a}
  {M M' : TotalTermModel R (fun t ↦ (P t).complex)}
  (S : FilteredKoszulSource f N s A R a P M)
  (T : FilteredKoszulSource f N s B R a P M') (p : ℤ)

private abbrev piece (P : Presentations f N R a) (t : Finset (Fin m)) :=
  (P t).complex.cochain⟦-subsetDegree t⟧

private abbrev indices (m : ℕ) (p : ℤ) :=
  (subsets m).filter (fun t ↦ subsetDegree t = p)

private theorem piece_degree (P : Presentations f N R a) (t : Finset (Fin m)) (i : ℤ) :
    (piece P t).X i = (P t).complex.cochain.X (i - subsetDegree t) := by
  rw [sub_eq_add_neg]
  rfl

private def incl (t : Finset (Fin m)) (h : subsetDegree t = p) :
    piece P t ⟶ (S.gradedCoefficient p).complex.cochain := by
  subst p
  exact S.originalInclusion t

private theorem incl_f (t : Finset (Fin m)) (h : subsetDegree t = p) (i : ℤ) :
    (S.incl p t h).f i =
      eqToHom (piece_degree P t i) ≫
        ModuleCat.ofHom (sumInclusion R (fun u ↦ (P u).complex) i t (indices m p)) ≫
          ((S.gradedCoefficient p).termIso i).inv := by
  subst p
  rw [← cancel_mono ((S.gradedCoefficient (subsetDegree t)).termIso i).hom,
    assoc, assoc, Iso.inv_hom_id, comp_id]
  exact (conj_eqToHom_iff_heq _ _ (piece_degree P t i) rfl).mpr
    (S.originalInclusion_normalized t i) |>.trans (by simp)

private theorem incl_ext (i : ℤ) {V : ModuleCat.{0} R}
    {g k : (S.gradedCoefficient p).complex.cochain.X i ⟶ V}
    (h : ∀ t ht, (S.incl p t ht).f i ≫ g = (S.incl p t ht).f i ≫ k) : g = k := by
  rw [← cancel_epi ((S.gradedCoefficient p).termIso i).inv]
  apply sum_ext (R := R) (indices m p)
    (List.Nodup.filter _ (Finset.nodup_toList _))
  intro t ht
  have he : subsetDegree t = p := by simpa [indices, subsets] using ht
  have e := h t he
  rw [incl_f, assoc, assoc, assoc, assoc, cancel_epi] at e
  exact e

private theorem incl_term (t : Finset (Fin m)) (h : subsetDegree t = p) (i : ℤ) :
    (S.incl p t h).f i ≫ ((S.gradedCoefficient p).termIso i).hom ≫
      ((T.gradedCoefficient p).termIso i).inv = (T.incl p t h).f i := by
  rw [S.incl_f, T.incl_f]
  simp only [assoc, Iso.inv_hom_id_assoc]

/-- The graded complexes at integer degree `p` of two filtered sources with common
subset presentations are isomorphic via the literal identifications of their terms. -/
def gradedIso : (S.gradedCoefficient p).complex.cochain ≅
    (T.gradedCoefficient p).complex.cochain :=
  Hom.isoOfComponents (fun i ↦ (S.gradedCoefficient p).termIso i ≪≫
    ((T.gradedCoefficient p).termIso i).symm) (by
      intro i j _
      apply S.incl_ext p i
      intro t ht
      dsimp only [Iso.trans_hom, Iso.symm_hom]
      rw [← assoc, incl_term, Hom.comm, Hom.comm_assoc, incl_term])

/-- In the ordered subset coordinates the comparison of the two graded complexes
at `p` is the identity in every cochain degree `i`. -/
theorem gradedIso_term (i : ℤ) :
    (S.gradedIso T p).hom.f i =
      ((S.gradedCoefficient p).termIso i).hom ≫ ((T.gradedCoefficient p).termIso i).inv :=
  by rfl

/-- The comparison of graded complexes takes each original shifted summand
in the first presentation to the same shifted summand in the second. -/
@[reassoc]
theorem originalInclusion_gradedIso (t : Finset (Fin m)) :
    S.originalInclusion t ≫ (S.gradedIso T (subsetDegree t)).hom = T.originalInclusion t := by
  ext i : 1
  exact S.incl_term T _ t rfl i

private def projTerm (t : Finset (Fin m)) (i : ℤ) :
    (S.gradedCoefficient p).complex.cochain.X i ⟶ (piece P t).X i :=
  ((S.gradedCoefficient p).termIso i).hom ≫
    ModuleCat.ofHom (sumProjection R (fun u ↦ (P u).complex) i t (indices m p)) ≫
      eqToHom (piece_degree P t i).symm

private theorem incl_projTerm (t : Finset (Fin m)) (h : subsetDegree t = p) (i : ℤ) :
    (S.incl p t h).f i ≫ S.projTerm p t i = 𝟙 _ := by
  rw [incl_f, projTerm]
  simp only [assoc, Iso.inv_hom_id_assoc]
  have e : ModuleCat.ofHom (sumInclusion R (fun u ↦ (P u).complex) i t (indices m p)) ≫
      ModuleCat.ofHom (sumProjection R (fun u ↦ (P u).complex) i t (indices m p)) = 𝟙 _ := by
    ext x
    exact projection_self (R := R) (Q₀ := fun u ↦ (P u).complex) (i := i)
      _ _ (by simp [indices, subsets, h]) x
  rw [← assoc (ModuleCat.ofHom _), e, id_comp, eqToHom_trans, eqToHom_refl]

private theorem incl_projTerm_other (t u : Finset (Fin m)) (h : subsetDegree t = p)
    (hne : t ≠ u) (i : ℤ) : (S.incl p t h).f i ≫ S.projTerm p u i = 0 := by
  rw [incl_f, projTerm]
  simp only [assoc, Iso.inv_hom_id_assoc]
  have e : ModuleCat.ofHom (sumInclusion R (fun v ↦ (P v).complex) i t (indices m p)) ≫
      ModuleCat.ofHom (sumProjection R (fun v ↦ (P v).complex) i u (indices m p)) = 0 := by
    ext x
    exact projection_other (R := R) (Q₀ := fun v ↦ (P v).complex) (i := i) _ _ _ hne x
  rw [← assoc (ModuleCat.ofHom _), e, zero_comp, comp_zero]

private def proj (t : Finset (Fin m)) :
    (S.gradedCoefficient p).complex.cochain ⟶ piece P t where
  f := S.projTerm p t
  comm' i j _ := by
    apply S.incl_ext p i
    intro u h
    rw [Hom.comm_assoc, ← assoc]
    by_cases hu : u = t
    · subst u
      rw [incl_projTerm, incl_projTerm, id_comp, comp_id]
    rw [incl_projTerm_other _ p _ _ _ hu, incl_projTerm_other _ p _ _ _ hu, comp_zero, zero_comp]

private theorem decomposition :
    ∑ t : GradedSubsets m p, S.proj p t.val ≫ S.incl p t.val t.property = 𝟙 _ := by
  ext i : 1
  change (HomologicalComplex.eval _ _ i).map _ = _
  rw [Functor.map_sum]
  apply S.incl_ext p i
  intro t ht
  rw [comp_sum, Finset.sum_eq_single (⟨t, ht⟩ : GradedSubsets m p)]
  · change _ ≫ S.projTerm p t i ≫ _ = _
    rw [← assoc, incl_projTerm, id_comp, id_f, comp_id]
  · intro u _ hu
    change _ ≫ S.projTerm p u.val i ≫ _ = _
    rw [← assoc, incl_projTerm_other _ _ _ _ _ (fun e ↦ hu (Subtype.ext e.symm)), zero_comp]
  · simp

private theorem originalSingle_eq (t : Finset (Fin m)) :
    S.originalSingle t = T.originalSingle t := by
  apply Iso.ext
  apply HomologicalComplex.to_single_hom_ext
  exact eq_of_heq ((S.originalSingle_normalized t).trans (T.originalSingle_normalized t).symm)

/-- After tilde, the graded comparison of two filtered sources at any integer
degree agrees with the pushed and pulled comparison of the sheaf terms under
the given graded identifications. Both sources have the same presentations. -/
theorem graded_comparison :
    (derivedTilde R).map (Q.map (S.gradedIso T p).hom) ≫ (T.gradedComparison p).hom =
      (S.gradedComparison p).hom ≫ (derivedPushforward f ⋙ derivedPullback a).map
        ((DerivedCategory.singleFunctor Z.Modules p).map ((A.comparison B).hom.f p)) := by
  have := Functor.additive_of_iso (derivedTildeFactors R).symm
  have e := congrArg (Q ⋙ derivedTilde R).map (S.decomposition p)
  rw [CategoryTheory.Functor.map_id, Functor.map_sum] at e
  dsimp only [Functor.comp_obj] at e
  rw [← id_comp ((derivedTilde R).map _ ≫ _), ← id_comp ((S.gradedComparison p).hom ≫ _),
    ← e, sum_comp, sum_comp]
  refine Finset.sum_congr rfl ?_
  rintro ⟨t, rfl⟩ _
  rw [Functor.map_comp, assoc, assoc]
  apply congrArg (_ ≫ ·)
  change (derivedTilde R).map (Q.map (S.originalInclusion t)) ≫ _ =
    (derivedTilde R).map (Q.map (S.originalInclusion t)) ≫ _
  have h := S.graded_normalized t
  rw [S.shifts.unique T.shifts, S.originalSingle_eq T t] at h
  rw [← assoc, ← Functor.map_comp, ← Functor.map_comp, originalInclusion_gradedIso,
    ← assoc ((derivedTilde R).map (Q.map (S.originalInclusion t))), T.graded_normalized,
    h, assoc, assoc, ← (derivedPushforward f ⋙ derivedPullback a).map_comp
      ((DerivedCategory.singleFunctor Z.Modules _).map (A.inclusion t)),
    ← (DerivedCategory.singleFunctor Z.Modules _).map_comp, A.inclusion_comparison B]

end MathlibExt.AlgebraicGeometry.DeligneSymbolModels.FilteredKoszulSource
