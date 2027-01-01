/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SymbolGradedKoszul
public import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Filtered comparison over a field

Lift the prescribed cohomology isomorphisms one step at a time. In each degree
the difference from the identity factors through the next tail. Nilpotence then
computes the determinant without choosing bases of the tails.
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

variable {K : Type} [Field K]

private theorem nilpotent_step {D : ShortComplex (ModuleCat.{0} K)} (h : D.Exact)
    (u : D.X₁ ⟶ D.X₁) (v : D.X₂ ⟶ D.X₂) (hu : IsNilpotent u.hom)
    (hi : D.f ≫ v = u ≫ D.f) (hq : v ≫ D.g = 0) : IsNilpotent v.hom := by
  obtain ⟨n, hn⟩ := hu
  have hp (k : ℕ) (x : D.X₁) : (v.hom ^ k) (D.f x) = D.f ((u.hom ^ k) x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
      exact congrArg (fun g ↦ g ((u.hom ^ k) x)) hi
  refine ⟨n + 1, ?_⟩
  ext x
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff D).mp h (v x)
    (congrArg (fun g ↦ g x) hq)
  rw [pow_succ, mul_apply_eq_comp, ← hy, hp, hn, LinearMap.zero_apply,
    map_zero, LinearMap.zero_apply]

private theorem det_one {V : ModuleCat.{0} K} [Module.Finite K V]
    (u : V ⟶ V) (h : IsNilpotent (1 - u.hom : Module.End K V)) :
    LinearMap.det u.hom = 1 := by
  have e := LinearMap.eval_charpoly (1 - u.hom : Module.End K V) 1
  rw [h.charpoly_eq_X_pow_finrank] at e
  simpa using e.symm

private theorem transport {U V W W' : ModuleCat.{0} K} (h : V = U)
    (hU : U = W) (hV : V = W') (h' : W' = W) (g : U ⟶ V)
    (hg : LinearMap.det (g ≫ eqToHom h).hom = 1) :
    LinearMap.det ((eqToHom hU.symm ≫ g ≫ eqToHom hV) ≫ eqToHom h').hom = 1 := by
  subst W W'
  simpa using hg

-- The affine tilde hypothesis is fixed by the source type.
set_option linter.concreteInstances false

variable [HasDerivedPullbacks.{0}] [HasDerivedPushforwards.{0}]
  [∀ R : CommRingCat.{0}, PreservesFiniteLimits (tilde.functor R)]
  {Z Y : Scheme.{0}} {f : Z ⟶ Y} {m : ℕ} {N : Fin m → Z.Modules}
  {s : ∀ i : Fin m, Γ(N i, ⊤)} {A B : FullSectionKoszul N s}
  {a : Spec (.of K) ⟶ Y} {P : Presentations f N (.of K) a}
  {M M' : TotalTermModel K (fun t ↦ (P t).complex)}
  (S : FilteredKoszulSource f N s A (.of K) a P M)
  (T : FilteredKoszulSource f N s B (.of K) a P M') (p i : ℤ)

private def identify : (S.coefficient p).complex.cochain.X i ⟶
    (T.coefficient p).complex.cochain.X i :=
  ((S.coefficient p).termIso i).hom ≫ ((T.coefficient p).termIso i).inv

private theorem inclusion_identify :
    (S.inclusion p).f i ≫ S.identify T p i = S.identify T (p + 1) i ≫ (T.inclusion p).f i := by
  rw [← cancel_epi ((S.coefficient (p + 1)).termIso i).inv,
    ← cancel_mono ((T.coefficient p).termIso i).hom]
  simp only [identify, assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, comp_id]
  ext x
  exact (S.inclusion_normalized p i x).trans (T.inclusion_normalized p i x).symm

private theorem identify_quotient :
    S.identify T p i ≫ (T.quotient p).f i =
      (S.quotient p).f i ≫ (S.gradedIso T p).hom.f i := by
  rw [← cancel_epi ((S.coefficient p).termIso i).inv,
    ← cancel_mono ((T.gradedCoefficient p).termIso i).hom, gradedIso_term]
  simp only [identify, assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, comp_id]
  ext x
  exact (T.quotient_normalized p i x).trans (S.quotient_normalized p i x).symm

private def difference (e : (S.coefficient p).complex.cochain ≅
    (T.coefficient p).complex.cochain) :
    (S.coefficient p).complex.cochain.X i ⟶ (S.coefficient p).complex.cochain.X i :=
  𝟙 _ - e.hom.f i ≫ T.identify S p i

private theorem lower
    (e : (S.coefficient (p + 1)).complex.cochain ≅ (T.coefficient (p + 1)).complex.cochain)
    (d : (S.coefficient p).complex.cochain ≅ (T.coefficient p).complex.cochain)
    (he : IsNilpotent (S.difference T (p + 1) i e).hom)
    (hi : S.inclusion p ≫ d.hom = e.hom ≫ T.inclusion p)
    (hq : d.hom ≫ T.quotient p = S.quotient p ≫ (S.gradedIso T p).hom) :
    IsNilpotent (S.difference T p i d).hom := by
  have h := ((shortExact_iff_degreewise_shortExact _).mp (S.coefficientExact p) i).exact
  refine nilpotent_step h _ _ he ?_ ?_
  · change (S.inclusion p).f i ≫ _ = _ ≫ (S.inclusion p).f i
    have e₁ := congrArg (fun k ↦ k.f i) hi
    rw [comp_f, comp_f] at e₁
    rw [difference, difference, comp_sub, sub_comp, comp_id, id_comp, ← assoc, e₁, assoc,
      T.inclusion_identify, assoc]
  · change _ ≫ (S.quotient p).f i = 0
    have e₂ := congrArg (fun k ↦ k.f i) hq
    rw [comp_f, comp_f] at e₂
    erw [difference, sub_comp, id_comp, assoc, T.identify_quotient, ← assoc, e₂,
      S.gradedIso_term, T.gradedIso_term]
    simp only [assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, comp_id, sub_self]

private theorem top_zero (i : ℤ) : IsZero ((S.coefficient 1).complex.cochain.X i) := by
  rw [(S.coefficient 1).terms i]
  have h (t : Finset (Fin m)) : ¬ 1 ≤ subsetDegree t := by
    have := t.card_le_univ
    rw [Fintype.card_fin] at this
    unfold subsetDegree
    omega
  simp only [h, decide_false, List.filter_false]
  have : Subsingleton (sumTerms K (fun t ↦ (P t).complex) i []) :=
    inferInstanceAs (Subsingleton PUnit)
  exact ModuleCat.isZero_of_subsingleton _

private theorem top_complex_zero : IsZero (S.coefficient 1).complex.cochain := by
  rw [IsZero.iff_id_eq_zero]
  ext i : 1
  exact (S.top_zero i).eq_of_src _ _

omit [HasDerivedPullbacks] [HasDerivedPushforwards] in
private theorem tilde_zero (R : CommRingCat.{0}) {C : CochainComplex (ModuleCat.{0} R) ℤ}
    (h : IsZero C) : IsZero ((derivedTilde R).obj (Q.obj C)) := by
  have := Functor.additive_of_iso (derivedTildeFactors R).symm
  exact (Q ⋙ derivedTilde R).map_isZero h

private theorem tails (n : ℕ) :
    ∃ e : (S.coefficient (1 - n)).complex.cochain ≅ (T.coefficient (1 - n)).complex.cochain,
      S.Realizes T (1 - n) e ∧ ∀ i, IsNilpotent (S.difference T (1 - n) i e).hom := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, sub_zero]
    refine ⟨S.top_complex_zero.iso T.top_complex_zero, ?_, ?_⟩
    · intro i
      apply congrArg (DerivedCategory.homologyFunctor _ i).map
      exact (tilde_zero (.of K) S.top_complex_zero).eq_of_src _ _
    · intro i
      rw [(S.top_zero i).eq_of_src (S.difference T _ i _) 0, ModuleCat.hom_zero]
      exact ⟨1, pow_one _⟩
  | succ n ih =>
    rw [show (1 : ℤ) - n = (1 - ↑(n + 1)) + 1 by omega] at ih
    obtain ⟨e, he, hn⟩ := ih
    obtain ⟨d, hi, hq, hd⟩ :=
      S.lift_tail T _ e (S.gradedIso T _) he (S.graded_comparison T _)
    exact ⟨d, hd, fun i ↦ S.lower T _ i e d (hn i) hi hq⟩

include S T in
/-- At a field point, any two filtered Koszul sources with the same subset
presentations have isomorphic total cochain complexes. In every integer
degree the comparison has determinant one under the given term equalities. -/
theorem comparison_det_one :
    ∃ e : M.complex.cochain ≅ M'.complex.cochain, ∀ i : ℤ,
      LinearMap.det (e.hom.f i ≫ eqToHom ((M'.terms i).trans (M.terms i).symm)).hom = 1 := by
  have h := S.tails T (m + 1)
  rw [show (1 : ℤ) - ↑(m + 1) = -↑m by omega] at h
  obtain ⟨d, _, hn⟩ := h
  refine ⟨(eqToIso S.fullCoefficient).symm ≪≫ d ≪≫ eqToIso T.fullCoefficient, ?_⟩
  intro i
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.inv, eqToIso.hom, comp_f, eqToHom_f]
  refine transport (((T.coefficient (-m)).terms i).trans ((S.coefficient (-m)).terms i).symm)
    (congrArg (fun C ↦ C.X i) S.fullCoefficient)
    (congrArg (fun C ↦ C.X i) T.fullCoefficient) _ _ ?_
  apply det_one
  have hi := hn i
  unfold difference identify ListTermModel.termIso at hi
  rw [eqToIso.hom, eqToIso.inv, eqToHom_trans] at hi
  exact hi

end MathlibExt.AlgebraicGeometry.DeligneSymbolModels.FilteredKoszulSource
