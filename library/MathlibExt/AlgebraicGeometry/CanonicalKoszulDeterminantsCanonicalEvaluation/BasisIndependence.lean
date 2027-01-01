/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.Cycles

public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.BasisFrames

/-!
# Changing subset bases on a free chart

Over a commutative ring with projective determinant sources, fix the assembly of a bounded
finite-projective complex from shifted subset terms and the normalized exact determinant
comparisons. When the subset terms have free bases, the chart comparison is independent of all
these basis choices.
-/

set_option autoImplicit false
@[expose] public noncomputable section

section

open CategoryTheory CategoryTheory.Limits MathlibExt.AlgebraicGeometry
open BoundedProjectiveDeterminants CanonicalKoszulDeterminants
namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

/-- Keep a multiplicative factor when the sign predicate holds, and invert it otherwise. -/
def signAction (G : Type*) [CommGroup G] (p : Prop) : G →* G := by
  classical
  exact if p then MonoidHom.id G else invMonoidHom

/-- The sign action evaluates to the given group element or its inverse. -/
theorem signAction_apply {G : Type*} [CommGroup G] (p : Prop) [Decidable p] (x : G) :
    signAction G p x = if p then x else x⁻¹ := by by_cases h : p <;> simp [signAction, h]

variable {R : Type} [CommRing R] [ProjectiveSources R]
variable (C : BoundedProjectiveDeterminants.Complex R) (B B' : FreeBases R C)

/-- The unit relating the unsigned top wedges of two term bases in one degree. -/
def wedgeRatio (i : ℤ) := Frame.ratio (atDegree C B i) (atDegree C B' i)

private theorem ratio_degree (i : ℤ) : Frame.ratio (degreeFrame C B i) (degreeFrame C B' i) =
    signAction Rˣ (Even i) (wedgeRatio C B B' i) := by
  rw [signAction_apply]
  apply signed_ratio

/-- The product over an ordered degree list, inverting each odd-degree factor. -/
def signedProduct (u : ℤ → Rˣ) (ds : List ℤ) := (ds.map fun i ↦ signAction Rˣ (Even i) (u i)).prod

/-- Changing term bases multiplies the tensor generator by the signed product of the degree
ratios. -/
theorem ratio_tensorFrame (ds : List ℤ) : Frame.ratio (tensorFrame C B ds) (tensorFrame C B' ds) =
    signedProduct (wedgeRatio C B B') ds := by
  induction ds with
  | nil => exact Frame.ratio_self (Frame.unit R)
  | cons i ds ih =>
    exact (Frame.ratio_tensor (degreeFrame C B i) (degreeFrame C B' i) _ _).trans
      (congrArg₂ (· * ·) (ratio_degree C B B' i) ih)

variable {m : ℕ} (Q : Finset (Fin m) → BoundedProjectiveDeterminants.Complex R)
  (U V : FreeSubsetBases R Q) (E : SumExactSources R Q) (T : TermAssembly R C Q)

/-- The family of unsigned wedge ratios indexed by subset and original cochain degree. -/
abbrev chars (t : Finset (Fin m)) := wedgeRatio (Q t) (U t) (V t)

/-- The ratio of two sum frames is the product of the shifted subset wedge ratios. -/
theorem ratio_sumFrame (i : ℤ) (ss : List (Finset (Fin m))) :
    Frame.ratio (sumFrame Q U i ss) (sumFrame Q V i ss) =
      (ss.map fun t ↦ chars Q U V t (i - subsetDegree t)).prod := by
  induction ss with
  | nil => exact Frame.ratio_self (Frame.unit R)
  | cons t ss ih =>
    exact (Frame.ratio_tensor (atDegree (Q t) (U t) _) (atDegree (Q t) (V t) _) _ _).trans
      (congrArg (chars Q U V t (i - subsetDegree t) * ·) ih)

private theorem ratio_assembledDegree (i : ℤ) : Frame.ratio
    (assembledDegreeFrame C Q U E T i) (assembledDegreeFrame C Q V E T i) =
      signAction Rˣ (Even i) (∏ t, chars Q U V t (i - subsetDegree t)) := by
  classical
  rw [assembledDegreeFrame, assembledDegreeFrame, signed_ratio, Frame.ratio_map,
    ratio_sumFrame, subsets, Finset.prod_map_toList, signAction_apply]

/-- The assembled frame ratio is the signed degree product of all shifted subset ratios. -/
theorem ratio_assembled (ds : List ℤ) : Frame.ratio (assembledFrame C Q U E T ds)
    (assembledFrame C Q V E T ds) = signedProduct (fun i ↦ ∏ t, chars Q U V t
      (i - subsetDegree t)) ds := by
  induction ds with
  | nil => exact Frame.ratio_self (Frame.unit R)
  | cons i ds ih =>
    exact (Frame.ratio_tensor (assembledDegreeFrame C Q U E T i) (assembledDegreeFrame C Q V
      E T i) _ _).trans
      (congrArg₂ (· * ·) (ratio_assembledDegree C Q U V E T i) ih)

private theorem ratio_subsetFrame (t : Finset (Fin m)) : Frame.ratio (subsetFrame Q U t)
    (subsetFrame Q V t) =
    signAction Rˣ (RelativeDeterminantPairings.IsPositive t) (signedProduct (chars Q U V t)
      (degrees R (Q t))) := by
  classical
  rw [subsetFrame, subsetFrame, signed_ratio, ratio_tensorFrame, signAction_apply]

/-- The pairing frame ratio is the product of the signed determinant ratios of the original
subsets. -/
theorem ratio_pairing (ss : List (Finset (Fin m))) : Frame.ratio (pairingFrame Q U ss)
    (pairingFrame Q V ss) =
    (ss.map fun t ↦ signAction Rˣ (RelativeDeterminantPairings.IsPositive t)
      (signedProduct (chars Q U V t) (degrees R (Q t)))).prod := by
  induction ss with
  | nil => exact Frame.ratio_self (Frame.unit R)
  | cons t ss ih =>
    exact (Frame.ratio_tensor (subsetFrame Q U t) (subsetFrame Q V t) _ _).trans
      (congrArg₂ (· * ·) (ratio_subsetFrame Q U V t) ih)

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

end

section

open CategoryTheory CategoryTheory.Limits MathlibExt.AlgebraicGeometry
open BoundedProjectiveDeterminants CanonicalKoszulDeterminants
namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

private theorem subsetDegree_even {m : ℕ} {t : Finset (Fin m)} :
    Even (subsetDegree t) ↔ RelativeDeterminantPairings.IsPositive t := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ t)
  rw [Finset.card_univ, Fintype.card_fin] at h
  have e : subsetDegree t = -((Finset.univ \ t).card : ℤ) := by unfold subsetDegree; omega
  rw [e, even_neg]
  exact_mod_cast (Iff.rfl : Even ((Finset.univ \ t).card) ↔ _)

private theorem shift_action {G : Type} [CommGroup G] {m : ℕ} (t : Finset (Fin m)) (j : ℤ) (u : G) :
    signAction G (Even (j + subsetDegree t)) u = signAction G
      (RelativeDeterminantPairings.IsPositive t)
      (signAction G (Even j) u) := by
  classical
  by_cases h : Even j <;> by_cases k : RelativeDeterminantPairings.IsPositive t <;>
    simp [signAction_apply, Int.even_add, subsetDegree_even, h, k]

variable {R : Type} [CommRing R] [ProjectiveSources R] (C : BoundedProjectiveDeterminants.Complex R)

private theorem ratio_at_zero (B D : FreeBases R C) (i : ℤ) (hi : IsZero (C.cochain.X i)) :
    wedgeRatio C B D i = 1 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  have sub := ModuleCat.subsingleton_of_isZero hi
  have h0 (P : FreeBases R C) : P.rank i = 0 := by
    have h := Module.finrank_eq_card_basis (P.basis i)
    simpa only [Fintype.card_fin, Module.finrank_eq_zero_of_subsingleton R (C.cochain.X i)]
      using h.symm
  have hw {n : ℕ} (hn : n = 0) (b : Module.Basis (Fin n) R (C.cochain.X i)) :
      ExteriorAlgebra.ιMulti R n b = 1 := by subst n; simp
  have eq : (atDegree C D i).vec = (atDegree C B i).vec := Subtype.ext ((hw (h0 D) _).trans
      (hw (h0 B) _).symm)
  apply Units.ext
  change (atDegree C B i).coord (atDegree C D i).vec = 1
  rw [eq, Frame.one]

variable {m : ℕ} (Q : Finset (Fin m) → BoundedProjectiveDeterminants.Complex R)
  (U V : FreeSubsetBases R Q) (E : SumExactSources R Q) (T : TermAssembly R C Q)

omit [ProjectiveSources R] in
private theorem project_include (i : ℤ) (t : Finset (Fin m)) (ss : List (Finset (Fin m)))
    (ht : t ∈ ss)
    (x : (Q t).cochain.X (i - subsetDegree t)) : sumProjection R Q i t ss (sumInclusion R Q
      i t ss x) = x := by
  classical
  induction ss with
  | nil => simp at ht
  | cons u ss ih =>
    by_cases h : u = t
    · subst u
      simp [sumProjection, sumInclusion]
      rfl
    · simp only [sumProjection, h, ↓reduceDIte, sumInclusion]
      exact ih (List.mem_cons.mp ht |>.resolve_left (Ne.symm h))

include T in
omit [ProjectiveSources R] in
private theorem subset_zero (i : ℤ) (t : Finset (Fin m)) (h : IsZero (C.cochain.X i)) :
    IsZero ((Q t).cochain.X (i - subsetDegree t)) := by
  have sub := ModuleCat.subsingleton_of_isZero ((T.termIso i).isZero_iff.mp h)
  have ht : t ∈ subsets m := by simp [subsets]
  have hs := Function.LeftInverse.injective (project_include Q i t (subsets m) ht)
  have sing : Subsingleton ((Q t).cochain.X (i - subsetDegree t)) := hs.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

omit [ProjectiveSources R] in
private theorem signed_degrees (u : ℤ → Rˣ) : signedProduct u (degrees R C) =
    ∏ i ∈ supportFinset C, signAction Rˣ (Even i) (u i) := by
  exact ((Finset.sort_perm_toList (supportFinset C) (· ≤ ·)).map _).prod_eq.trans
    (Finset.prod_map_toList _ _)

include T in
private theorem character_eq (t : Finset (Fin m)) :
    (∏ i ∈ supportFinset C, signAction Rˣ (Even i) (chars Q U V t (i - subsetDegree t))) =
    signAction Rˣ (RelativeDeterminantPairings.IsPositive t) (signedProduct (chars Q U V t)
      (degrees R (Q t))) := by
  classical
  rw [signed_degrees, map_prod]
  apply Finset.prod_bij_ne_one (fun i _ _ ↦ i - subsetDegree t)
  · intro i _ hn
    by_contra h
    have hz : IsZero ((Q t).cochain.X (i - subsetDegree t)) := by
      simpa [supportFinset, support] using h
    exact hn (by rw [chars, ratio_at_zero _ _ _ _ hz, map_one])
  · intro i _ _ j _ _ h
    omega
  · intro j hj hn
    let i := j + subsetDegree t
    have hji : i - subsetDegree t = j := add_sub_cancel_right ..
    have hi : i ∈ supportFinset C := by
      by_contra h
      have hzero : IsZero (C.cochain.X i) := by simpa [supportFinset, support] using h
      have hz := subset_zero C Q T i t hzero
      rw [hji] at hz
      exact hn (by rw [chars, ratio_at_zero _ _ _ _ hz, map_one, map_one])
    refine ⟨i, hi, ?_, hji⟩
    rw [hji, shift_action]
    exact hn
  · intro i _ _
    simpa only [sub_add_cancel] using shift_action t (i - subsetDegree t) (chars Q U V t
      (i - subsetDegree t))

/-- The generator-normalized comparison is independent of all the subset bases on a free chart. -/
theorem chartComparison_independent : chartComparison C Q U E T = chartComparison C Q V E T := by
  unfold chartComparison
  apply congrArg LinearEquiv.toModuleIso
  apply Frame.iso_eq_of_ratio
  rw [ratio_assembled, ratio_pairing, signed_degrees, subsets, Finset.prod_map_toList]
  simp_rw [map_prod]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun t _ ↦ character_eq C Q U V T t

/-- The free-chart comparison has the same generator normalization for every set of subset bases.
-/
theorem chartComparison_all : (chartComparison C Q U E T).hom (assembledVector R C Q E T V) =
    pairingVector R Q V (subsets m) := by
  rw [chartComparison_independent C Q U V E T]
  exact chartComparison_own C Q V E T

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

end
