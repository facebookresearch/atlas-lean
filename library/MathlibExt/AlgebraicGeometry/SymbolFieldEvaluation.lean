/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SymbolDeterminantTransport
public import MathlibExt.AlgebraicGeometry.SymbolScalarIdentity

/-!
# Comparison of canonical evaluations over a field

Work at the identity scalar map. As in
`CanonicalKoszulDeterminantsEvaluationIndependent`, the product projection
has an explicit section and the assembled tensor admits a coordinate taking
value one. Here the two evaluations need not use the same total complex.
-/

public noncomputable section

open CategoryTheory
open _root_.AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants

open BoundedProjectiveDeterminants ProjectiveDeterminantModules
open GlobalBoundedDeterminantModels DeterminantScalarTensorModels
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {m : ℕ} {Q : Finset (Fin m) → Complex K}

private theorem exact_unique (E F : SumExactSources K Q) : E = F := by
  have hp (V W : ModuleCat.{0} K) [Module.Finite K V] [Module.Finite K W]
      (a b : ShortExactDeterminant (LinearMap.snd K V W) (sndSurjective K V W)) : a = b := by
    have h : a.comparison = b.comparison := by
      apply LinearEquiv.toLinearMap_injective
      apply TensorProduct.ext
      ext x y : 2
      let z := ExteriorAlgebra.map (LinearMap.inr K V W) y.val
      have hz : ExteriorAlgebra.map (LinearMap.snd K V W) z = y.val := by
        simp [z, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
      exact Subtype.ext ((a.normalization x y z hz).trans (b.normalization x y z hz).symm)
    cases a
    cases b
    cases h
    rfl
  have h : E.exact = F.exact := by
    funext i t ss
    exact hp _ _ _ _
  cases E
  cases F
  cases h
  rfl

variable {C : Complex K} (E : SumExactSources K Q) (T : TermAssembly K C Q)
  (B : FreeSubsetBases K Q)

private theorem sum_pair (i : ℤ) (ss : List (Finset (Fin m))) :
    sumCoordinate K Q B i ss (sumVector K Q B i ss) = 1 := by
  induction ss with
  | nil => rfl
  | cons t ss ih =>
    change basisCoordinate K ((B t).basis (i - subsetDegree t))
      (basisWedge K _ ((B t).wedge_mem (i - subsetDegree t))) *
        sumCoordinate K Q B i ss (sumVector K Q B i ss) = 1
    rw [coordinate_basisWedge, ih, one_mul]

private theorem coordinate_cast {U V : ModuleCat.{0} K} (h : U = V)
    (k : (U : Type) = V) (x : U) (l : Module.Dual K U) (hl : l x = 1) :
    ∃ f : Module.Dual K V, f (cast k x) = 1 := by
  subst V
  exact ⟨l, hl⟩

private theorem term_coordinate (i : ℤ) :
    ∃ f : Module.Dual K (term K C i), f (assembledTermVector K C Q E T B i) = 1 := by
  let u := termAssemblyDeterminant K C Q E T i
  have h : sumCoordinate K Q B i (subsets m)
      (u.hom (u.inv (sumVector K Q B i (subsets m)))) = 1 := by
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id]
    exact sum_pair B i _
  by_cases hi : Even i
  · simp only [assembledTermVector, dite_eq_left hi]
    exact coordinate_cast (U := ModuleCat.of K (determinantModule K (C.cochain.X i)))
      (by simp [term, hi]) _ _ ((sumCoordinate K Q B i (subsets m)).comp u.hom.hom) h
  · simp only [assembledTermVector, dite_eq_right hi]
    exact coordinate_cast
      (U := ModuleCat.of K (Module.Dual K (determinantModule K (C.cochain.X i))))
      (by simp [term, hi]) _ _ (dualCoordinate K (u.inv (sumVector K Q B i (subsets m)))) h

private theorem tensor_coordinate (is : List ℤ) :
    ∃ f : Module.Dual K (tensorTerms K C is), f (assembledTensorVector K C Q E T B is) = 1 := by
  induction is with
  | nil => exact ⟨LinearMap.id, rfl⟩
  | cons i is ih =>
    obtain ⟨l, hl⟩ := term_coordinate E T B i
    obtain ⟨r, hr⟩ := ih
    refine ⟨TensorProduct.lift (l.smulRight r), ?_⟩
    change l (assembledTermVector K C Q E T B i) * r (assembledTensorVector K C Q E T B is) = 1
    rw [hl, hr, one_mul]

-- The canonical evaluations use universe-zero determinant and scalar sources.
set_option linter.concreteInstances false

variable [AffineDerivedCoefficientModules.HasDerivedScalarExtensions.{0}]
  [proj : ∀ R : CommRingCat.{0}, ProjectiveSources R]
  {I : DeterminantSources} {M N : TotalTermModel K Q}
  (S : CanonicalEvaluation (R₀ := .of K) I Q M.complex M.assembly)
  (U : CanonicalEvaluation (R₀ := .of K) I Q N.complex N.assembly)

private theorem localized_square
    (e : (I.scalar (𝟙 (.of K)) M.complex).target.cochain ≅
      (I.scalar (𝟙 (.of K)) N.complex).target.cochain)
    (h : ∀ i, LinearMap.det (e.hom.f i ≫ ((U.assembly (𝟙 _)).termIso i).hom ≫
      ((S.assembly (𝟙 _)).termIso i).inv).hom = 1)
    (V : ScalarTensorSources (𝟙 (.of K))) :
    (localizedComparison (R₀ := .of K) I Q M.complex S.comparison V).hom =
      (determinantIso K (I.scalar (𝟙 (.of K)) M.complex).target
        (I.scalar (𝟙 (.of K)) N.complex).target e).hom ≫
        (localizedComparison (R₀ := .of K) I Q N.complex U.comparison V).hom := by
  have : ProjectiveSources K := proj (.of K)
  let A := (I.scalar (𝟙 (.of K)) M.complex).target
  let B : FreeSubsetBases K (scalarFamily I (𝟙 (.of K)) Q) := fun _ ↦ fieldBases _
  obtain ⟨l, hl⟩ := tensor_coordinate (K := K) (S.exact (𝟙 _)) (S.assembly (𝟙 _)).toTermAssembly B
    (degrees K A)
  have := determinantObject_invertible K A
  apply ModuleCat.hom_ext
  apply ext_on_vector (K := K) (V := determinantObject K A) l hl
  change (localizedComparison (R₀ := .of K) I Q M.complex S.comparison V).hom
      (assembledVector K A _ (S.exact (𝟙 _)) (S.assembly (𝟙 _)).toTermAssembly B) =
    (localizedComparison (R₀ := .of K) I Q N.complex U.comparison V).hom
      ((determinantIso K A (I.scalar (𝟙 (.of K)) N.complex).target e).hom
        (assembledVector K A _ (S.exact (𝟙 _)) (S.assembly (𝟙 _)).toTermAssembly B))
  have he := assembledVector_transport (K := K) e (S.exact (𝟙 _)) (S.assembly (𝟙 _)).toTermAssembly
    (U.assembly (𝟙 _)).toTermAssembly B h
  rw [he, S.comparison_normalized, exact_unique (S.exact (𝟙 _)) (U.exact (𝟙 _)),
    U.comparison_normalized]

private theorem value_formula (V : ScalarTensorSources (𝟙 (.of K)))
    (A : AdaptedBases K (I.scalar (𝟙 (.of K)) M.complex).target) :
    (scalarPairingComparison I (𝟙 (.of K)) Q V).hom
        (vector (𝟙 (.of K)) (pairingObject K Q) S.value) =
      (localizedComparison (R₀ := .of K) I Q M.complex S.comparison V).hom
        (acyclicTorsion K (I.scalar (𝟙 (.of K)) M.complex).target A) := by
  rw [← S.torsion_normalized (𝟙 _) A]
  simp [localizedComparison]
  rfl

/-- Assume derived scalar extensions and invertible determinants for all
commutative rings in universe zero. For total models over a field in this universe
with the same subset presentations, assume
the first has surjective boundary maps and there is a cochain isomorphism of
determinant one under the literal term identifications in every degree. Then
the two canonical evaluations for the same determinant sources have equal values. -/
theorem CanonicalEvaluation.value_eq_of_det_one
    (a : ∀ i, Function.Surjective (boundaryMap K M.complex i))
    (d : M.complex.cochain ≅ N.complex.cochain)
    (hd : ∀ i, LinearMap.det (d.hom.f i ≫ eqToHom ((N.terms i).trans (M.terms i).symm)).hom = 1) :
    S.value = U.value := by
  have : ProjectiveSources K := proj (.of K)
  let V := identityTensorSources (.of K)
  let e := (identityScalarIso (R := .of K) I M.complex).symm ≪≫ d ≪≫
    identityScalarIso (R := .of K) I N.complex
  have he := localized_det_one (R := .of K) I (S.assembly (𝟙 _)) (U.assembly (𝟙 _)) d hd
  obtain ⟨A⟩ := adaptedBases_nonempty a
  let A' := A.transport (identityScalarIso (R := .of K) I M.complex)
  apply vector_id_injective (R := .of K)
  apply (scalarPairingComparison I (𝟙 (.of K)) Q V).toLinearEquiv.injective
  change (scalarPairingComparison I (𝟙 (.of K)) Q V).hom _ =
    (scalarPairingComparison I (𝟙 (.of K)) Q V).hom _
  rw [value_formula S V A', value_formula U V (A'.transport e), localized_square S U e he V,
    ModuleCat.comp_apply, acyclicTorsion_transport]

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants
