/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.BasisFrames
public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.Cycles

/-!
# Bases of the assembled terms

For a bounded complex of finite projectives with a fixed term assembly, free bases of the
shifted subset terms give bases of the total terms. With the normalized exact determinant
comparisons and projective determinant sources, their top wedges and signed tensor vectors are
the prescribed assembled generators.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
    MathlibExt.AlgebraicGeometry
open BoundedProjectiveDeterminants CanonicalKoszulDeterminants BoundedScalarDeterminants
    ProjectiveDeterminantModules
open scoped TensorProduct
namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

variable {R : Type} [CommRing R] {m : ℕ} (Q : Finset (Fin m) →
    BoundedProjectiveDeterminants.Complex R)
  (B : FreeSubsetBases R Q)

/-- The sum of the shifted basis ranks in one total degree, in subset order. -/
def sumRank (i : ℤ) : List (Finset (Fin m)) → ℕ
  | [] => 0
  | t::ss => (B t).rank (i - subsetDegree t) + sumRank i ss

/-- The basis of the ordered term sum formed by concatenating the subset bases. -/
def sumBasis (i : ℤ) : (ss : List (Finset (Fin m))) → Module.Basis (Fin (sumRank Q B i ss)) R
    (sumTerms R Q i ss)
  | [] => (Module.Basis.empty PUnit : Module.Basis (Fin 0) R PUnit)
  | t::ss => (((B t).basis (i - subsetDegree t)).prod (sumBasis i ss)).reindex finSumFinEquiv

/-- The top wedge of a finite ordered basis as an element of the determinant module. -/
def basisTop {M : Type} [AddCommGroup M] [Module R M] {n : ℕ} (b : Module.Basis
    (Fin n) R M) : determinantModule R M :=
  basisWedge R b (by
    simp only [determinantSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]
    exact wedge_omega _)

private theorem top_map {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {n : ℕ}
    (e : M ≃ₗ[R] N) (b : Module.Basis (Fin n) R M) : determinantEquiv e (basisTop b) = basisTop
      (b.map e) := by
  apply Subtype.ext
  exact ExteriorAlgebra.map_apply_ιMulti e.toLinearMap _

/-- The top wedge of the concatenated product basis is the product of the included wedges. -/
theorem append_wedge {K : Type} [CommRing K] {M N : ModuleCat.{0} K} {a b : ℕ}
    (p : Module.Basis (Fin a) K M) (q : Module.Basis (Fin b) K N) :
    ExteriorAlgebra.ιMulti K (a + b) ((p.prod q).reindex finSumFinEquiv) =
      ExteriorAlgebra.map (LinearMap.inl K M N) (ExteriorAlgebra.ιMulti K a p) *
      ExteriorAlgebra.map (LinearMap.inr K M N) (ExteriorAlgebra.ιMulti K b q) := by
  rw [ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.map_apply_ιMulti,
    ExteriorAlgebra.ιMulti_mul_ιMulti]
  apply congrArg (ExteriorAlgebra.ιMulti K _)
  funext j
  exact Fin.addCases (fun _ ↦ by simp [Module.Basis.reindex_apply, Module.Basis.prod_apply])
    (fun _ ↦ by simp [Module.Basis.reindex_apply, Module.Basis.prod_apply]) j

private theorem top_cons {M N : ModuleCat.{0} R} [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] {k l : ℕ} (b : Module.Basis (Fin k) R M)
      (c : Module.Basis (Fin l) R N)
    (F : ShortExactDeterminant (LinearMap.snd R M N) (sndSurjective R M N)) :
    F.comparison ((determinantEquiv (fstKernelEquiv R M N) (basisTop b)) ⊗ₜ[R] basisTop c) =
      basisTop ((b.prod c).reindex finSumFinEquiv) := by
  apply Subtype.ext
  let k := fstKernelEquiv R M N
  let z := ExteriorAlgebra.map (LinearMap.inr R M N) (basisTop c).val
  have hz : ExteriorAlgebra.map (LinearMap.snd R M N) z = (basisTop c).val := by
    simp [z, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  rw [F.normalization _ _ z hz]
  change ExteriorAlgebra.map _ (ExteriorAlgebra.map k.toLinearMap (basisTop b).val) * z = _
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  exact (append_wedge b c).symm

variable (E : SumExactSources R Q)

private theorem sumDet_on_basis (i : ℤ) (ss : List (Finset (Fin m))) :
    (sumDeterminant R Q E i ss).hom (basisTop (sumBasis Q B i ss)) = sumVector R Q B i ss := by
  induction ss with
  | nil =>
    let b : Fin 0 → PUnit := (Module.Basis.empty PUnit : Module.Basis (Fin 0) R PUnit)
    exact (congrArg (DeterminantZeroUnits.augmentation R (ModuleCat.of R PUnit))
      (ExteriorAlgebra.ιMulti_zero_apply b)).trans (map_one _)
  | cons t ss ih =>
    let b := (B t).basis (i - subsetDegree t)
    let c := sumBasis Q B i ss
    let k := fstKernelEquiv R ((Q t).cochain.X (i - subsetDegree t)) (sumTerms R Q i ss)
    let F := E.exact i t ss
    let d := sumDeterminant R Q E i ss
    have hv := F.comparison.symm_apply_eq.mpr (top_cons b c F).symm
    let e := tensorIso (determinantEquiv k.symm).toModuleIso d
    change e.hom (F.comparison.symm (basisTop ((b.prod c).reindex finSumFinEquiv))) = _
    rw [hv]
    exact congrArg₂ (TensorProduct.tmul R) ((determinantEquiv k).symm_apply_apply (basisTop b)) ih

variable (C : BoundedProjectiveDeterminants.Complex R) (T : TermAssembly R C Q)

/-- The concatenated subset basis transported back to the original cochain term. -/
def assembledBasis (i : ℤ) := (sumBasis Q B i (subsets m)).map (T.termIso i).symm.toLinearEquiv

/-- Free bases of all total terms obtained from the given term assembly. -/
def assembledFree : FreeBases R C where
  rank i := sumRank Q B i (subsets m)
  basis i := assembledBasis Q B C T i
  wedge_mem _ := (basisTop _).property

private theorem assembledTop (i : ℤ) :
    (termAssemblyDeterminant R C Q E T i).hom (basisTop (assembledBasis Q B C T i)) =
      sumVector R Q B i (subsets m) := by
  let e := (T.termIso i).toLinearEquiv
  let b := sumBasis Q B i (subsets m)
  change (sumDeterminant R Q E i (subsets m)).hom ((determinantEquiv e) (basisTop
    (b.map e.symm))) = _
  rw [← top_map]
  exact (congrArg (sumDeterminant R Q E i (subsets m)).hom ((determinantEquiv e).apply_symm_apply
    _)).trans
    (sumDet_on_basis Q B E i (subsets m))

/-- Two normalized frames on a module coincide if they have the same generator. -/
theorem Frame.ext_vec {L : ModuleCat.{0} R} (a b : Frame L) (hv : a.vec = b.vec) : a = b := by
  have hf := Frame.coord_unique a b.coord (hv ▸ b.one)
  cases a; cases b; dsimp only at hv hf; subst_vars; rfl

variable [ProjectiveSources R]

/-- The signed frame of the concatenated basis equals the frame obtained by the exact-sequence
comparisons. -/
theorem assembledBasis_frame (i : ℤ) : degreeFrame C (assembledFree Q B C T) i =
    assembledDegreeFrame C Q B E T i := by
  have h : (sumFrame Q B i (subsets m)).map (termAssemblyDeterminant R C Q E T i).symm =
      atDegree C (assembledFree Q B C T) i := by
    apply Frame.ext_vec
    exact (termAssemblyDeterminant R C Q E T i).toLinearEquiv.symm_apply_eq.mpr
      ((sum_vec Q B i _).trans (assembledTop Q B E C T i).symm)
  exact congrArg (signedFrame (L := term R C i) (p := Even i) (P := detLine (C.cochain.X i))
    (fun hi ↦ by simp [term, hi, detLine]) (fun hi ↦ by simp [term, hi, dualLine, detLine])) h.symm

/-- The ordered tensor of the concatenated term bases is the normalized assembled tensor. -/
theorem assembledBasis_vectors (ds : List ℤ) : tensorVector R C (assembledFree Q B C T) ds =
    assembledTensorVector R C Q E T B ds := by
  induction ds with
  | nil => rfl
  | cons i ds ih =>
    exact congrArg₂ (TensorProduct.tmul R)
      ((degree_vec C (assembledFree Q B C T) i).symm.trans
        ((congrArg Frame.vec (assembledBasis_frame Q B E C T i)).trans (assembledDegree_vec
          C Q B E T i))) ih

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction
