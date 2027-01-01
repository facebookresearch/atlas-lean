/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_Algebra_associated_discr_norm_jacobianDet_of_square_presentation.lean`,
`P2M/Sol/S_Algebra_associated_discr_norm_jacobianDet_of_square_presentation.lean`,
`Theorems/Thm_Algebra_isUnit_det_dual_mul_of_bijective.lean`,
`P2M/Sol/S_Algebra_isUnit_det_dual_mul_of_bijective.lean`,
`Theorems/Thm_Algebra_det_dual_mul_mul_eq_norm_mul_det.lean`,
`P2M/Sol/S_Algebra_det_dual_mul_mul_eq_norm_mul_det.lean`,
`Theorems/Thm_Algebra_exists_dual_bijective_mul_and_trace_eq_jacobianDet_mul_of_square_
presentation.lean`,
`P2M/Sol/S_Algebra_exists_dual_bijective_mul_and_trace_eq_jacobianDet_mul_of_square_
presentation.lean`,
`Theorems/Thm_Algebra_trace_eq_dual_lmul_of_bijective_rTensor.lean`,
`P2M/Sol/S_Algebra_trace_eq_dual_lmul_of_bijective_rTensor.lean`,
`Theorems/Thm_Algebra_lmul_bezoutian_eq_jacobianDet.lean`,
`P2M/Sol/S_Algebra_lmul_bezoutian_eq_jacobianDet.lean`,
`Theorems/Thm_MvPolynomial_lmul_eq_pderiv_of_tmul_one_sub_one_tmul_eq_sum_mul.lean`,
`P2M/Sol/S_MvPolynomial_lmul_eq_pderiv_of_tmul_one_sub_one_tmul_eq_sum_mul.lean`,
`Theorems/Thm_MvPolynomial_exists_tmul_one_sub_one_tmul_eq_sum_mul.lean`,
`P2M/Sol/S_MvPolynomial_exists_tmul_one_sub_one_tmul_eq_sum_mul.lean`,
`Theorems/Thm_Algebra_bijective_rTensor_dual_bezoutian_of_square_presentation.lean`,
`P2M/Sol/S_Algebra_bijective_rTensor_dual_bezoutian_of_square_presentation.lean`,
`Theorems/Thm_Algebra_bijective_rTensor_dual_bezoutian_of_isAlgClosed.lean`,
`P2M/Sol/S_Algebra_bijective_rTensor_dual_bezoutian_of_isAlgClosed.lean`,
`Theorems/Thm_Algebra_tmul_one_mul_bezoutian_eq_one_tmul_mul.lean`,
`P2M/Sol/S_Algebra_tmul_one_mul_bezoutian_eq_one_tmul_mul.lean`,
`Theorems/Thm_Algebra_bijective_rTensor_dual_bezoutian_of_forall_field.lean`,
`P2M/Sol/S_Algebra_bijective_rTensor_dual_bezoutian_of_forall_field.lean`,
`Theorems/Thm_LinearMap_bijective_of_forall_bijective_baseChange_quotient_maximal.lean`,
`P2M/Sol/S_LinearMap_bijective_of_forall_bijective_baseChange_quotient_maximal.lean`,
`Theorems/Thm_IsArtinianRing_nonempty_quotient_pow_algEquiv_localization_atPrime.lean`,
`P2M/Sol/S_IsArtinianRing_nonempty_quotient_pow_algEquiv_localization_atPrime.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style. The localization step reuses
`MvPolynomial.exists_algEquiv_localization_atPrime_mvPowerSeries_quotient_apply_mk`.
-/

module

public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.Continuity
import MathlibExt.RingTheory.MvPowerSeries.ArtinianLocalization
import MathlibExt.RingTheory.MvPowerSeries.TateDeterminant
import MathlibExt.RingTheory.NormTrace.DetDual
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Discriminant and Jacobian determinant for a square presentation

Let `R` be a Noetherian domain and `A` a finite free `R`-algebra presented as
`R[X₁, …, Xₘ] ⧸ (f₁, …, fₘ)`. Then the discriminant of any basis of `A` is
associated to the norm of the image of the Jacobian determinant
`det (∂fᵢ/∂Xⱼ)` of the presenting equations.
-/

namespace JacobianSquarePresentation.ArtinianQuotientPow

open scoped TensorProduct

section

private theorem main (A : Type*) [CommRing A] [IsArtinianRing A] (𝔫 : Ideal A) [h𝔫 : 𝔫.IsMaximal]
    (N : ℕ) (hN : (Ideal.jacobson (⊥ : Ideal A)) ^ N = ⊥) :
    Nonempty ((A ⧸ 𝔫 ^ N) ≃ₐ[A] Localization.AtPrime 𝔫) := by
  classical
  let f : A →ₐ[A] Localization.AtPrime 𝔫 := Algebra.ofId A _
  have hf : Function.Surjective f := IsArtinianRing.localization_surjective 𝔫.primeCompl _
  have hcomax : ∀ s : A, s ∉ 𝔫 → Ideal.span {s} ⊔ 𝔫 ^ N = ⊤ := by
    intro s hs
    apply Ideal.sup_pow_eq_top
    have hlt : 𝔫 < Ideal.span {s} ⊔ 𝔫 := by
      refine lt_of_le_of_ne le_sup_right fun h => hs ?_
      rw [h]
      exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self s)
    exact h𝔫.out.2 _ hlt
  have hker : RingHom.ker f = 𝔫 ^ N := by
    ext a
    rw [RingHom.mem_ker]
    change algebraMap A (Localization.AtPrime 𝔫) a = 0 ↔ _
    rw [IsLocalization.map_eq_zero_iff 𝔫.primeCompl]
    constructor
    · rintro ⟨⟨s, hs⟩, hsa⟩
      have h1 : (1 : A) ∈ Ideal.span {s} ⊔ 𝔫 ^ N := by rw [hcomax s hs]; trivial
      obtain ⟨u, hu, n, hn, hun⟩ := Submodule.mem_sup.1 h1
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hu
      have : a = a * n := by
        calc a = a * (c * s + n) := by rw [hun, mul_one]
          _ = c * (s * a) + a * n := by ring
          _ = a * n := by rw [hsa, mul_zero, zero_add]
      rw [this]
      exact Ideal.mul_mem_left _ _ hn
    · intro ha
      let T : Finset (Ideal A) := (IsArtinianRing.setOfPred_isMaximal_finite A).toFinset.erase 𝔫
      have hT : ∀ M ∈ T, M.IsMaximal ∧ M ≠ 𝔫 := fun M hM => by
        rw [Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hM
        exact ⟨hM.2, hM.1⟩
      have hcop : IsCoprime (∏ M ∈ T, M ^ N) 𝔫 := by
        refine IsCoprime.prod_left fun M hM => ?_
        refine IsCoprime.pow_left ?_
        rw [Ideal.isCoprime_iff_sup_eq]
        exact (hT M hM).1.coprime_of_ne h𝔫 (hT M hM).2
      rw [Ideal.isCoprime_iff_sup_eq] at hcop
      have h1 : (1 : A) ∈ (∏ M ∈ T, M ^ N) ⊔ 𝔫 := by rw [hcop]; trivial
      obtain ⟨s, hs, n, hn, hsn⟩ := Submodule.mem_sup.1 h1
      have hs𝔫 : s ∉ 𝔫 := fun h => h𝔫.ne_top ((Ideal.eq_top_iff_one _).2
          (by rw [← hsn]; exact Ideal.add_mem _ h hn))
      refine ⟨⟨s, hs𝔫⟩, ?_⟩
      have hall : (∏ M ∈ T, M ^ N) * 𝔫 ^ N ≤ Ideal.jacobson (⊥ : Ideal A) ^ N := by
        have hprod : (∏ M ∈ T, M ^ N) * 𝔫 ^ N = (∏ M ∈ insert 𝔫 T, M) ^ N := by
          rw [Finset.prod_insert (Finset.notMem_erase 𝔫 _), mul_pow, Finset.prod_pow, mul_comm]
        rw [hprod]
        refine Ideal.pow_right_mono ?_ N
        refine le_trans Ideal.prod_le_inf ?_
        rw [Ideal.jacobson]
        refine le_sInf fun J hJ => Finset.inf_le ?_
        rw [Finset.mem_insert]
        by_cases hJ𝔫 : J = 𝔫
        · exact Or.inl hJ𝔫
        · refine Or.inr ?_
          rw [Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          exact ⟨hJ𝔫, hJ.2⟩
      have hmem : s * a ∈ Ideal.jacobson (⊥ : Ideal A) ^ N := hall (Ideal.mul_mem_mul hs ha)
      rw [hN, Ideal.mem_bot] at hmem
      simpa using hmem
  exact ⟨(Ideal.quotientEquivAlgOfEq A hker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hf)⟩

end

private theorem solution
    (A : Type*) [CommRing A] [IsArtinianRing A] (𝔫 : Ideal A) [𝔫.IsMaximal]
    (N : ℕ) (hN : (Ideal.jacobson (⊥ : Ideal A)) ^ N = ⊥) :
    Nonempty ((A ⧸ 𝔫 ^ N) ≃ₐ[A] Localization.AtPrime 𝔫) :=
  main A 𝔫 N hN
end JacobianSquarePresentation.ArtinianQuotientPow

namespace JacobianSquarePresentation.BijectiveBaseChange

open scoped TensorProduct

private theorem solution
    {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
        [Module.Free R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Free R N] (f : M →ₗ[R] N)
    (h : ∀ (𝔪 : Ideal R) [𝔪.IsMaximal], Function.Bijective (f.baseChange (R ⧸ 𝔪))) :
    Function.Bijective f := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton M := Module.subsingleton R M
    have : Subsingleton N := Module.subsingleton R N
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  let bM := Module.Free.chooseBasis R M
  let bN := Module.Free.chooseBasis R N
  obtain ⟨𝔪₀, h𝔪₀⟩ := Ideal.exists_maximal R
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex R M) = Fintype.card
      (Module.Free.ChooseBasisIndex R N) := by
    have := h𝔪₀
    let e := LinearEquiv.ofBijective (f.baseChange (R ⧸ 𝔪₀)) (h 𝔪₀)
    have h1 := e.finrank_eq
    rw [Module.finrank_eq_card_basis (Algebra.TensorProduct.basis (R ⧸ 𝔪₀) bM),
      Module.finrank_eq_card_basis (Algebra.TensorProduct.basis (R ⧸ 𝔪₀) bN)] at h1
    exact h1
  let σ : Module.Free.ChooseBasisIndex R N ≃ Module.Free.ChooseBasisIndex R M :=
      (Fintype.equivOfCardEq hcard).symm
  let bN' : Module.Basis (Module.Free.ChooseBasisIndex R M) R N := bN.reindex σ
  let A := LinearMap.toMatrix bM bN' f
  suffices hdet : IsUnit A.det by
    exact (LinearEquiv.ofIsUnitDet hdet).bijective
  by_contra hndet
  obtain ⟨𝔪, h𝔪, hmem⟩ := exists_max_ideal_of_mem_nonunits hndet
  have := h𝔪
  have hzero : (A.map (algebraMap R (R ⧸ 𝔪))).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem]
    exact hmem
  have hA : LinearMap.toMatrix (Algebra.TensorProduct.basis (R ⧸ 𝔪) bM)
      (Algebra.TensorProduct.basis (R ⧸ 𝔪) bN')
      (f.baseChange (R ⧸ 𝔪)) = A.map (algebraMap R (R ⧸ 𝔪)) := LinearMap.toMatrix_baseChange _ _ _ _
  have hunit : IsUnit (LinearMap.toMatrix (Algebra.TensorProduct.basis (R ⧸ 𝔪) bM)
      (Algebra.TensorProduct.basis (R ⧸ 𝔪) bN')
      (f.baseChange (R ⧸ 𝔪))).det := by
    have := LinearEquiv.isUnit_det (LinearEquiv.ofBijective (f.baseChange (R ⧸ 𝔪)) (h 𝔪))
      (Algebra.TensorProduct.basis (R ⧸ 𝔪) bM) (Algebra.TensorProduct.basis (R ⧸ 𝔪) bN')
    exact this
  rw [hA, hzero] at hunit
  exact not_isUnit_zero hunit
end JacobianSquarePresentation.BijectiveBaseChange

namespace JacobianSquarePresentation.BezoutianField

open scoped TensorProduct

universe u

namespace SchejaStorch

open TensorProduct

section general

variable {R : Type*} [CommRing R] {m : ℕ} (f : Fin m → MvPolynomial (Fin m) R)
  (a : Fin m → Fin m → MvPolynomial (Fin m) R ⊗[R] MvPolynomial (Fin m) R)
  (S : Type*) [CommRing S] [Algebra R S]

abbrev Q := MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range f)

noncomputable def theta : Module.Dual R (Q f) →ₗ[R] Q f where
  toFun φ := Algebra.TensorProduct.lid R (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range f))
        (LinearMap.rTensor (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range f)) φ
          (Algebra.TensorProduct.map
              (Ideal.Quotient.mkₐ R (Ideal.span (Set.range f)))
                  (Ideal.Quotient.mkₐ R (Ideal.span (Set.range f)))
            (Matrix.det (Matrix.of a))))
  map_add' φ ψ := by simp [LinearMap.rTensor_add]
  map_smul' r φ := by simp [LinearMap.rTensor_smul]

noncomputable def mapP : MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin m) S :=
  MvPolynomial.mapAlgHom (Algebra.ofId R S)

@[scoped simp] private lemma mapP_X (j : Fin m) : mapP (m := m) S (MvPolynomial.X j : MvPolynomial
    (Fin m)
    R) = MvPolynomial.X j := by
  simp [mapP]

noncomputable def fS : Fin m → MvPolynomial (Fin m) S := fun i => mapP S (f i)

noncomputable def psi : MvPolynomial (Fin m) R ⊗[R] MvPolynomial (Fin m) R →ₐ[R]
    MvPolynomial (Fin m) S ⊗[S] MvPolynomial (Fin m) S :=
  Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.includeLeft (R := S) (S := R) (A := MvPolynomial (Fin m) S)
      (B := MvPolynomial (Fin m) S)).comp (mapP S))
    (((Algebra.TensorProduct.includeRight (R := S) (A := MvPolynomial (Fin m) S)
      (B := MvPolynomial (Fin m) S)).restrictScalars R).comp (mapP S))
    (fun _ _ => Commute.all _ _)

@[scoped simp] private lemma psi_tmul (p q : MvPolynomial (Fin m) R) :
    psi (m := m) S (p ⊗ₜ q) = mapP S p ⊗ₜ mapP S q := by
  simp [psi]

noncomputable def aS : Fin m → Fin m → MvPolynomial (Fin m) S ⊗[S] MvPolynomial (Fin m) S :=
  fun i j => psi S (a i j)

private lemma det_aS : Matrix.det (Matrix.of (aS a S)) = psi S (Matrix.det (Matrix.of a)) := by
  rw [AlgHom.map_det]
  rfl

private lemma bezout_aS
    (ha : ∀ i, f i ⊗ₜ[R] (1 : MvPolynomial (Fin m) R) - (1 : MvPolynomial (Fin m) R) ⊗ₜ[R] f i =
      ∑ j, a i j * (MvPolynomial.X j ⊗ₜ[R] 1 - 1 ⊗ₜ[R] MvPolynomial.X j)) :
    ∀ i, fS f S i ⊗ₜ[S] (1 : MvPolynomial (Fin m) S) - (1 : MvPolynomial (Fin m) S) ⊗ₜ[S] fS f S i =
      ∑ j, aS a S i j * (MvPolynomial.X j ⊗ₜ[S] 1 - 1 ⊗ₜ[S] MvPolynomial.X j) := by
  intro i
  have := congrArg (psi S) (ha i)
  simpa [map_sub, map_sum, map_mul, fS, aS] using this

noncomputable def iota : Q f →ₐ[R] Q (fS f S) :=
  Ideal.quotientMapₐ _ (mapP S) (by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨i, rfl⟩)

@[scoped simp] private lemma iota_mk (p : MvPolynomial (Fin m) R) :
    iota f S (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (mapP S p) := rfl

noncomputable def deltaFwd : S ⊗[R] Q f →ₐ[S] Q (fS f S) :=
  Algebra.TensorProduct.lift (Algebra.ofId S _) (iota f S) (fun _ _ => Commute.all _ _)

@[scoped simp] private lemma deltaFwd_tmul (s : S) (x : Q f) : deltaFwd f S (s ⊗ₜ x) = s • iota f S
    x := by
  simp [deltaFwd, ← Algebra.smul_def]

noncomputable def evalX : MvPolynomial (Fin m) S →ₐ[S] S ⊗[R] Q f :=
  MvPolynomial.aeval fun j => (1 : S) ⊗ₜ[R] Ideal.Quotient.mk (Ideal.span (Set.range f))
      (MvPolynomial.X j)

private lemma evalX_mapP (p : MvPolynomial (Fin m) R) :
    evalX f S (mapP S p) = (1 : S) ⊗ₜ[R] Ideal.Quotient.mk (Ideal.span (Set.range f)) p := by
  suffices h : ((evalX f S).restrictScalars R).comp (mapP S) =
      (Algebra.TensorProduct.includeRight).comp (Ideal.Quotient.mkₐ R (Ideal.span (Set.range f)))
          from
    congr($h p)
  apply MvPolynomial.algHom_ext
  intro j
  simp [evalX]

noncomputable def deltaInv : Q (fS f S) →ₐ[S] S ⊗[R] Q f :=
  Ideal.Quotient.liftₐ _ (evalX f S) (by
    intro p hp
    have hle : Ideal.span (Set.range (fS f S)) ≤ RingHom.ker (evalX f S) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have h0 : Ideal.Quotient.mk (Ideal.span (Set.range f)) (f i) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
      simp [fS, evalX_mapP, h0]
    exact hle hp)

@[scoped simp] private lemma deltaInv_mk (p : MvPolynomial (Fin m) S) :
    deltaInv f S (Ideal.Quotient.mk _ p) = evalX f S p := rfl

lemma deltaFwd_comp_deltaInv : (deltaFwd f S).comp (deltaInv f S) = AlgHom.id S _ := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro j
  simp [evalX]

lemma deltaInv_comp_deltaFwd : (deltaInv f S).comp (deltaFwd f S) = AlgHom.id S _ := by
  apply Algebra.TensorProduct.ext
  · exact Subsingleton.elim _ _
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro j
    simp [evalX]

noncomputable def delta : S ⊗[R] Q f ≃ₐ[S] Q (fS f S) :=
  AlgEquiv.ofAlgHom (deltaFwd f S) (deltaInv f S) (deltaFwd_comp_deltaInv f S)
      (deltaInv_comp_deltaFwd f S)

lemma isBaseChange : IsBaseChange S (iota f S).toLinearMap :=
  IsBaseChange.of_equiv (delta f S).toLinearEquiv fun x => by simp [delta]

private lemma finite_baseChange [Module.Finite R (Q f)] : Module.Finite S (Q (fS f S)) :=
  Module.Finite.equiv (delta f S).toLinearEquiv

private lemma key (φ : Module.Dual R (Q f)) (φ' : Module.Dual S (Q (fS f S)))
    (h : ∀ p : MvPolynomial (Fin m) R, φ' (Ideal.Quotient.mk _ (mapP S p)) =
        algebraMap R S (φ (Ideal.Quotient.mk _ p)))
    (z : MvPolynomial (Fin m) R ⊗[R] MvPolynomial (Fin m) R) :
    Algebra.TensorProduct.lid S (Q (fS f S)) (LinearMap.rTensor (Q (fS f S)) φ'
        (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ S (Ideal.span (Set.range (fS f S))))
          (Ideal.Quotient.mkₐ S (Ideal.span (Set.range (fS f S)))) (psi S z)))
      = iota f S (Algebra.TensorProduct.lid R (Q f) (LinearMap.rTensor (Q f) φ
        (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R (Ideal.span (Set.range f)))
          (Ideal.Quotient.mkₐ R (Ideal.span (Set.range f))) z))) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul p q =>
    simp [h]

variable [Module.Free R (Q f)] [Module.Finite R (Q f)]

noncomputable def gamma : S ⊗[R] Module.Dual R (Q f) ≃ₗ[S] Module.Dual S (Q (fS f S)) :=
  (isBaseChange f S).toDualBaseChange

private lemma gamma_tmul (φ : Module.Dual R (Q f)) (x : Q f) :
    gamma f S (1 ⊗ₜ φ) (iota f S x) = algebraMap R S (φ x) := by
  have := (isBaseChange f S).toDualBaseChange_tmul 1 φ x
  simpa [gamma] using this

private lemma square :
    (delta f S).toLinearEquiv.toLinearMap ∘ₗ (theta f a).baseChange S
      = (theta (fS f S) (aS a S)) ∘ₗ (gamma f S).toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro s φ
  have hk := key f S φ (gamma f S (1 ⊗ₜ φ)) (fun p => gamma_tmul f S φ (Ideal.Quotient.mk _ p))
    (Matrix.det (Matrix.of a))
  have hs : s ⊗ₜ[R] φ = s • ((1 : S) ⊗ₜ[R] φ) := by simp [TensorProduct.smul_tmul']
  rw [hs, map_smul, map_smul]
  congr 1
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.baseChange_tmul,
    AlgEquiv.toLinearEquiv_apply]
  change deltaFwd f S (1 ⊗ₜ theta f a φ) = _
  rw [deltaFwd_tmul, one_smul]
  change iota f S (theta f a φ) = theta (fS f S) (aS a S) (gamma f S (1 ⊗ₜ φ))
  simp only [theta, LinearMap.coe_mk, AddHom.coe_mk]
  rw [det_aS]
  exact hk.symm

private lemma bijective_iff :
    Function.Bijective (theta (fS f S) (aS a S)) ↔ Function.Bijective ((theta f a).baseChange S) :=
        by
  have hsq := square f a S
  have hfun : ⇑(theta (fS f S) (aS a S)) = (delta f S).toLinearEquiv ∘ (theta f a).baseChange S ∘
      (gamma f S).symm := by
    funext ω
    have := congr($hsq ((gamma f S).symm ω))
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearEquiv.apply_symm_apply] at this
    simpa using this.symm
  rw [hfun, EquivLike.comp_bijective, EquivLike.bijective_comp]

end general

private lemma bijective_of_bijective_baseChange {k : Type*} (K : Type*) [Field k] [Field K]
    [Algebra k K] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (T : V →ₗ[k] W) (h : Function.Bijective (T.baseChange K)) : Function.Bijective T := by
  rw [← Module.FaithfullyFlat.lTensor_bijective_iff_bijective k K T,
      ← LinearMap.baseChange_eq_lTensor]
  exact h

end SchejaStorch
open scoped JacobianSquarePresentation.BezoutianField.SchejaStorch

open SchejaStorch in
private theorem solution
    (R : Type u) [CommRing R] {m : ℕ} (f : Fin m → MvPolynomial (Fin m) R)
    [Module.Finite R (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range f))]
    [Module.Free R (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range f))]
    (a : Fin m → Fin m → MvPolynomial (Fin m) R ⊗[R] MvPolynomial (Fin m) R)
    (ha : ∀ i, f i ⊗ₜ[R] (1 : MvPolynomial (Fin m) R) - (1 : MvPolynomial (Fin m) R) ⊗ₜ[R] f i =
      ∑ j, a i j * (MvPolynomial.X j ⊗ₜ[R] 1 - 1 ⊗ₜ[R] MvPolynomial.X j))
    (hfield : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Fin m → MvPolynomial (Fin m) K)
      [Module.Finite K (MvPolynomial (Fin m) K ⧸ Ideal.span (Set.range g))]
      (b : Fin m → Fin m → MvPolynomial (Fin m) K ⊗[K] MvPolynomial (Fin m) K),
      (∀ i, g i ⊗ₜ[K] (1 : MvPolynomial (Fin m) K) - (1 : MvPolynomial (Fin m) K) ⊗ₜ[K] g i =
        ∑ j, b i j * (MvPolynomial.X j ⊗ₜ[K] 1 - 1 ⊗ₜ[K] MvPolynomial.X j)) →
      Function.Bijective (fun φ : Module.Dual K (MvPolynomial (Fin m) K ⧸ Ideal.span
          (Set.range g)) =>
      Algebra.TensorProduct.lid K (MvPolynomial (Fin m) K ⧸ Ideal.span (Set.range g))
        (LinearMap.rTensor (MvPolynomial (Fin m) K ⧸ Ideal.span (Set.range g)) φ
          (Algebra.TensorProduct.map
              (Ideal.Quotient.mkₐ K (Ideal.span (Set.range g)))
                  (Ideal.Quotient.mkₐ K (Ideal.span (Set.range g)))
            (Matrix.det (Matrix.of b)))))) :
    Function.Bijective (fun φ : Module.Dual R (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range f)) =>
      Algebra.TensorProduct.lid R (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range f))
        (LinearMap.rTensor (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range f)) φ
          (Algebra.TensorProduct.map
              (Ideal.Quotient.mkₐ R (Ideal.span (Set.range f)))
                  (Ideal.Quotient.mkₐ R (Ideal.span (Set.range f)))
            (Matrix.det (Matrix.of a))))) := by
  change Function.Bijective (theta f a)
  apply JacobianSquarePresentation.BijectiveBaseChange.solution
  intro 𝔪 _
  let := Ideal.Quotient.field 𝔪
  rw [← bijective_iff f a (R ⧸ 𝔪)]
  have : Module.Finite (R ⧸ 𝔪) (Q (fS f (R ⧸ 𝔪))) := finite_baseChange f (R ⧸ 𝔪)
  apply bijective_of_bijective_baseChange (AlgebraicClosure (R ⧸ 𝔪))
  rw [← bijective_iff (fS f (R ⧸ 𝔪)) (aS a (R ⧸ 𝔪)) (AlgebraicClosure (R ⧸ 𝔪))]
  have : Module.Finite (AlgebraicClosure (R ⧸ 𝔪))
      (Q (fS (fS f (R ⧸ 𝔪)) (AlgebraicClosure (R ⧸ 𝔪)))) := finite_baseChange _ _
  exact hfield (AlgebraicClosure (R ⧸ 𝔪)) (fS (fS f (R ⧸ 𝔪)) (AlgebraicClosure (R ⧸ 𝔪)))
    (aS (aS a (R ⧸ 𝔪)) (AlgebraicClosure (R ⧸ 𝔪)))
    (bezout_aS _ _ _ (bezout_aS f a (R ⧸ 𝔪) ha))
end JacobianSquarePresentation.BezoutianField

namespace JacobianSquarePresentation.BezoutianTmul

open scoped TensorProduct

section

private theorem adjugate_mulVec_mulVec {n : Type*} [Fintype n] [DecidableEq n] {S : Type*}
    [CommRing S] (A : Matrix n n S) (v : n → S) : A.adjugate.mulVec (A.mulVec v) = A.det • v := by
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul]
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply, Finset.sum_ite_eq, ite_mul]

private theorem map_det_mul_map_eq_zero {R P B : Type*} [CommRing R] [CommRing P] [Algebra R P]
    [Semiring B] [Algebra R B] (π : P ⊗[R] P →ₐ[R] B) {m : ℕ} (x f : Fin m → P)
    (a : Fin m → Fin m → P ⊗[R] P) (ha : ∀ i, f i ⊗ₜ[R] (1 : P) - (1 : P) ⊗ₜ[R] f i = ∑ j,
    a i j * (x j ⊗ₜ[R] 1 - 1 ⊗ₜ[R] x j)) (hf : ∀ i, π (f i ⊗ₜ[R] (1 : P) - (1 : P) ⊗ₜ[R] f i) = 0)
    (j : Fin m) : π (Matrix.det (Matrix.of a)) * π (x j ⊗ₜ[R] 1 - 1 ⊗ₜ[R] x j) = 0 := by
  classical
  have hmat : (Matrix.of a).mulVec (fun j => x j ⊗ₜ[R] (1 : P) - 1 ⊗ₜ[R] x j) =
      fun i => f i ⊗ₜ[R] 1 - 1 ⊗ₜ[R] f i := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact (ha i).symm
  have hcramer : Matrix.det (Matrix.of a) * (x j ⊗ₜ[R] (1 : P) - 1 ⊗ₜ[R] x j) =
      ∑ i, (Matrix.of a).adjugate j i * (f i ⊗ₜ[R] 1 - 1 ⊗ₜ[R] f i) := by
    have h := congrArg (fun v => v j) (adjugate_mulVec_mulVec (Matrix.of a)
        (fun j => x j ⊗ₜ[R] (1 : P) - 1 ⊗ₜ[R] x j))
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [← h, hmat]
    rfl
  rw [← map_mul, hcramer, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_mul, hf, mul_zero]

private theorem balanced_of_adjoin {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (Δ : A ⊗[R] A) (S : Set A) (hS : Algebra.adjoin R S = ⊤)
    (hgen : ∀ x ∈ S, (x ⊗ₜ[R] (1 : A)) * Δ = ((1 : A) ⊗ₜ[R] x) * Δ)
        (s : A) :
    (s ⊗ₜ[R] (1 : A)) * Δ = ((1 : A) ⊗ₜ[R] s) * Δ := by
  have hs : s ∈ Algebra.adjoin R S := by rw [hS]; exact Algebra.mem_top
  induction hs using Algebra.adjoin_induction with
  | mem x hx => exact hgen x hx
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  | add x y _ _ hx hy =>
    rw [TensorProduct.add_tmul, TensorProduct.tmul_add, add_mul, add_mul, hx, hy]
  | mul x y _ _ hx hy =>
    have e1 : ((x * y) ⊗ₜ[R] (1 : A)) = (x ⊗ₜ[R] (1 : A)) * (y ⊗ₜ[R] (1 : A)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    have e2 : ((1 : A) ⊗ₜ[R] (x * y)) = ((1 : A) ⊗ₜ[R] x) * ((1 : A) ⊗ₜ[R] y) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [e1, e2, mul_assoc, hy, ← mul_assoc, mul_comm (x ⊗ₜ[R] (1 : A)), mul_assoc, hx, ← mul_assoc,
      mul_comm ((1 : A) ⊗ₜ[R] y) ((1 : A) ⊗ₜ[R] x)]

end

private theorem solution
    (R : Type*) [CommRing R] {m : ℕ} (f : Fin m → MvPolynomial (Fin m) R)
    (a : Fin m → Fin m → MvPolynomial (Fin m) R ⊗[R] MvPolynomial (Fin m) R)
    (ha : ∀ i, f i ⊗ₜ[R] (1 : MvPolynomial (Fin m) R) - (1 : MvPolynomial (Fin m) R) ⊗ₜ[R] f i =
      ∑ j, a i j * (MvPolynomial.X j ⊗ₜ[R] 1 - 1 ⊗ₜ[R] MvPolynomial.X j))
    (s : MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range f)) :
    (s ⊗ₜ[R] (1 : MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range f))) *
        Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R (Ideal.span (Set.range f)))
          (Ideal.Quotient.mkₐ R (Ideal.span (Set.range f))) (Matrix.det (Matrix.of a)) =
      ((1 : MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range f)) ⊗ₜ[R] s) *
        Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R (Ideal.span (Set.range f)))
          (Ideal.Quotient.mkₐ R (Ideal.span (Set.range f))) (Matrix.det (Matrix.of a)) := by
  classical
  refine balanced_of_adjoin _
    (Set.range fun j : Fin m => (Ideal.Quotient.mk (Ideal.span (Set.range f)) (MvPolynomial.X j)))
    ?_ ?_ s
  · rw [eq_top_iff]
    rintro y -
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hp : p ∈ Algebra.adjoin R (Set.range (MvPolynomial.X : Fin m → MvPolynomial (Fin m) R)) :=
        by
      rw [MvPolynomial.adjoin_range_X]; exact Algebra.mem_top
    have hrange : (Set.range fun j : Fin m => (Ideal.Quotient.mk (Ideal.span (Set.range f))
        (MvPolynomial.X j))) = (Ideal.Quotient.mkₐ R (Ideal.span (Set.range f))) ''
        Set.range (MvPolynomial.X : Fin m →
            MvPolynomial (Fin m) R) := by
      ext y; simp [Ideal.Quotient.mkₐ_eq_mk]
    rw [hrange, ← AlgHom.map_adjoin]
    exact ⟨p, hp, rfl⟩
  · rintro _ ⟨j, rfl⟩
    have h := map_det_mul_map_eq_zero
      (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R (Ideal.span (Set.range f)))
          (Ideal.Quotient.mkₐ R (Ideal.span (Set.range f))))
      MvPolynomial.X f a ha (fun i => ?_) j
    · rw [map_sub, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul] at h
      simp only [map_one, Ideal.Quotient.mkₐ_eq_mk] at h ⊢
      linear_combination h
    · rw [map_sub, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
      simp only [map_one, Ideal.Quotient.mkₐ_eq_mk]
      have hfi : Ideal.Quotient.mk (Ideal.span (Set.range f)) (f i) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
      rw [hfi, TensorProduct.zero_tmul, TensorProduct.tmul_zero, sub_self]
end JacobianSquarePresentation.BezoutianTmul

namespace JacobianSquarePresentation.BezoutianAlgClosed

open scoped TensorProduct

universe u

private theorem _root_.JacobianSquarePresentation.lid_rTensor_comp_mulLeft
    (R : Type*) [CommRing R] (A : Type*) [CommRing A] [Algebra R A]
    (Δ : A ⊗[R] A) (hbal : ∀ s : A, (s ⊗ₜ[R] (1 : A)) * Δ = ((1 : A) ⊗ₜ[R] s) * Δ)
    (φ : Module.Dual R A) (s : A) :
    Algebra.TensorProduct.lid R A (LinearMap.rTensor A (φ.comp (LinearMap.mulLeft R s)) Δ) =
      s * Algebra.TensorProduct.lid R A (LinearMap.rTensor A φ Δ) := by
  have h2 : ∀ z : A ⊗[R] A, LinearMap.rTensor A (LinearMap.mulLeft R s) z = (s ⊗ₜ[R] (1 : A)) *
      z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  have h3 : ∀ z : A ⊗[R] A, ((1 : A) ⊗ₜ[R] s) * z = LinearMap.lTensor A (LinearMap.mulLeft R s)
      z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  have h4 : ∀ w : R ⊗[R] A, Algebra.TensorProduct.lid R A
      (LinearMap.lTensor R (LinearMap.mulLeft R s) w) = s * Algebra.TensorProduct.lid R A w := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul r x => simp [Algebra.TensorProduct.lid_tmul]
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  have h5 : LinearMap.rTensor A φ (LinearMap.lTensor A (LinearMap.mulLeft R s) Δ) =
      LinearMap.lTensor R (LinearMap.mulLeft R s) (LinearMap.rTensor A φ Δ) := by
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
        LinearMap.comp_apply]
  rw [LinearMap.rTensor_comp, LinearMap.comp_apply, h2, hbal, h3, h5, h4]

section

variable {K : Type u} [Field K]

section Frame
variable {A : Type u} [CommRing A] [Algebra K A] (Δ : A ⊗[K] A)

noncomputable def thetaₗ : Module.Dual K A →ₗ[K] A where
  toFun φ := Algebra.TensorProduct.lid K A (LinearMap.rTensor A φ Δ)
  map_add' φ ψ := by simp [LinearMap.rTensor_add]
  map_smul' c φ := by simp [LinearMap.rTensor_smul]

private theorem thetaₗ_apply (φ : Module.Dual K A) : thetaₗ (K := K) Δ φ =
    Algebra.TensorProduct.lid K A
    (LinearMap.rTensor A φ Δ) := rfl

private theorem apply_thetaₗ (ε : A →ₗ[K] K) (φ : Module.Dual K A) :
    ε (thetaₗ (K := K) Δ φ) = φ (Algebra.TensorProduct.rid K K A (LinearMap.lTensor A ε Δ)) := by
  rw [thetaₗ_apply]
  induction Δ using TensorProduct.inductionOn with
  | tmul x y => simp [Algebra.TensorProduct.lid_tmul, Algebra.TensorProduct.rid_tmul, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem thetaₗ_comp_mulLeft (hbal : ∀ s : A, (s ⊗ₜ[K] (1 : A)) * Δ = ((1 : A) ⊗ₜ[K] s) * Δ)
    (φ : Module.Dual K A) (s : A) : thetaₗ (K := K) Δ (φ.comp (LinearMap.mulLeft K s)) = s * thetaₗ
        (K := K) Δ φ :=
  lid_rTensor_comp_mulLeft K A Δ hbal φ s

private theorem bijective_thetaₗ_of_injective [FiniteDimensional K A]
    (hinj : Function.Injective (thetaₗ (K := K) Δ)) : Function.Bijective (thetaₗ (K := K) Δ) := by
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj⟩
  exact Subspace.dual_finrank_eq

private theorem injective_thetaₗ_of_forall_factor
    (hbal : ∀ s : A, (s ⊗ₜ[K] (1 : A)) * Δ = ((1 : A) ⊗ₜ[K] s) * Δ)
    {ι : Type*} [Finite ι] (𝔫 : ι → Ideal A) (N : ℕ)
    (hcrt : Function.Bijective (RingHom.pi fun i => Ideal.Quotient.mk (𝔫 i ^ N)))
    (hloc : ∀ (i : ι) (χ : Module.Dual K A), (∀ x ∈ 𝔫 i ^ N, χ x = 0) → thetaₗ (K := K) Δ χ = 0 →
        χ = 0) :
    Function.Injective (thetaₗ (K := K) Δ) := by
  classical
  have := Fintype.ofFinite ι
  set π : A →+* ((i : ι) → A ⧸ 𝔫 i ^ N) := RingHom.pi fun i => Ideal.Quotient.mk (𝔫 i ^ N) with hπ
  have hsurj := hcrt.2
  choose e he using fun i => hsurj (Pi.single i 1)
  have hπe : ∀ i j, Ideal.Quotient.mk (𝔫 j ^ N) (e i) =
      Pi.single (M := fun j => A ⧸ 𝔫 j ^ N) i 1 j := fun i j => congrFun (he i) j
  have hsum : ∑ i, e i = 1 := by
    apply hcrt.1
    rw [map_sum, map_one]
    funext j
    simp only [Finset.sum_apply, Pi.one_apply, hπ, RingHom.pi_apply, hπe]
    rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
    simp
  have hekill : ∀ i, ∀ x ∈ 𝔫 i ^ N, e i * x = 0 := by
    intro i x hx
    apply hcrt.1
    rw [map_mul, map_zero, he]
    funext j
    simp only [Pi.mul_apply, Pi.zero_apply, hπ, RingHom.pi_apply]
    by_cases hij : j = i
    · subst hij; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, mul_zero]
    · simp [hij]
  intro φ φ' hφφ'
  rw [← sub_eq_zero] at hφφ' ⊢
  rw [← map_sub] at hφφ'
  set χ := φ - φ' with hχ
  have hvan : ∀ i, ∀ x ∈ 𝔫 i ^ N, (χ.comp (LinearMap.mulLeft K (e i))) x = 0 := fun i x hx => by
    simp [hekill i x hx]
  have hψ0 : ∀ i, χ.comp (LinearMap.mulLeft K (e i)) = 0 := fun i =>
    hloc i _ (hvan i) (by rw [thetaₗ_comp_mulLeft Δ hbal, hφφ', mul_zero])
  have hdecomp : χ = ∑ i, χ.comp (LinearMap.mulLeft K (e i)) := by
    ext x
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← map_sum, ← Finset.sum_mul, hsum, one_mul]
  rw [hdecomp]
  exact Finset.sum_eq_zero fun i _ => hψ0 i

end Frame

section Socle
variable {m : ℕ}

private theorem apply_mk_det_ne_zero (q : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin m) K))
    (f : Fin m → MvPowerSeries (Fin m) K) (hf : ∀ i, f i = ∑ j, q i j * MvPowerSeries.X j)
    [Module.Finite K (MvPowerSeries (Fin m) K ⧸ Ideal.span (Set.range f))]
    (l : (MvPowerSeries (Fin m) K ⧸ Ideal.span (Set.range f)) →ₗ[K] K)
    (hl : Function.Bijective ((LinearMap.mul K (MvPowerSeries (Fin m) K ⧸ Ideal.span
        (Set.range f))).compr₂ l)) :
    l (Ideal.Quotient.mk (Ideal.span (Set.range f)) q.det) ≠ 0 := by
  classical
  obtain ⟨hs0, hsJ⟩ := MvPowerSeries.quotient_mk_det_mem_of_ne_bot q f hf
  set s := Ideal.Quotient.mk (Ideal.span (Set.range f)) q.det with hs
  have hkill : ∀ φ : MvPowerSeries (Fin m) K, MvPowerSeries.constantCoeff φ = 0 →
      s * Ideal.Quotient.mk (Ideal.span (Set.range f)) φ = 0 := by
    intro φ hφ
    by_contra hne
    have hmem := hsJ (Ideal.span {s * Ideal.Quotient.mk (Ideal.span (Set.range f)) φ})
      (by rwa [Ne, Ideal.span_singleton_eq_bot])
    rw [Ideal.mem_span_singleton'] at hmem
    obtain ⟨t, ht⟩ := hmem
    obtain ⟨t', rfl⟩ := Ideal.Quotient.mk_surjective t
    have hu : IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range f)) (1 - t' * φ)) := by
      refine (MvPowerSeries.isUnit_iff_constantCoeff.mpr ?_).map _
      rw [map_sub, map_one, map_mul, hφ, mul_zero, sub_zero]
      exact isUnit_one
    apply hs0
    have h1 : s * Ideal.Quotient.mk (Ideal.span (Set.range f)) (1 - t' * φ) = 0 := by
      rw [map_sub, map_one, mul_sub, mul_one, map_mul, sub_eq_zero]
      calc s = Ideal.Quotient.mk _ t' * (s * Ideal.Quotient.mk _ φ) := ht.symm
        _ = s * (Ideal.Quotient.mk _ t' * Ideal.Quotient.mk _ φ) := by ring
    exact hu.mul_left_eq_zero.mp h1
  intro hl0
  apply hs0
  apply hl.1
  refine LinearMap.ext fun r => ?_
  obtain ⟨φ, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [LinearMap.compr₂_apply, LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.mul_apply',
      zero_mul, map_zero]
  have hC : ∀ c : K, s * Ideal.Quotient.mk (Ideal.span (Set.range f))
      (MvPowerSeries.C c) = c • s := by
    intro c
    have h1 : (c • s : MvPowerSeries (Fin m) K ⧸ Ideal.span (Set.range f)) =
        algebraMap K (MvPowerSeries (Fin m) K ⧸ Ideal.span (Set.range f)) c * s :=
            Algebra.smul_def c s
    rw [h1, mul_comm]
    change _ = Ideal.Quotient.mk _ (algebraMap K (MvPowerSeries (Fin m) K) c) * s
    congr 2
  have hsplit : s * Ideal.Quotient.mk (Ideal.span (Set.range f)) φ =
      MvPowerSeries.constantCoeff φ • s := by
    have hφ : φ = MvPowerSeries.C (MvPowerSeries.constantCoeff φ) +
        (φ - MvPowerSeries.C (MvPowerSeries.constantCoeff φ)) := by ring
    conv_lhs => rw [hφ]
    rw [map_add, mul_add, hC, hkill (φ - MvPowerSeries.C (MvPowerSeries.constantCoeff φ))
        (by simp), add_zero]
  rw [hsplit, map_smul, hl0, smul_zero]

end Socle

section Local
variable {m : ℕ} (g : Fin m → MvPolynomial (Fin m) K)
  (b : Fin m → Fin m → MvPolynomial (Fin m) K ⊗[K] MvPolynomial (Fin m) K)

local notation "P" => MvPolynomial (Fin m) K
local notation "A" => MvPolynomial (Fin m) K ⧸ Ideal.span (Set.range g)

noncomputable def Δb : A ⊗[K] A :=
  Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K (Ideal.span (Set.range g)))
      (Ideal.Quotient.mkₐ K (Ideal.span (Set.range g)))
    (Matrix.det (Matrix.of b))

noncomputable def evR (ξ : Fin m → K) : MvPolynomial (Fin m) K ⊗[K] MvPolynomial (Fin m) K →ₐ[K]
    MvPolynomial (Fin m) K :=
  (Algebra.TensorProduct.lmul' (S := MvPolynomial (Fin m) K) K).comp
    (Algebra.TensorProduct.map (AlgHom.id K (MvPolynomial (Fin m) K))
      (MvPolynomial.aeval fun j => MvPolynomial.C (ξ j)))

noncomputable def bAt (ξ : Fin m → K) (i j : Fin m) : MvPolynomial (Fin m) K := evR ξ (b i j)

noncomputable def transl (ξ : Fin m → K) : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K :=
  MvPolynomial.aeval fun j => MvPolynomial.X j + MvPolynomial.C (ξ j)

omit g b in
theorem transl_comp_transl_neg (ξ : Fin m → K) : (transl (K := K) ξ).comp (transl (-ξ)) =
    AlgHom.id K P := by
  apply MvPolynomial.algHom_ext
  intro j
  simp [transl]

noncomputable def translEquiv (ξ : Fin m → K) : MvPolynomial (Fin m) K ≃ₐ[K] MvPolynomial (Fin m)
    K :=
  AlgEquiv.ofAlgHom (transl ξ) (transl (-ξ)) (transl_comp_transl_neg ξ)
    (by simpa using transl_comp_transl_neg (K := K) (-ξ))

omit g b in
private theorem aeval_C_comp (ξ : Fin m → K) (p : P) :
    MvPolynomial.aeval (fun j => (MvPolynomial.C (ξ j) : P)) p = (MvPolynomial.C
        (MvPolynomial.aeval ξ p) : P) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp, MvPolynomial.aeval_X]

omit g b in
private theorem evR_tmul (ξ : Fin m → K) (p p' : P) :
    evR ξ (p ⊗ₜ[K] p') = p * MvPolynomial.C (MvPolynomial.aeval ξ p') := by
  change Algebra.TensorProduct.lmul' (S := P) K (Algebra.TensorProduct.map (AlgHom.id K P)
    (MvPolynomial.aeval fun j => (MvPolynomial.C (ξ j) : P)) (p ⊗ₜ[K] p')) = _
  rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul, AlgHom.id_apply,
      aeval_C_comp]

private theorem g_sub_C_eq_sum_bAt
    (hb : ∀ i, g i ⊗ₜ[K] (1 : MvPolynomial (Fin m) K) - (1 : MvPolynomial (Fin m) K) ⊗ₜ[K] g i =
      ∑ j, b i j * (MvPolynomial.X j ⊗ₜ[K] 1 - 1 ⊗ₜ[K] MvPolynomial.X j))
    (ξ : Fin m → K) (i : Fin m) :
    g i - MvPolynomial.C (MvPolynomial.aeval ξ (g i)) =
      ∑ j, bAt b ξ i j * (MvPolynomial.X j - MvPolynomial.C (ξ j)) := by
  have := congrArg (evR ξ) (hb i)
  simpa [map_sub, map_sum, map_mul, evR_tmul, bAt] using this

private theorem exists_point_of_isMaximal [IsAlgClosed K] (𝔫 : Ideal A) [𝔫.IsMaximal] :
    ∃ ξ : Fin m → K, ∀ p : P,
      Ideal.Quotient.mk (Ideal.span (Set.range g)) p ∈ 𝔫 ↔ MvPolynomial.aeval ξ p = 0 := by
  have hmax : (𝔫.comap (Ideal.Quotient.mk (Ideal.span (Set.range g)))).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨ξ, hξ⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mp hmax
  refine ⟨ξ, fun p => ?_⟩
  rw [← MvPolynomial.mem_vanishingIdeal_singleton_iff, ← hξ, Ideal.mem_comap]

set_option synthInstance.maxHeartbeats 800000 in
-- Instance search through these linear-equivalence coercions is slow.

private theorem eval_thetaₗ_Δb (ξ : Fin m → K) (hI : ∀ a ∈ Ideal.span (Set.range g),
    MvPolynomial.aeval ξ a = 0)
    (φ : Module.Dual K A) :
    Ideal.Quotient.liftₐ (Ideal.span (Set.range g)) (MvPolynomial.aeval ξ)
        hI (thetaₗ (K := K) (Δb g b) φ) =
      φ (Ideal.Quotient.mk (Ideal.span (Set.range g)) (Matrix.det (Matrix.of (bAt b ξ)))) := by
  classical
  set ε := Ideal.Quotient.liftₐ (Ideal.span (Set.range g)) (MvPolynomial.aeval ξ) hI with hεdef
  have hε : ∀ p, ε (Ideal.Quotient.mk _ p) = MvPolynomial.aeval ξ p := fun _ => rfl
  have key : ∀ z : P ⊗[K] P, Algebra.TensorProduct.rid K K A
      (LinearMap.lTensor A ε.toLinearMap (Algebra.TensorProduct.map
      (Ideal.Quotient.mkₐ K (Ideal.span (Set.range g)))
        (Ideal.Quotient.mkₐ K (Ideal.span (Set.range g))) z)) =
      Ideal.Quotient.mk (Ideal.span (Set.range g)) (evR ξ z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul p p' =>
      rw [Algebra.TensorProduct.map_tmul, LinearMap.lTensor_tmul, Algebra.TensorProduct.rid_tmul,
          evR_tmul, map_mul,
        AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, hε, Algebra.smul_def, mul_comm]
      congr 1
    | add x y hx hy => simp only [map_add, hx, hy]
  have h := apply_thetaₗ (K := K) (Δb g b) ε.toLinearMap φ
  rw [AlgHom.toLinearMap_apply] at h
  rw [h]
  congr 1
  show _ = _
  rw [Δb, key, AlgHom.map_det]
  congr 2

variable [Module.Finite K (MvPolynomial (Fin m) K ⧸ Ideal.span (Set.range g))]
  (hb : ∀ i, g i ⊗ₜ[K] (1 : MvPolynomial (Fin m) K) - (1 : MvPolynomial (Fin m) K) ⊗ₜ[K] g i =
    ∑ j, b i j * (MvPolynomial.X j ⊗ₜ[K] 1 - 1 ⊗ₜ[K] MvPolynomial.X j))

include hb

private theorem exists_local_model (ξ : Fin m → K) (𝔫 : Ideal A) [𝔫.IsMaximal]
    (h𝔫 : ∀ p : P, Ideal.Quotient.mk (Ideal.span (Set.range g)) p ∈ 𝔫 ↔ MvPolynomial.aeval ξ p = 0)
    (N : ℕ) (hN : (Ideal.jacobson (⊥ : Ideal A)) ^ N = ⊥) :
    ∃ (q : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin m) K)) (f : Fin m → MvPowerSeries (Fin m) K)
      (_ : ∀ i, f i = ∑ j, q i j * MvPowerSeries.X j)
      (_ : Module.Finite K (MvPowerSeries (Fin m) K ⧸ Ideal.span (Set.range f)))
      (Φ : (A ⧸ 𝔫 ^ N) ≃ₐ[K] (MvPowerSeries (Fin m) K ⧸ Ideal.span (Set.range f))),
      Φ (Ideal.Quotient.mk (𝔫 ^ N) (Ideal.Quotient.mk (Ideal.span (Set.range g)) (Matrix.det
          (Matrix.of (bAt b ξ))))) =
        Ideal.Quotient.mk (Ideal.span (Set.range f)) (Matrix.det q) := by
  classical
  have hξ : ∀ i, MvPolynomial.aeval ξ (g i) = 0 := fun i =>
    (h𝔫 (g i)).mp (by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))]
      exact Ideal.zero_mem _)
  let σ : P ≃ₐ[K] P := translEquiv ξ
  have hσ : ∀ p, σ p = transl ξ p := fun _ => rfl
  have hσX : ∀ j, σ (MvPolynomial.X j - MvPolynomial.C (ξ j)) = MvPolynomial.X j := by
    intro j; simp [hσ, transl]
  let g' : Fin m → P := fun i => σ (g i)
  let f : Fin m → MvPowerSeries (Fin m) K := fun i => (g' i : MvPowerSeries (Fin m) K)
  let q : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin m) K) :=
      fun i j => ((σ (bAt b ξ i j) : P) : MvPowerSeries (Fin m) K)
  have hgb : ∀ i, g i = ∑ j, bAt b ξ i j * (MvPolynomial.X j - MvPolynomial.C (ξ j)) := by
    intro i
    have := g_sub_C_eq_sum_bAt g b hb ξ i
    rwa [hξ i, map_zero, sub_zero] at this
  have hg' : ∀ i, g' i = ∑ j, σ (bAt b ξ i j) * MvPolynomial.X j := by
    intro i
    change σ (g i) = _
    conv_lhs => rw [hgb i]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, hσX]
  have hcoe : ∀ p : P, (p : MvPowerSeries (Fin m) K) = MvPolynomial.coeToMvPowerSeries.ringHom p :=
      fun _ => rfl
  have hf : ∀ i, f i = ∑ j, q i j * MvPowerSeries.X j := by
    intro i
    change ((g' i : P) : MvPowerSeries (Fin m) K) = _
    rw [hg' i, hcoe, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← hcoe, ← hcoe, MvPolynomial.coe_X]
  have hIJ : Ideal.span (Set.range g') = Ideal.map (σ : P →+* P) (Ideal.span (Set.range g)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  let τ : A ≃ₐ[K] (P ⧸ Ideal.span (Set.range g')) := Ideal.quotientEquivAlg _ _ σ hIJ
  have hτ : ∀ p, τ (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (σ p) := fun _ => rfl
  let 𝔫' : Ideal (P ⧸ Ideal.span (Set.range g')) := Ideal.map
      (τ : A →+* (P ⧸ Ideal.span (Set.range g'))) 𝔫
  have h𝔫'max : 𝔫'.IsMaximal := Ideal.IsMaximal.map_bijective _
      (by exact τ.bijective) inferInstance
  have h𝔫'X : ∀ j, Ideal.Quotient.mk (Ideal.span (Set.range g')) (MvPolynomial.X j) ∈ 𝔫' := by
    intro j
    have h1 : Ideal.Quotient.mk (Ideal.span (Set.range g))
        (MvPolynomial.X j - MvPolynomial.C (ξ j)) ∈ 𝔫 :=
      (h𝔫 _).mpr (by simp)
    have h2 : τ (Ideal.Quotient.mk (Ideal.span (Set.range g))
        (MvPolynomial.X j - MvPolynomial.C (ξ j))) ∈ 𝔫' :=
      Ideal.mem_map_of_mem (τ : A →+* (P ⧸ Ideal.span (Set.range g'))) h1
    rwa [hτ, hσX] at h2
  let τN : (A ⧸ 𝔫 ^ N) ≃ₐ[K] ((P ⧸ Ideal.span (Set.range g')) ⧸ 𝔫' ^ N) :=
    Ideal.quotientEquivAlg (𝔫 ^ N) (𝔫' ^ N) τ (by rw [Ideal.map_pow])
  have hτN : ∀ a, τN (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (τ a) := fun _ => rfl
  have : Module.Finite K (P ⧸ Ideal.span (Set.range g')) := Module.Finite.equiv τ.toLinearEquiv
  have : IsArtinianRing (P ⧸ Ideal.span (Set.range g')) := IsArtinianRing.of_finite K _
  have hN' : (Ideal.jacobson (⊥ : Ideal (P ⧸ Ideal.span (Set.range g')))) ^ N = ⊥ := by
    have hsurj : Function.Surjective (τ : A →+* (P ⧸ Ideal.span (Set.range g'))) := τ.surjective
    have hker : RingHom.ker (τ : A →+* (P ⧸ Ideal.span (Set.range g'))) ≤ ⊥ :=
      ((RingHom.injective_iff_ker_eq_bot _).mp τ.injective).le
    have hj := Ideal.map_jacobson_of_surjective hsurj hker
    rw [Ideal.map_bot] at hj
    rw [← hj, ← Ideal.map_pow, hN, Ideal.map_bot]
  obtain ⟨e₁⟩ := JacobianSquarePresentation.ArtinianQuotientPow.solution _ 𝔫' N hN'
  have : Module.Finite K (Localization.AtPrime 𝔫') := Module.Finite.equiv
      (e₁.restrictScalars K).toLinearEquiv
  obtain ⟨e₂, he₂⟩ :=
    MvPolynomial.exists_algEquiv_localization_atPrime_mvPowerSeries_quotient_apply_mk K g' 𝔫' h𝔫'X
  have hfin : Module.Finite K (MvPowerSeries (Fin m) K ⧸ Ideal.span (Set.range f)) :=
    Module.Finite.equiv e₂.toLinearEquiv
  let Φ : (A ⧸ 𝔫 ^ N) ≃ₐ[K] (MvPowerSeries (Fin m) K ⧸ Ideal.span (Set.range f)) :=
    (τN.trans (e₁.restrictScalars K)).trans e₂
  have hdet : ((σ (Matrix.det (Matrix.of (bAt b ξ))) : P) : MvPowerSeries (Fin m) K) =
      Matrix.det q := by
    let ρ : P →+* MvPowerSeries (Fin m) K := MvPolynomial.coeToMvPowerSeries.ringHom.comp
        (σ : P →+* P)
    have hρ : ∀ p, ((σ p : P) : MvPowerSeries (Fin m) K) = ρ p := fun _ => rfl
    rw [hρ, RingHom.map_det]
    congr 1
  refine ⟨q, f, hf, hfin, Φ, ?_⟩
  have he₁ : ∀ x, e₁ (Ideal.Quotient.mk (𝔫' ^ N) x) = algebraMap _ (Localization.AtPrime 𝔫') x :=
    fun x => e₁.commutes x
  calc Φ (Ideal.Quotient.mk (𝔫 ^ N) (Ideal.Quotient.mk (Ideal.span (Set.range g))
      (Matrix.det (Matrix.of (bAt b ξ))))) = e₂ (e₁.restrictScalars K (τN (Ideal.Quotient.mk (𝔫 ^ N)
          (Ideal.Quotient.mk (Ideal.span (Set.range g)) (Matrix.det (Matrix.of (bAt b ξ))))))) :=
              rfl
    _ = e₂ (algebraMap _ (Localization.AtPrime 𝔫')
          (Ideal.Quotient.mk (Ideal.span (Set.range g'))
              (σ (Matrix.det (Matrix.of (bAt b ξ)))))) := by
        rw [AlgEquiv.restrictScalars_apply, hτN, hτ, he₁]
    _ = Ideal.Quotient.mk (Ideal.span (Set.range f)) (Matrix.det q) := by
        rw [he₂, hdet]

private theorem exists_frobenius_form_factor (ξ : Fin m → K) (𝔫 : Ideal A) [𝔫.IsMaximal]
    (h𝔫 : ∀ p : P, Ideal.Quotient.mk (Ideal.span (Set.range g)) p ∈ 𝔫 ↔ MvPolynomial.aeval ξ p = 0)
    (N : ℕ) (hN : (Ideal.jacobson (⊥ : Ideal A)) ^ N = ⊥) :
    ∃ lam : Module.Dual K (A ⧸ 𝔫 ^ N),
      (∀ ψ : Module.Dual K (A ⧸ 𝔫 ^ N), ∃ c : A ⧸ 𝔫 ^ N, ψ = lam.comp (LinearMap.mulLeft K c)) ∧
      (∀ c : A ⧸ 𝔫 ^ N, lam.comp (LinearMap.mulLeft K c) = 0 → c = 0) ∧
      lam (Ideal.Quotient.mk (𝔫 ^ N)
        (Ideal.Quotient.mk (Ideal.span (Set.range g)) (Matrix.det (Matrix.of (bAt b ξ))))) ≠ 0 := by
  classical
  obtain ⟨q, f, hf, hfin, Φ, hΦ⟩ := exists_local_model g b hb ξ 𝔫 h𝔫 N hN
  have := hfin
  obtain ⟨l, hl⟩ := MvPowerSeries.exists_bijective_compr₂_mul_of_finite q f hf
  have hls := apply_mk_det_ne_zero (K := K) q f hf l hl
  refine ⟨l.comp Φ.toLinearEquiv.toLinearMap, ?_, ?_, ?_⟩
  · intro ψ
    obtain ⟨x, hx⟩ := hl.2 (ψ.comp Φ.symm.toLinearEquiv.toLinearMap)
    refine ⟨Φ.symm x, LinearMap.ext fun y => ?_⟩
    have := LinearMap.congr_fun hx (Φ y)
    simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.comp_apply,
        LinearEquiv.coe_coe,
      AlgEquiv.toLinearEquiv_apply, AlgEquiv.symm_apply_apply] at this
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearEquiv.coe_coe,
        AlgEquiv.toLinearEquiv_apply,
      map_mul, AlgEquiv.apply_symm_apply]
    exact this.symm
  · intro c hc
    have h0 : (LinearMap.mul K _).compr₂ l (Φ c) = (LinearMap.mul K _).compr₂ l 0 := by
      refine LinearMap.ext fun y => ?_
      have := LinearMap.congr_fun hc (Φ.symm y)
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearEquiv.coe_coe,
          AlgEquiv.toLinearEquiv_apply,
        map_mul, AlgEquiv.apply_symm_apply, LinearMap.zero_apply] at this
      simpa [LinearMap.compr₂_apply, LinearMap.mul_apply'] using this
    simpa using hl.1 h0
  · simpa [hΦ] using hls

private theorem functional_eq_zero_of_forall_mem_pow (ξ : Fin m → K) (𝔫 : Ideal A) [𝔫.IsMaximal]
    (h𝔫 : ∀ p : P, Ideal.Quotient.mk (Ideal.span (Set.range g)) p ∈ 𝔫 ↔ MvPolynomial.aeval ξ p = 0)
    (N : ℕ) (hN : (Ideal.jacobson (⊥ : Ideal A)) ^ N = ⊥) (χ : Module.Dual K A)
    (hχ : ∀ x ∈ 𝔫 ^ N, χ x = 0) (hθ : thetaₗ (K := K) (Δb g b) χ = 0) : χ =
        0 := by
  classical
  obtain ⟨lam, h1, h2, h3⟩ := exists_frobenius_form_factor g b hb ξ 𝔫 h𝔫 N hN
  have hbal : ∀ s : A, (s ⊗ₜ[K] (1 : A)) * Δb g b = ((1 : A) ⊗ₜ[K] s) * Δb g b :=
    fun s => JacobianSquarePresentation.BezoutianTmul.solution K g b hb s
  have hle : (𝔫 ^ N).restrictScalars K ≤ LinearMap.ker χ :=
      fun x hx => LinearMap.mem_ker.mpr (hχ x hx)
  let ψ : Module.Dual K (A ⧸ 𝔫 ^ N) :=
    (((𝔫 ^ N).restrictScalars K).liftQ χ hle).comp (Submodule.Quotient.restrictScalarsEquiv K
        (𝔫 ^ N)).symm.toLinearMap
  have hψ : ∀ x, ψ (Ideal.Quotient.mk (𝔫 ^ N) x) = χ x := fun x => rfl
  obtain ⟨c, hc⟩ := h1 ψ
  obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
  set y := thetaₗ (K := K) (Δb g b) (lam.comp (Ideal.Quotient.mkₐ K (𝔫 ^ N)).toLinearMap) with hy
  have hχ' : χ = (lam.comp (Ideal.Quotient.mkₐ K (𝔫 ^ N)).toLinearMap).comp
      (LinearMap.mulLeft K c') := by
    refine LinearMap.ext fun x => ?_
    rw [← hψ x, hc]
    simp [map_mul]
  have hθ' : c' * y = 0 := by rw [hy, ← thetaₗ_comp_mulLeft _ hbal, ← hχ', hθ]
  have hI : ∀ a ∈ Ideal.span (Set.range g), MvPolynomial.aeval ξ a = 0 := fun a ha =>
    (h𝔫 a).mp (by rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact Ideal.zero_mem _)
  have hεy := eval_thetaₗ_Δb g b ξ hI (lam.comp (Ideal.Quotient.mkₐ K (𝔫 ^ N)).toLinearMap)
  rw [← hy] at hεy
  have hy𝔫 : y ∉ 𝔫 := by
    intro hmem
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective y
    have hp0 : MvPolynomial.aeval ξ p = 0 := (h𝔫 p).mp (hp ▸ hmem)
    apply h3
    have : Ideal.Quotient.liftₐ (Ideal.span (Set.range g)) (MvPolynomial.aeval ξ) hI y = 0 := by
      rw [← hp]; exact hp0
    rw [this] at hεy
    exact hεy.symm
  obtain ⟨z, w, hw, hzw⟩ := Ideal.IsMaximal.exists_inv ‹𝔫.IsMaximal› hy𝔫
  have hcw : ∀ k : ℕ, c' = c' * w ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc c' = c' * 1 * w ^ k := by rw [mul_one]; exact ih
        _ = c' * (z * y + w) * w ^ k := by rw [hzw]
        _ = (z * (c' * y) + c' * w) * w ^ k := by ring
        _ = c' * w ^ (k + 1) := by rw [hθ', mul_zero, zero_add, mul_assoc, ← pow_succ']
  have hc'mem : c' ∈ 𝔫 ^ N := by
    rw [hcw N]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hw N)
  rw [hχ']
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
      LinearMap.zero_apply]
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_right x _ hc'mem), map_zero]

omit g b hb in
private theorem iInf_le_prod_of_pairwise_isCoprime' {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] (I : ι → Ideal R) (h : Pairwise (Function.onFun IsCoprime I)) :
    ⨅ i, I i ≤ ∏ i, I i := by
  classical
  suffices hs : ∀ s : Finset ι, ⨅ i, I i ≤ ∏ i ∈ s, I i from hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    have hcop : IsCoprime (I j) (∏ i ∈ s, I i) :=
      IsCoprime.prod_right fun i hi => h (fun heq => hj (heq ▸ hi))
    rw [Ideal.mul_eq_inf_of_isCoprime hcop]
    exact le_inf (iInf_le _ j) ih

omit g b hb in
private theorem crt_bijective {R : Type*} [CommRing R] {ι : Type*} [Finite ι] (I : ι → Ideal R)
    (hcop : Pairwise (Function.onFun IsCoprime I)) (hinf : ⨅ i, I i = ⊥) :
    Function.Bijective (RingHom.pi fun i => Ideal.Quotient.mk (I i)) := by
  let e := Ideal.quotientInfRingEquivPiQuotient I hcop
  have hmk : Function.Bijective (Ideal.Quotient.mk (⨅ i, I i)) :=
    ⟨(injective_iff_map_eq_zero _).mpr fun a ha => by
        rwa [Ideal.Quotient.eq_zero_iff_mem, hinf, Ideal.mem_bot] at ha,
      Ideal.Quotient.mk_surjective⟩
  have hcomp : ⇑(RingHom.pi fun i => Ideal.Quotient.mk (I i)) = e ∘ Ideal.Quotient.mk _ := by
    funext x
    exact (Ideal.quotientInfToPiQuotient_mk I x).symm
  rw [hcomp]
  exact e.bijective.comp hmk

private theorem bijective_thetaₗ_Δb [IsAlgClosed K] : Function.Bijective
    (thetaₗ (K := K) (Δb g b)) := by
  classical
  have : IsArtinianRing A := IsArtinianRing.of_finite K _
  obtain ⟨N, hN0⟩ := IsArtinianRing.isNilpotent_jacobson A
  have hN : (Ideal.jacobson (⊥ : Ideal A)) ^ N = ⊥ := by
    rw [Ideal.jacobson_bot]
    exact hN0.trans Submodule.zero_eq_bot
  have hfinι : Finite ↥{I : Ideal A | I.IsMaximal} := (IsArtinianRing.setOfPred_isMaximal_finite
      _).to_subtype
  have := Fintype.ofFinite ↥{I : Ideal A | I.IsMaximal}
  have hbal : ∀ s : A, (s ⊗ₜ[K] (1 : A)) * Δb g b = ((1 : A) ⊗ₜ[K] s) * Δb g b :=
    fun s => JacobianSquarePresentation.BezoutianTmul.solution K g b hb s
  have hcop : Pairwise (Function.onFun IsCoprime fun i :
      ↥{I : Ideal A | I.IsMaximal} => i.1 ^ N) := by
    intro i j hij
    have : (i.1).IsMaximal := i.2
    have : (j.1).IsMaximal := j.2
    exact (Ideal.isCoprime_of_isMaximal (fun h => hij (Subtype.ext h))).pow
  have hinf : (⨅ i : ↥{I : Ideal A | I.IsMaximal}, i.1 ^ N) = ⊥ := by
    refine le_bot_iff.mp ((iInf_le_prod_of_pairwise_isCoprime' _ hcop).trans ?_)
    rw [Finset.prod_pow, ← hN]
    refine Ideal.pow_right_mono ?_ N
    refine Ideal.prod_le_inf.trans ?_
    rw [Ideal.jacobson]
    exact le_sInf fun J hJ => Finset.inf_le (Finset.mem_univ (⟨J,
        hJ.2⟩ : ↥{I : Ideal A | I.IsMaximal}))
  have hcrt := crt_bijective (fun i : ↥{I : Ideal A | I.IsMaximal} => i.1 ^ N) hcop hinf
  refine bijective_thetaₗ_of_injective _ (injective_thetaₗ_of_forall_factor (K := K) (Δb g b) hbal
    (ι := ↥{I : Ideal A | I.IsMaximal}) (fun i => i.1) N hcrt ?_)
  rintro ⟨𝔫, h𝔫max⟩ χ hχ hθ
  have : 𝔫.IsMaximal := h𝔫max
  obtain ⟨ξ, hξ⟩ := exists_point_of_isMaximal g 𝔫
  exact functional_eq_zero_of_forall_mem_pow g b hb ξ 𝔫 hξ N hN χ hχ hθ

end Local

end

private theorem solution
    (K : Type*) [Field K] [IsAlgClosed K] {m : ℕ} (g : Fin m → MvPolynomial (Fin m) K)
    [Module.Finite K (MvPolynomial (Fin m) K ⧸ Ideal.span (Set.range g))]
    (b : Fin m → Fin m → MvPolynomial (Fin m) K ⊗[K] MvPolynomial (Fin m) K)
    (hb : ∀ i, g i ⊗ₜ[K] (1 : MvPolynomial (Fin m) K) - (1 : MvPolynomial (Fin m) K) ⊗ₜ[K] g i =
      ∑ j, b i j * (MvPolynomial.X j ⊗ₜ[K] 1 - 1 ⊗ₜ[K] MvPolynomial.X j)) :
    Function.Bijective (fun φ : Module.Dual K (MvPolynomial (Fin m) K ⧸ Ideal.span (Set.range g)) =>
      TensorProduct.lid K (MvPolynomial (Fin m) K ⧸ Ideal.span (Set.range g))
        (LinearMap.rTensor (MvPolynomial (Fin m) K ⧸ Ideal.span (Set.range g)) φ
          (Algebra.TensorProduct.map
              (Ideal.Quotient.mkₐ K (Ideal.span (Set.range g)))
                  (Ideal.Quotient.mkₐ K (Ideal.span (Set.range g)))
            (Matrix.det (Matrix.of b))))) := by
  have key := bijective_thetaₗ_Δb g b hb
  have hfun : (fun φ : Module.Dual K (MvPolynomial (Fin m) K ⧸ Ideal.span (Set.range g)) =>
      TensorProduct.lid K (MvPolynomial (Fin m) K ⧸ Ideal.span (Set.range g))
        (LinearMap.rTensor (MvPolynomial (Fin m) K ⧸ Ideal.span (Set.range g)) φ
          (Algebra.TensorProduct.map
              (Ideal.Quotient.mkₐ K (Ideal.span (Set.range g)))
                  (Ideal.Quotient.mkₐ K (Ideal.span (Set.range g)))
            (Matrix.det (Matrix.of b))))) = ⇑(thetaₗ (K := K) (Δb g b)) := by
    funext φ
    rfl
  rw [hfun]
  exact key
end JacobianSquarePresentation.BezoutianAlgClosed

namespace JacobianSquarePresentation.BezoutianSquare

open scoped TensorProduct

private theorem solution
    (R : Type*) [CommRing R] {m : ℕ} (f : Fin m → MvPolynomial (Fin m) R)
    [Module.Finite R (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range f))]
    [Module.Free R (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range f))]
    (a : Fin m → Fin m → MvPolynomial (Fin m) R ⊗[R] MvPolynomial (Fin m) R)
    (ha : ∀ i, f i ⊗ₜ[R] (1 : MvPolynomial (Fin m) R) - (1 : MvPolynomial (Fin m) R) ⊗ₜ[R] f i =
      ∑ j, a i j * (MvPolynomial.X j ⊗ₜ[R] 1 - 1 ⊗ₜ[R] MvPolynomial.X j)) :
    Function.Bijective (fun φ : Module.Dual R (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range f)) =>
      TensorProduct.lid R (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range f))
        (LinearMap.rTensor (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range f)) φ
          (Algebra.TensorProduct.map
              (Ideal.Quotient.mkₐ R (Ideal.span (Set.range f)))
                  (Ideal.Quotient.mkₐ R (Ideal.span (Set.range f)))
            (Matrix.det (Matrix.of a))))) := by
  exact JacobianSquarePresentation.BezoutianField.solution R f a ha
    (fun K _ _ g _ b hb => JacobianSquarePresentation.BezoutianAlgClosed.solution K g b hb)
end JacobianSquarePresentation.BezoutianSquare

namespace JacobianSquarePresentation.TmulSubSum

open scoped TensorProduct

section

open scoped TensorProduct
open MvPolynomial

private theorem main (R : Type*) [CommRing R] {m : ℕ} (g : MvPolynomial (Fin m) R) :
    ∃ a : Fin m → MvPolynomial (Fin m) R ⊗[R] MvPolynomial (Fin m) R,
      g ⊗ₜ[R] (1 : MvPolynomial (Fin m) R) - (1 : MvPolynomial (Fin m) R) ⊗ₜ[R] g =
        ∑ j, a j * (MvPolynomial.X j ⊗ₜ[R] 1 - 1 ⊗ₜ[R] MvPolynomial.X j) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C r =>
    refine ⟨0, ?_⟩
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    rw [sub_eq_zero, MvPolynomial.C_eq_smul_one, TensorProduct.smul_tmul]
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b, ?_⟩
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ← ha, ← hb, TensorProduct.add_tmul,
      TensorProduct.tmul_add]
    abel
  | mul_X p n hp =>
    obtain ⟨a, ha⟩ := hp
    refine ⟨fun k => a k * (X n ⊗ₜ[R] 1) + if k = n then (1 : MvPolynomial (Fin m) R) ⊗ₜ[R] p else
        0, ?_⟩
    have key : (p * X n) ⊗ₜ[R] (1 : MvPolynomial (Fin m) R) - (1 : MvPolynomial (Fin m) R) ⊗ₜ[R]
        (p * X n) = (p ⊗ₜ[R] (1 : MvPolynomial (Fin m) R) - (1 : MvPolynomial (Fin m) R) ⊗ₜ[R] p) *
        (X n ⊗ₜ[R]
            1) +
          ((1 : MvPolynomial (Fin m) R) ⊗ₜ[R] p) * (X n ⊗ₜ[R] 1 - 1 ⊗ₜ[R] X n) := by
      simp only [sub_mul, mul_sub, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      abel
    rw [key, ha, Finset.sum_mul]
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      ring
    · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end

private theorem solution
    (R : Type*) [CommRing R] {m : ℕ} (g : MvPolynomial (Fin m) R) :
    ∃ a : Fin m → MvPolynomial (Fin m) R ⊗[R] MvPolynomial (Fin m) R,
      g ⊗ₜ[R] (1 : MvPolynomial (Fin m) R) - (1 : MvPolynomial (Fin m) R) ⊗ₜ[R] g =
        ∑ j, a j * (MvPolynomial.X j ⊗ₜ[R] 1 - 1 ⊗ₜ[R] MvPolynomial.X j) :=
  main R g
end JacobianSquarePresentation.TmulSubSum

namespace JacobianSquarePresentation.LmulPderiv

open scoped TensorProduct

section

open scoped TensorProduct
open MvPolynomial

variable (R : Type*) [CommRing R] {m : ℕ}

noncomputable def contract (j : Fin m) :
    MvPolynomial (Fin m) R ⊗[R] MvPolynomial (Fin m) R →ₗ[R] MvPolynomial (Fin m) R :=
  LinearMap.mul' R (MvPolynomial (Fin m) R) ∘ₗ
    TensorProduct.map LinearMap.id
      ((pderiv j : Derivation R (MvPolynomial (Fin m) R) (MvPolynomial (Fin m) R)) :
        MvPolynomial (Fin m) R →ₗ[R] MvPolynomial (Fin m) R)

private theorem contract_tmul (j : Fin m) (u v : MvPolynomial (Fin m) R) :
    contract R j (u ⊗ₜ[R] v) = u * pderiv j v := by
  simp only [contract, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.mul'_apply, Derivation.coeFn_coe]

private theorem contract_mul_X_sub (j k : Fin m) (w : MvPolynomial (Fin m) R ⊗[R] MvPolynomial
    (Fin m) R) : contract R j (w * (X k ⊗ₜ[R] 1 - 1 ⊗ₜ[R] X k)) =
      -(if k = j then Algebra.TensorProduct.lmul' R w else 0) := by
  classical
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
    rw [mul_sub, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        mul_one,
      map_sub, contract_tmul, contract_tmul, Algebra.TensorProduct.lmul'_apply_tmul, pderiv_mul,
          pderiv_X]
    by_cases hkj : k = j
    · subst hkj
      simp only [Pi.single_eq_same, ite_true]
      ring
    · have : (Pi.single j (1 : MvPolynomial (Fin m) R) : Fin m → MvPolynomial (Fin m) R) k = 0 :=
        Pi.single_eq_of_ne hkj _
      simp only [this, ite_eq_right hkj, mul_zero, add_zero, neg_zero]
      ring
  | add x y hx hy =>
    rw [add_mul, map_add, hx, hy, map_add]
    split_ifs <;> ring

private theorem main (g : MvPolynomial (Fin m) R)
    (a : Fin m → MvPolynomial (Fin m) R ⊗[R] MvPolynomial (Fin m) R)
    (ha : g ⊗ₜ[R] (1 : MvPolynomial (Fin m) R) - (1 : MvPolynomial (Fin m) R) ⊗ₜ[R] g =
        ∑ j, a j * (MvPolynomial.X j ⊗ₜ[R] 1 - 1 ⊗ₜ[R] MvPolynomial.X j)) (j : Fin m) :
    Algebra.TensorProduct.lmul' R (a j) = MvPolynomial.pderiv j g := by
  classical
  have h := congrArg (contract R j) ha
  rw [map_sub, contract_tmul, contract_tmul, pderiv_one, mul_zero, zero_sub, one_mul, map_sum] at h
  simp only [contract_mul_X_sub, Finset.sum_neg_distrib, neg_inj] at h
  rw [Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ j)] at h
  exact h.symm

end

private theorem solution
    (R : Type*) [CommRing R] {m : ℕ} (g : MvPolynomial (Fin m) R)
    (a : Fin m → MvPolynomial (Fin m) R ⊗[R] MvPolynomial (Fin m) R)
    (ha : g ⊗ₜ[R] (1 : MvPolynomial (Fin m) R) - (1 : MvPolynomial (Fin m) R) ⊗ₜ[R] g =
        ∑ j, a j * (MvPolynomial.X j ⊗ₜ[R] 1 - 1 ⊗ₜ[R] MvPolynomial.X j)) (j : Fin m) :
    Algebra.TensorProduct.lmul' R (a j) = MvPolynomial.pderiv j g :=
  main R g a ha j
end JacobianSquarePresentation.LmulPderiv

namespace JacobianSquarePresentation.LmulBezoutian

open scoped TensorProduct

private theorem solution
    (R : Type*) [CommRing R] {m : ℕ} (f : Fin m → MvPolynomial (Fin m) R)
    (a : Fin m → Fin m → MvPolynomial (Fin m) R ⊗[R] MvPolynomial (Fin m) R)
    (ha : ∀ i, f i ⊗ₜ[R] (1 : MvPolynomial (Fin m) R) - (1 : MvPolynomial (Fin m) R) ⊗ₜ[R] f i =
      ∑ j, a i j * (MvPolynomial.X j ⊗ₜ[R] 1 - 1 ⊗ₜ[R] MvPolynomial.X j)) :
    Algebra.TensorProduct.lmul' R
        (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R (Ideal.span (Set.range f)))
          (Ideal.Quotient.mkₐ R (Ideal.span (Set.range f))) (Matrix.det (Matrix.of a))) =
      Ideal.Quotient.mk (Ideal.span (Set.range f)) (Matrix.det (Matrix.of fun i j =>
          MvPolynomial.pderiv j (f i))) := by
  classical
  have hcomm : (Algebra.TensorProduct.lmul' (S := MvPolynomial (Fin m) R ⧸ Ideal.span
      (Set.range f)) R).comp
        (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R (Ideal.span (Set.range f)))
            (Ideal.Quotient.mkₐ R (Ideal.span (Set.range f)))) =
      (Ideal.Quotient.mkₐ R (Ideal.span (Set.range f))).comp (Algebra.TensorProduct.lmul' (S :=
          MvPolynomial (Fin m) R) R) := by
    ext x
    · simp
    · simp
  have h := DFunLike.congr_fun hcomm (Matrix.det (Matrix.of a))
  rw [AlgHom.comp_apply, AlgHom.comp_apply] at h
  rw [h, Ideal.Quotient.mkₐ_eq_mk]
  congr 1
  rw [show Algebra.TensorProduct.lmul' (S := MvPolynomial (Fin m) R) R (Matrix.det (Matrix.of a)) =
      ((Algebra.TensorProduct.lmul' (S := MvPolynomial (Fin m) R) R : MvPolynomial (Fin m) R ⊗[R]
          MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin m) R) : MvPolynomial (Fin m) R ⊗[R]
          MvPolynomial (Fin m) R →+* MvPolynomial (Fin m) R) (Matrix.det (Matrix.of a)) from rfl,
    RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  exact JacobianSquarePresentation.LmulPderiv.solution R (f i) (a i) (ha i) j
end JacobianSquarePresentation.LmulBezoutian

namespace JacobianSquarePresentation.TraceDualLmul

open scoped TensorProduct

section

open Module
open scoped TensorProduct

variable (R : Type*) [CommRing R] (A : Type*) [CommRing A] [Algebra R A]

private theorem lid_rTensor_sum (φ : Dual R A) (S : Finset (A × A)) :
    TensorProduct.lid R A (LinearMap.rTensor A φ (∑ p ∈ S, p.1 ⊗ₜ[R] p.2)) = ∑ p ∈ S,
        φ p.1 • p.2 := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]

private theorem main [Module.Finite R A] [Module.Free R A]
    (τ : Dual R A) (Δ : A ⊗[R] A)
    (hbal : ∀ s : A, (s ⊗ₜ[R] (1 : A)) * Δ = ((1 : A) ⊗ₜ[R] s) * Δ)
    (hτ : TensorProduct.lid R A (LinearMap.rTensor A τ Δ) = 1) (x : A) :
    Algebra.trace R A x = τ (LinearMap.mul' R A Δ * x) := by
  classical
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset Δ
  have hone : ∑ p ∈ S, τ p.1 • p.2 = 1 := by rw [← lid_rTensor_sum R A τ S, ← hS, hτ]
  have key : ∀ a : A, ∑ p ∈ S, τ (a * p.1) • p.2 = a := by
    intro a
    have hl : (a ⊗ₜ[R] (1 : A)) * Δ = ∑ p ∈ S, (a * p.1) ⊗ₜ[R] p.2 := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have hr : ((1 : A) ⊗ₜ[R] a) * Δ = ∑ p ∈ S, p.1 ⊗ₜ[R] (a * p.2) := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have h := congrArg (fun z => TensorProduct.lid R A (LinearMap.rTensor A τ z)) (hbal a)
    simp only [hl, hr, map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at h
    rw [h]
    calc ∑ p ∈ S, τ p.1 • (a * p.2) = a * ∑ p ∈ S, τ p.1 • p.2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [mul_smul_comm]
      _ = a := by rw [hone, mul_one]
  have hlmul : Algebra.lmul R A x =
      dualTensorHom R A A (∑ p ∈ S, (τ.comp (LinearMap.mulLeft R (x * p.1))) ⊗ₜ[R] p.2) := by
    apply LinearMap.ext
    intro m
    rw [map_sum, LinearMap.sum_apply]
    simp only [dualTensorHom_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    have := key (x * m)
    calc Algebra.lmul R A x m = x * m := rfl
      _ = ∑ p ∈ S, τ (x * m * p.1) • p.2 := this.symm
      _ = ∑ p ∈ S, τ (x * p.1 * m) • p.2 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [mul_right_comm]
  rw [Algebra.trace_apply, hlmul, LinearMap.trace_eq_contract_apply, map_sum]
  simp only [contractLeft_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rw [← map_sum]
  congr 1
  rw [hS, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [LinearMap.mul'_apply]
  ring

end

private theorem solution
    (R : Type*) [CommRing R] (A : Type*) [CommRing A] [Algebra R A] [Module.Finite R A]
        [Module.Free R A]
    (τ : Module.Dual R A) (Δ : A ⊗[R] A)
    (hbal : ∀ s : A, (s ⊗ₜ[R] (1 : A)) * Δ = ((1 : A) ⊗ₜ[R] s) * Δ)
    (hτ : TensorProduct.lid R A (LinearMap.rTensor A τ Δ) = 1) (x : A) :
    Algebra.trace R A x = τ (LinearMap.mul' R A Δ * x) :=
  main R A τ Δ hbal hτ x
end JacobianSquarePresentation.TraceDualLmul

namespace JacobianSquarePresentation.DualJacobian

open scoped TensorProduct

private theorem solution
    (R : Type*) [CommRing R] {m : ℕ} (f : Fin m → MvPolynomial (Fin m) R)
    [Module.Finite R (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range f))]
    [Module.Free R (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range f))] :
    ∃ τ : (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range f)) →ₗ[R] R,
      Function.Bijective (fun a : MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range f) =>
        τ.comp (LinearMap.mulLeft R a)) ∧
      ∀ a : MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range f),
        Algebra.trace R _ a =
          τ (Ideal.Quotient.mk (Ideal.span (Set.range f))
              (Matrix.det (Matrix.of fun i j => MvPolynomial.pderiv j (f i))) * a) := by
  classical
  choose a ha using fun i => JacobianSquarePresentation.TmulSubSum.solution R (f i)
  let A := MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range f)
  let Δ : A ⊗[R] A := Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R (Ideal.span (Set.range f)))
      (Ideal.Quotient.mkₐ R (Ideal.span (Set.range f))) (Matrix.det (Matrix.of a))
  let θ : Module.Dual R A → A := fun φ => Algebra.TensorProduct.lid R A (LinearMap.rTensor A φ Δ)
  have hθ : Function.Bijective θ := JacobianSquarePresentation.BezoutianSquare.solution R f a ha
  have hbal : ∀ s : A, (s ⊗ₜ[R] (1 : A)) * Δ = ((1 : A) ⊗ₜ[R] s) * Δ :=
    fun s => JacobianSquarePresentation.BezoutianTmul.solution R f a ha s
  have hlin : ∀ (φ : Module.Dual R A) (s : A), θ (φ.comp (LinearMap.mulLeft R s)) = s * θ φ :=
    fun φ s => lid_rTensor_comp_mulLeft R A Δ hbal φ s
  obtain ⟨τ, hτ⟩ := hθ.2 1
  refine ⟨τ, ⟨?_, ?_⟩, ?_⟩
  · intro s s' hss'
    have h := congrArg θ hss'
    simp only [hlin, hτ, mul_one] at h
    exact h
  · intro φ
    refine ⟨θ φ, hθ.1 ?_⟩
    change θ (τ.comp (LinearMap.mulLeft R (θ φ))) = θ φ
    rw [hlin, hτ, mul_one]
  · intro x
    have hmul : ∀ z : A ⊗[R] A, LinearMap.mul' R A z = Algebra.TensorProduct.lmul' (S := A) R z :=
        fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul u v => simp
      | add u v hu hv => simp only [map_add, hu, hv]
    rw [JacobianSquarePresentation.TraceDualLmul.solution R A τ Δ hbal hτ x, hmul,
      JacobianSquarePresentation.LmulBezoutian.solution R f a ha]
end JacobianSquarePresentation.DualJacobian

namespace JacobianSquarePresentation.IsUnitDetDual

open scoped TensorProduct

section

open Module

variable (R : Type*) [CommRing R] (A : Type*) [CommRing A] [Algebra R A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def dualMulMap (τ : Dual R A) : A →ₗ[R] Dual R A := (LinearMap.mul R A).compr₂ τ

private theorem coe_dualMulMap (τ : Dual R A) :
    ⇑(dualMulMap R A τ) = fun a : A => τ.comp (LinearMap.mulLeft R a) := by
  funext a
  apply LinearMap.ext
  intro x
  rfl

private theorem main4 (b : Basis ι R A) (τ : Dual R A)
    (hτ : Function.Bijective (fun a : A => τ.comp (LinearMap.mulLeft R a))) :
    IsUnit (Matrix.of fun i j => τ (b i * b j)).det := by
  have hbij : Function.Bijective (dualMulMap R A τ) := by rw [coe_dualMulMap]; exact hτ
  let e : A ≃ₗ[R] Dual R A := LinearEquiv.ofBijective (dualMulMap R A τ) hbij
  have hmat : LinearMap.toMatrix b b.dualBasis (e : A →ₗ[R] Dual R A) =
      (Matrix.of fun i j => τ (b i * b j)).transpose := by
    ext i j
    rw [LinearMap.toMatrix_apply, Basis.dualBasis_repr, Matrix.transpose_apply, Matrix.of_apply]
    change dualMulMap R A τ (b j) (b i) = τ (b j * b i)
    rfl
  have h := LinearEquiv.isUnit_det e b b.dualBasis
  rwa [hmat, Matrix.det_transpose] at h

end

private theorem solution
    (R : Type*) [CommRing R] (A : Type*) [CommRing A] [Algebra R A]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R A) (τ : Module.Dual R A)
    (hτ : Function.Bijective (fun a : A => τ.comp (LinearMap.mulLeft R a))) :
    IsUnit (Matrix.of fun i j => τ (b i * b j)).det :=
  main4 R A b τ hτ
end JacobianSquarePresentation.IsUnitDetDual

namespace JacobianSquarePresentation.Assembly

open scoped TensorProduct

private theorem solution
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] {A : Type*} [CommRing A]
        [Algebra R A]
    [Module.Free R A] [Module.Finite R A]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R A)
    {m : ℕ} (f : Fin m → MvPolynomial (Fin m) R)
    (e : (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range f)) ≃ₐ[R] A) :
    Associated (Algebra.discr R b) (Algebra.norm R (e (Ideal.Quotient.mk _
        (Matrix.det (Matrix.of fun i j => MvPolynomial.pderiv j (f i)))))) := by
  classical
  have : Module.Free R (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range f)) :=
      Module.Free.of_equiv e.toLinearEquiv.symm
  have : Module.Finite R (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range f)) :=
      Module.Finite.equiv e.toLinearEquiv.symm
  obtain ⟨τ, hτbij, htr⟩ :=
    JacobianSquarePresentation.DualJacobian.solution R f
  set J : MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range f) :=
    Ideal.Quotient.mk (Ideal.span (Set.range f)) (Matrix.det (Matrix.of fun i j =>
        MvPolynomial.pderiv j (f i))) with hJ
  let b' : Module.Basis ι R (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range f)) :=
      b.map e.toLinearEquiv.symm
  have hb' : ∀ i, b' i = e.symm (b i) := fun i => by simp [b']
  have hdisc : Algebra.discr R b = (Matrix.of fun i j => τ (J * b' i * b' j)).det := by
    rw [Algebra.discr_eq_discr_of_algEquiv b e.symm, Algebra.discr_def]
    congr 1
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.of_apply, htr, mul_assoc]
    simp only [Function.comp_apply, hb']
  have hnorm : Algebra.norm R (e J) = Algebra.norm R J := Algebra.norm_eq_of_algEquiv e J
  rw [hdisc, Algebra.det_dual_mul_mul_eq_norm_mul_det R _ b' τ J]
  change Associated (Algebra.norm R J * (Matrix.of fun i j => τ (b' i * b' j)).det)
      (Algebra.norm R (e _))
  rw [hnorm]
  obtain ⟨u, hu⟩ := JacobianSquarePresentation.IsUnitDetDual.solution R _ b' τ hτbij
  rw [← hu]
  exact (associated_mul_unit_right (Algebra.norm R J) u u.isUnit).symm
end JacobianSquarePresentation.Assembly

/-- Let `R` be a Noetherian domain and `A` a finite free `R`-algebra presented as
`R[X₁, …, Xₘ] ⧸ (f₁, …, fₘ)` by `e`. Then the discriminant of any basis of `A` is
associated to the norm of the image under `e` of the Jacobian determinant
`det (∂fᵢ/∂Xⱼ)`. -/
public theorem Algebra.associated_discr_norm_jacobianDet_of_square_presentation
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] {A : Type*} [CommRing A]
    [Algebra R A] [Module.Free R A] [Module.Finite R A]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R A)
    {m : ℕ} (f : Fin m → MvPolynomial (Fin m) R)
    (e : (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range f)) ≃ₐ[R] A) :
    Associated (Algebra.discr R b) (Algebra.norm R (e (Ideal.Quotient.mk _
      (Matrix.det (Matrix.of fun i j => MvPolynomial.pderiv j (f i)))))) :=
  JacobianSquarePresentation.Assembly.solution b f e
