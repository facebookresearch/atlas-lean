/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import MathlibExt.LinearAlgebra.InvariantFactorDecomposition
import MathlibExt.LinearAlgebra.InvariantFactorsUniqueness

/-!
# Products of two involutions in the general linear group

The forward implication is a group identity. For the converse, let the variable of the Laurent
polynomial ring act by the given automorphism. A conjugacy with its inverse is then semilinear
for the coefficient-preserving involution that inverts the variable. Invariant-factor uniqueness
over this PID makes each cyclic ideal stable under that involution. Applying it in each quotient
replaces the original conjugator by one whose square is the identity.
-/

namespace MathlibExt.LinearAlgebra.InvariantFactors

private abbrev CyclicCoords {R : Type*} [CommRing R] (r k : ℕ) (a : Fin k → R) :=
  (Fin r → R) × (∀ i : Fin k, R ⧸ Ideal.span ({a i} : Set R))

private lemma exists_cyclicCoords_twist {R : Type*} [CommRing R] (σ : R ≃+* R)
    (r k : ℕ) (a : Fin k → R) :
    ∃ F : CyclicCoords r k a ≃+ CyclicCoords r k (fun i => σ (a i)),
      ∀ (c : R) (x : CyclicCoords r k a), F (c • x) = σ c • F x := by
  let I (i : Fin k) := Ideal.span ({a i} : Set R)
  let K (i : Fin k) := Ideal.span ({σ (a i)} : Set R)
  let e (i : Fin k) : (R ⧸ I i) ≃+* (R ⧸ K i) :=
    Ideal.quotientEquiv (I i) (K i) σ (by simp [I, K, Ideal.map_span])
  refine ⟨(AddEquiv.piCongrRight fun _ : Fin r => σ.toAddEquiv).prodCongr
    (AddEquiv.piCongrRight fun i => (e i).toAddEquiv), ?_⟩
  intro c x
  apply Prod.ext
  · funext i
    exact map_mul σ c (x.1 i)
  · funext i
    change e i (c • x.2 i) = σ c • e i (x.2 i)
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (x.2 i)
    rw [← ht]
    exact congrArg (Ideal.Quotient.mk (K i)) (map_mul σ c t)

private lemma exists_cyclicCoords_involution {R : Type*} [CommRing R] (σ : R ≃+* R)
    (hσ : Function.Involutive σ) (r k : ℕ) (a : Fin k → R)
    (ha : ∀ i, Associated (a i) (σ (a i))) :
    ∃ J : CyclicCoords r k a ≃+ CyclicCoords r k a, Function.Involutive J ∧
      ∀ (c : R) (x : CyclicCoords r k a), J (c • x) = σ c • J x := by
  let I (i : Fin k) := Ideal.span ({a i} : Set R)
  let e (i : Fin k) : (R ⧸ I i) ≃+* (R ⧸ I i) := Ideal.quotientEquiv (I i) (I i) σ (by
    simp only [I, Ideal.map_span, Set.image_singleton, RingEquiv.coe_toRingHom]
    exact le_antisymm (Ideal.span_singleton_le_span_singleton.mpr (ha i).symm.dvd)
      (Ideal.span_singleton_le_span_singleton.mpr (ha i).dvd))
  refine ⟨(AddEquiv.piCongrRight fun _ : Fin r => σ.toAddEquiv).prodCongr
    (AddEquiv.piCongrRight fun i => (e i).toAddEquiv), ?_, ?_⟩
  · intro x
    apply Prod.ext
    · funext i
      exact hσ (x.1 i)
    · funext i
      change e i (e i (x.2 i)) = x.2 i
      obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (x.2 i)
      rw [← ht]
      exact congrArg (Ideal.Quotient.mk (I i)) (hσ t)
  · intro c x
    apply Prod.ext
    · funext i
      exact map_mul σ c (x.1 i)
    · funext i
      change e i (c • x.2 i) = σ c • e i (x.2 i)
      obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (x.2 i)
      rw [← ht]
      exact congrArg (Ideal.Quotient.mk (I i)) (map_mul σ c t)

/-- On a finitely generated module over a PID, a semilinear self-equivalence for an involution
`σ` of the ring can be replaced by an involutive one for the same `σ`. -/
private theorem exists_involutive_semilinear_of_pid
    {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (σ : R ≃+* R) (hσ : Function.Involutive σ)
    (C : M ≃+ M) (hC : ∀ (c : R) (x : M), C (c • x) = σ c • C x) :
    ∃ J : M ≃+ M, Function.Involutive J ∧
      ∀ (c : R) (x : M), J (c • x) = σ c • J x := by
  obtain ⟨r, k, a, ha₀, ha₁, ha, ⟨e⟩⟩ := exists_invariantFactorDecomposition (R := R) M
  obtain ⟨F, hF⟩ := exists_cyclicCoords_twist σ r k a
  let e' : M ≃ₗ[R] CyclicCoords r k (fun i => σ (a i)) :=
    { (C.trans e.toAddEquiv).trans F with
      map_smul' := by
        intro c x
        change F (e (C (c • x))) = c • F (e (C x))
        rw [hC, e.map_smul, hF, hσ] }
  obtain ⟨_, _, hassoc⟩ := invariantFactors_unique a (fun i => σ (a i))
    ha₀ (fun i => by simpa using ha₀ i)
    ha₁ (fun i hi => ha₁ i (by simpa using hi.map σ.symm.toMonoidHom))
    ha (fun i j hij => map_dvd σ (ha i j hij)) e e'
  obtain ⟨J, hJ, hJs⟩ := exists_cyclicCoords_involution σ hσ r k a hassoc
  refine ⟨(e.toAddEquiv.trans J).trans e.symm.toAddEquiv, ?_, ?_⟩
  · intro x
    change e.symm (J (e (e.symm (J (e x))))) = x
    rw [e.apply_symm_apply, hJ, e.symm_apply_apply]
  · intro c x
    change e.symm (J (e (c • x))) = σ c • e.symm (J (e x))
    rw [e.map_smul, hJs, e.symm.map_smul]

end MathlibExt.LinearAlgebra.InvariantFactors

namespace LaurentPolynomial

open Polynomial

private theorem laurent_principal (K : Type*) [Field K] :
    IsPrincipalIdealRing (LaurentPolynomial K) where
  principal I := by
    classical
    rw [← IsLocalization.map_under (Submonoid.powers (X : K[X])) (LaurentPolynomial K) I]
    exact (IsPrincipalIdealRing.principal (I.under K[X])).map_ringHom _

end LaurentPolynomial

namespace LinearEquiv

open LaurentPolynomial

universe u v

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

/-- Evaluate a Laurent polynomial at an automorphism, in the possibly noncommutative
endomorphism algebra. -/
private noncomputable def laurentAction (A : V ≃ₗ[K] V) :
    LaurentPolynomial K →ₐ[K] Module.End K V :=
  AddMonoidAlgebra.lift K (Module.End K V) ℤ
    { toFun := fun n ↦ (A ^ n.toAdd).toLinearMap
      map_one' := by change (A ^ (0 : ℤ)).toLinearMap = 1; rw [zpow_zero]; rfl
      map_mul' := fun m n ↦ by
        change (A ^ (m.toAdd + n.toAdd)).toLinearMap = _
        rw [zpow_add]; rfl }

/-- The module in which the Laurent variable acts by `A`. Not a global instance. -/
private noncomputable abbrev laurentModule (A : V ≃ₗ[K] V) : Module (LaurentPolynomial K) V :=
  Module.compHom V A.laurentAction.toRingHom

private theorem laurentModule_T_smul (A : V ≃ₗ[K] V) (n : ℤ) (x : V) :
    letI := A.laurentModule
    (T n : LaurentPolynomial K) • x = (A ^ n) x := by
  change A.laurentAction (T n) x = _
  simp only [laurentAction, T, AddMonoidAlgebra.lift_single, one_smul]
  rfl

private theorem laurentModule_C_smul (A : V ≃ₗ[K] V) (c : K) (x : V) :
    letI := A.laurentModule
    C c • x = c • x := by
  change A.laurentAction (C c) x = _
  rw [C_eq_algebraMap, AlgHom.commutes]
  rfl

/-- A conjugacy from `A` to its inverse intertwines the entire Laurent action with inversion. -/
private theorem laurentModule_map_smul (A P : V ≃ₗ[K] V) (hP : ∀ x, P (A x) = A.symm (P x)) :
    letI := A.laurentModule
    ∀ (p : LaurentPolynomial K) (x : V), P (p • x) = invert p • P x := by
  let := A.laurentModule
  have h : SemiconjBy P A A⁻¹ := LinearEquiv.ext hP
  intro p x
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [add_smul, map_add, hp, hq]
  | C_mul_T n c =>
    simp only [map_mul, invert_C, invert_T, mul_smul, laurentModule_C_smul, map_smul,
      laurentModule_T_smul]
    congr 1
    have hn := h.zpow_right n
    rw [inv_zpow, ← zpow_neg] at hn
    exact LinearEquiv.congr_fun hn x

/-- Finite generation over the field implies finite generation for the Laurent action. -/
private theorem laurentModule_finite (A : V ≃ₗ[K] V) [FiniteDimensional K V] :
    letI := A.laurentModule
    Module.Finite (LaurentPolynomial K) V := by
  let := A.laurentModule
  let : IsScalarTower K (LaurentPolynomial K) V :=
    IsScalarTower.of_algebraMap_smul (laurentModule_C_smul A)
  exact Module.Finite.of_restrictScalars_finite K (LaurentPolynomial K) V

/-- Reduction of involutive reversal of a linear automorphism to normalization of
inversion-semilinear additive equivalences of finite Laurent modules. -/
private theorem exists_involutive_reverser_of_laurent [FiniteDimensional K V]
    (A P : V ≃ₗ[K] V) (hP : ∀ x, P (A x) = A.symm (P x)) :
    ∃ J : V ≃ₗ[K] V, Function.Involutive J ∧ ∀ x, J (A x) = A.symm (J x) := by
  let := A.laurentModule
  have : Module.Finite (LaurentPolynomial K) V := A.laurentModule_finite
  let _ := LaurentPolynomial.laurent_principal K
  obtain ⟨g, hg, hσ₀⟩ :=
    MathlibExt.LinearAlgebra.InvariantFactors.exists_involutive_semilinear_of_pid
      (invert (R := K)).toRingEquiv involutive_invert P.toAddEquiv (laurentModule_map_smul A P hP)
  have hσ (r : LaurentPolynomial K) (x : V) : g (r • x) = invert r • g x := hσ₀ r x
  let J : V ≃ₗ[K] V :=
    { g with
      map_smul' := fun c x ↦ by
        change g (c • x) = c • g x
        simpa only [invert_C, laurentModule_C_smul] using hσ (C c) x }
  refine ⟨J, hg, fun x ↦ ?_⟩
  change g (A x) = A.symm (g x)
  simpa only [invert_T, laurentModule_T_smul, zpow_one, zpow_neg, coe_inv] using
    hσ (T 1) x

end LinearEquiv

private theorem exists_involutions_of_reverser {G : Type*} [Group G] (A : G)
    (S : G) (hs : S ^ 2 = 1) (hr : S * A = A⁻¹ * S) :
    ∃ U V : G, U ^ 2 = 1 ∧ V ^ 2 = 1 ∧ A = U * V := by
  have hs' : S * S = 1 := by simpa only [sq] using hs
  refine ⟨S, S * A, hs, ?_, ?_⟩
  · calc
      (S * A) ^ 2 = (A⁻¹ * S) * (S * A) := by rw [sq]; exact congrArg (· * (S * A)) hr
      _ = A⁻¹ * (S * S) * A := by simp only [mul_assoc]
      _ = 1 := by simp [hs']
  · rw [← mul_assoc, hs', one_mul]

private theorem conjugate_inv_of_involutions {G : Type*} [Group G] (A : G)
    (h : ∃ S T : G, S ^ 2 = 1 ∧ T ^ 2 = 1 ∧ A = S * T) :
    ∃ P : G, P * A * P⁻¹ = A⁻¹ := by
  obtain ⟨S, T, hS, hT, rfl⟩ := h
  have htinv : T⁻¹ = T := inv_eq_of_mul_eq_one_right (by simpa only [sq] using hT)
  refine ⟨S, ?_⟩
  rw [← mul_assoc S S T, ← sq, hS, one_mul, mul_inv_rev, htinv]

namespace Matrix.GeneralLinearGroup

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- **Two-involution factorizations in the general linear group over any field.**
For an invertible matrix $A$ over a field, there exist matrices $S,T$ over the same field with
$S^2=T^2=I$ and $A=ST$ if and only if $PAP^{-1}=A^{-1}$ for some invertible $P$. The factors
may be the identity. No restriction on the characteristic or splitting of the characteristic
polynomial is imposed.

Source: C. de Seguins Pazzis, *Products of involutions in the stable general linear group*,
J. Algebra 530 (2019), 235–289, [DOI](https://doi.org/10.1016/j.jalgebra.2019.04.009), read in
[arXiv:1808.01579v1](https://arxiv.org/pdf/1808.01579v1#page=5), §1.1 and Theorem 1.2(i), p. 5.
The classical characterization is attributed there to Wonenburger, Djoković and Hoffman–Paige.
The finite-index formulation, including the empty matrix, is derived here. -/
public theorem exists_mul_involutions_iff_conjugate_inv (A : GeneralLinearGroup ι K) :
    (∃ S T : GeneralLinearGroup ι K, S ^ 2 = 1 ∧ T ^ 2 = 1 ∧ A = S * T) ↔
      ∃ P : GeneralLinearGroup ι K, P * A * P⁻¹ = A⁻¹ := by
  refine ⟨conjugate_inv_of_involutions A, ?_⟩
  rintro ⟨P, hP⟩
  let e : GeneralLinearGroup ι K ≃* ((ι → K) ≃ₗ[K] (ι → K)) :=
    toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv K (ι → K))
  have hpa : P * A = A⁻¹ * P := by rw [← hP]; group
  have eqn : e P * e A = (e A)⁻¹ * e P := by simpa using congrArg e hpa
  obtain ⟨J, hJJ, hJA⟩ := LinearEquiv.exists_involutive_reverser_of_laurent (e A) (e P)
    (fun x => DFunLike.congr_fun eqn x)
  let S := e.symm J
  apply exists_involutions_of_reverser A S
  · apply e.injective; rw [map_pow, map_one, e.apply_symm_apply, sq]; exact LinearEquiv.ext hJJ
  · apply e.injective; rw [map_mul, map_mul, map_inv, e.apply_symm_apply]; exact LinearEquiv.ext hJA
end Matrix.GeneralLinearGroup
