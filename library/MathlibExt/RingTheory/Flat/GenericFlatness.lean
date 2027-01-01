/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_Module_Flat_exists_ne_zero_flat_localization_tensorProduct.lean`
and
`P2M/Sol/S_Module_Flat_exists_ne_zero_flat_localization_tensorProduct.lean`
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
removed and the names restated in Mathlib style.
-/


module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.FiniteType
public import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Generic flatness

Let `A` be a Noetherian domain, `B` a finite type `A`-algebra and `M` a finite `B`-module. Then
there is a nonzero `a : A` such that the localization of `M` at the powers of `a` is flat over `A`.

## Main results

* `Module.Flat.exists_ne_zero_flat_localization_tensorProduct`

## References

* [Stacks Project, Lemma 10.118.1 (Tag 051R)](https://stacks.math.columbia.edu/tag/051R), which
  proves that the localization is free over the localization of `A`
-/

@[expose] public section

open TensorProduct

namespace Module.Flat.GenericFlatness

variable {A : Type*} [CommRing A]

/-- `KT a M`: every element of the kernel of `M ⊗ I → M ⊗ A` is killed by a power of `a`. -/
private def KT (a : A) (M : Type*) [AddCommGroup M] [Module A M] : Prop :=
  ∀ (I : Ideal A) (k : M ⊗[A] I), LinearMap.lTensor M I.subtype k = 0 → ∃ n : ℕ, a ^ n • k = 0

section Basic

variable {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- If, for every ideal `I` of `A`, every element of the kernel of `M ⊗ I → M ⊗ A` is killed by a
power of `a`, and `a` divides `b`, then every such element is killed by a power of `b`. -/
private lemma KT.of_dvd {a b : A} (h : KT a M) (hab : a ∣ b) : KT b M := fun I k hk => by
  obtain ⟨n, hn⟩ := h I k hk
  obtain ⟨c, rfl⟩ := hab
  exact ⟨n, by rw [mul_pow, mul_comm, mul_smul, hn, smul_zero]⟩

private lemma KT.of_pow {a : A} {m : ℕ} (h : KT (a ^ m) M) : KT a M := fun I k hk => by
  obtain ⟨n, hn⟩ := h I k hk
  exact ⟨m * n, by rw [pow_mul, hn]⟩

/-- For an `A`-linear map `g : M → N` and an ideal `I` of `A`, the two composites
`M ⊗ I → N ⊗ I → N ⊗ A` and `M ⊗ I → M ⊗ A → N ⊗ A` agree. -/
private lemma lTensor_rTensor (g : M →ₗ[A] N) (I : Ideal A) (k : M ⊗[A] I) :
    LinearMap.lTensor N I.subtype (LinearMap.rTensor I g k) =
      LinearMap.rTensor A g (LinearMap.lTensor M I.subtype k) := by
  rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
    LinearMap.comp_apply]

/-- For an injective `A`-linear map `ι : M → N` and an ideal `I` of `A`, an element of `M ⊗ I` whose
image in `N ⊗ I` maps to zero in `N ⊗ A` maps to zero in `M ⊗ A`. -/
private lemma lTensor_eq_zero_of_injective {ι : M →ₗ[A] N} (hι : Function.Injective ι)
    {I : Ideal A} {k : M ⊗[A] I}
    (hk : LinearMap.lTensor N I.subtype (LinearMap.rTensor I ι k) = 0) :
    LinearMap.lTensor M I.subtype k = 0 :=
  Module.Flat.rTensor_preserves_injective_linearMap ι hι (by rw [← lTensor_rTensor, hk, map_zero])

private lemma KT.of_linearEquiv {a : A} (e : M ≃ₗ[A] N) (h : KT a M) : KT a N := fun I k hk => by
  obtain ⟨k, rfl⟩ := LinearMap.rTensor_surjective I e.surjective k
  obtain ⟨n, hn⟩ := h I k (lTensor_eq_zero_of_injective e.injective hk)
  exact ⟨n, by rw [← map_smul, hn, map_zero]⟩

end Basic

section Extension

variable {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
  [AddCommGroup M₃] [Module A M₃]

private theorem KT.extension {a₁ a₃ : A} (ι : M₁ →ₗ[A] M₂) (π : M₂ →ₗ[A] M₃)
    (hι : Function.Injective ι) (hex : Function.Exact ι π) (hπ : Function.Surjective π)
    (h₁ : KT a₁ M₁) (h₃ : KT a₃ M₃) : KT (a₁ * a₃) M₂ := by
  intro I k hk
  obtain ⟨n, hn⟩ := h₃ I (LinearMap.rTensor I π k) (by rw [lTensor_rTensor, hk, map_zero])
  obtain ⟨y, hy⟩ := (_root_.rTensor_exact (↥I) hex hπ (a₃ ^ n • k)).mp (by rw [map_smul, hn])
  obtain ⟨m, hm⟩ := h₁ I y (lTensor_eq_zero_of_injective hι (by rw [hy, map_smul, hk, smul_zero]))
  refine ⟨m + n, ?_⟩
  have e1 : (a₁ * a₃) ^ (m + n) = (a₁ ^ n * a₃ ^ m) * (a₁ ^ m * a₃ ^ n) := by ring
  rw [e1, mul_smul, mul_smul (a₁ ^ m), ← hy, ← map_smul, hm, map_zero, smul_zero]

end Extension

section Union

variable {M : Type*} [AddCommGroup M] [Module A M]

private theorem KT.of_directed_cover {ι' : Type*} (N : ι' → Submodule A M)
    (hdir : Directed (· ≤ ·) N) (hcov : ∀ m : M, ∃ i, m ∈ N i) {a : A}
    (h : ∀ i, KT a (N i)) : KT a M := by
  intro I k hk
  obtain ⟨P, hP, hkP⟩ := TensorProduct.exists_finite_submodule_left_of_setFinite {k}
    (Set.finite_singleton k)
  obtain ⟨i, hi⟩ : ∃ i, P ≤ N i := by
    obtain ⟨s, rfl⟩ := Module.Finite.iff_fg.mp hP
    choose j hj using hcov
    have : Nonempty ι' := ⟨j 0⟩
    classical
    obtain ⟨i, hi⟩ := hdir.finset_le (s.image j)
    exact ⟨i, Submodule.span_le.mpr fun m hm => hi _ (Finset.mem_image_of_mem j hm) (hj m)⟩
  obtain ⟨k', rfl⟩ := hkP rfl
  rw [← Submodule.subtype_comp_inclusion P (N i) hi, LinearMap.rTensor_comp,
    LinearMap.comp_apply] at hk ⊢
  obtain ⟨n, hn⟩ := h i I _ (lTensor_eq_zero_of_injective (N i).injective_subtype hk)
  exact ⟨n, by rw [← map_smul, hn, map_zero]⟩

end Union

section Base

variable [IsDomain A] [IsNoetherianRing A] {M : Type*} [AddCommGroup M] [Module A M]
  [Module.Finite A M]

open nonZeroDivisors in
private theorem base_case : ∃ a : A, a ≠ 0 ∧ KT a M := by
  have := Module.finitePresentation_of_finite A M
  have : Module.Free (FractionRing A) (LocalizedModule A⁰ M) := .of_divisionRing _ _
  obtain ⟨a, ha, _, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers A⁰
    (LocalizedModule.mkLinearMap A⁰ M) (FractionRing A)
  have : Module.Flat A (LocalizedModule.Away a M) := .trans A (Localization (.powers a)) _
  refine ⟨a, nonZeroDivisors.ne_zero ha, fun I k hk => ?_⟩
  let g := LocalizedModule.mkLinearMap (.powers a) M
  have h : TensorProduct.AlgebraTensorModule.rTensor A I g k = 0 :=
    Module.Flat.lTensor_preserves_injective_linearMap I.subtype I.injective_subtype
      ((lTensor_rTensor g I k).trans (by rw [hk, map_zero, map_zero]))
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff (.powers a) _).mp h
  exact ⟨n, hn⟩

end Base

section Filt

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  (f : M →ₗ[R] M) (M' : Submodule R M)

/-- The filtration `M' ⊔ f M' ⊔ ... ⊔ f^i M'`. -/
private def filt : ℕ → Submodule R M
  | 0 => M'
  | i + 1 => filt i ⊔ M'.map (f ^ (i + 1))

private lemma filt_zero : filt f M' 0 = M' := rfl

private lemma filt_succ (i : ℕ) : filt f M' (i + 1) = filt f M' i ⊔ M'.map (f ^ (i + 1)) := rfl

private lemma filt_le_succ (i : ℕ) : filt f M' i ≤ filt f M' (i + 1) := by
  rw [filt_succ]; exact le_sup_left

private lemma filt_mono : Monotone (filt f M') := monotone_nat_of_le_succ (filt_le_succ f M')

private lemma map_filt_le (i : ℕ) : (filt f M' i).map f ≤ filt f M' (i + 1) := by
  induction i with
  | zero =>
    rw [filt_succ, filt_zero, pow_one]
    exact le_sup_right
  | succ i ih =>
    rw [filt_succ, Submodule.map_sup, filt_succ f M' (i + 1)]
    refine sup_le (ih.trans (filt_le_succ f M' _)) ?_
    rw [← Submodule.map_comp]
    have : f ∘ₗ f ^ (i + 1) = f ^ (i + 1 + 1) := by rw [pow_succ' f (i + 1)]; rfl
    rw [this]
    exact le_sup_right

private lemma pow_apply_mem_filt {i : ℕ} {x : M} (hx : x ∈ filt f M' i) (j : ℕ) :
    (f ^ j) x ∈ filt f M' (i + j) := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ← add_assoc]
    exact map_filt_le f M' _ (Submodule.mem_map_of_mem ih)

private lemma pow_apply_mem_filt' (m : M') (j : ℕ) : (f ^ j) (m : M) ∈ filt f M' j := by
  simpa using pow_apply_mem_filt f M' (i := 0) m.2 j

private def K (i : ℕ) : Submodule R M' := ((filt f M' i).comap (f ^ (i + 1))).comap M'.subtype

private lemma mem_K (i : ℕ) (m : M') : m ∈ K f M' i ↔ (f ^ (i + 1)) (m : M) ∈ filt f M' i :=
  Iff.rfl

private lemma K_mono : Monotone (K f M') := by
  refine monotone_nat_of_le_succ fun i m hm => ?_
  rw [mem_K] at hm ⊢
  rw [pow_succ', mul_apply_eq_comp]
  exact map_filt_le f M' i (Submodule.mem_map_of_mem hm)

private abbrev Gr (i : ℕ) :=
  ↥(filt f M' (i + 1)) ⧸ (filt f M' i).comap (filt f M' (i + 1)).subtype

private def toGr (i : ℕ) : M' →ₗ[R] Gr f M' i :=
  ((filt f M' i).comap (filt f M' (i + 1)).subtype).mkQ ∘ₗ
    (LinearMap.codRestrict (filt f M' (i + 1)) ((f ^ (i + 1)) ∘ₗ M'.subtype)
      (fun m => pow_apply_mem_filt' f M' m (i + 1)))

private lemma toGr_apply (i : ℕ) (m : M') :
    toGr f M' i m =
      Submodule.Quotient.mk ⟨(f ^ (i + 1)) (m : M), pow_apply_mem_filt' f M' m (i + 1)⟩ :=
  rfl

private lemma ker_toGr (i : ℕ) : LinearMap.ker (toGr f M' i) = K f M' i := by
  rw [toGr, LinearMap.ker_comp, Submodule.ker_mkQ]
  rfl

private lemma toGr_surjective (i : ℕ) : Function.Surjective (toGr f M' i) := by
  intro q
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ q
  rw [filt_succ] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨m, hm, rfl⟩ := Submodule.mem_map.mp hz
  refine ⟨⟨m, hm⟩, ?_⟩
  rw [toGr_apply, Submodule.mkQ_apply, eq_comm, Submodule.Quotient.eq, Submodule.mem_comap]
  simpa using hy

private noncomputable def grEquiv (i : ℕ) : (M' ⧸ K f M' i) ≃ₗ[R] Gr f M' i :=
  (Submodule.quotEquivOfEq _ _ (ker_toGr f M' i).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (toGr_surjective f M' i))

section WithBase

variable [Algebra A R] [Module A M] [IsScalarTower A R M]

private theorem KT_filt_succ {a : A} (i : ℕ) (ih : KT a (filt f M' i))
    (hGr : KT a (Gr f M' i)) : KT a (filt f M' (i + 1)) := by
  let ι : ↥(filt f M' i) →ₗ[A] ↥(filt f M' (i + 1)) :=
    (Submodule.inclusion (filt_le_succ f M' i)).restrictScalars A
  let π : ↥(filt f M' (i + 1)) →ₗ[A] Gr f M' i :=
    ((filt f M' i).comap (filt f M' (i + 1)).subtype).mkQ.restrictScalars A
  have hι : Function.Injective ι := Submodule.inclusion_injective (filt_le_succ f M' i)
  have hπ : Function.Surjective π := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨x, rfl⟩
  have hex : Function.Exact ι π := by
    intro x
    change Submodule.Quotient.mk x = 0 ↔
      x ∈ LinearMap.range (Submodule.inclusion (filt_le_succ f M' i))
    rw [Submodule.Quotient.mk_eq_zero, Submodule.range_inclusion]
  have h := KT.extension ι π hι hex hπ ih hGr
  rw [← pow_two] at h
  exact h.of_pow

end WithBase

end Filt

section Step

universe uM

variable {B' : Type*} [CommRing B'] [Algebra A B'] [IsNoetherianRing B'] [IsDomain A]

open Polynomial in
private theorem poly_step
    (IH : ∀ (N : Type uM) [AddCommGroup N] [Module A N] [Module B' N] [IsScalarTower A B' N]
      [Module.Finite B' N], ∃ a : A, a ≠ 0 ∧ KT a N)
    (M : Type uM) [AddCommGroup M] [Module A M] [Module B' M] [Module B'[X] M]
    [IsScalarTower A B' M] [IsScalarTower B' B'[X] M] [Module.Finite B'[X] M] :
    ∃ a : A, a ≠ 0 ∧ KT a M := by
  classical
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := B'[X]) (M := M)
  let M' : Submodule B' M := Submodule.span B' (G : Set M)
  have : Module.Finite B' M' := Module.Finite.iff_fg.mpr (Submodule.fg_span G.finite_toSet)
  have : IsNoetherian B' M' := isNoetherian_of_isNoetherianRing_of_finite B' M'
  let f : M →ₗ[B'] M := Algebra.lsmul B' B' M (X : B'[X])
  obtain ⟨i₀, hi₀⟩ :=
    (monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian B' M'))
      ⟨K f M', K_mono f M'⟩
  simp only [OrderHom.coe_mk] at hi₀
  have hpieces : ∀ i, ∃ a : A, a ≠ 0 ∧ KT a (M' ⧸ K f M' i) := fun i => IH (↥M' ⧸ K f M' i)
  choose aa haa hKT using hpieces
  obtain ⟨a₀, ha₀, hKT₀⟩ := IH M'
  let a : A := a₀ * ∏ i ∈ Finset.range (i₀ + 1), aa i
  have ha : a ≠ 0 := mul_ne_zero ha₀ (Finset.prod_ne_zero_iff.mpr fun i _ => haa i)
  have hdvd : ∀ i ≤ i₀, aa i ∣ a := fun i hi =>
    (Finset.dvd_prod_of_mem aa (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).mul_left a₀
  have hall : ∀ i, KT a (M' ⧸ K f M' i) := by
    intro i
    have heq : K f M' (min i i₀) = K f M' i := by
      rcases le_total i i₀ with hi | hi
      · rw [min_eq_left hi]
      · rw [min_eq_right hi]
        exact hi₀ i hi
    exact ((hKT _).of_dvd (hdvd _ (min_le_right i i₀))).of_linearEquiv
      ((Submodule.quotEquivOfEq _ _ heq).restrictScalars A)
  have hfilt : ∀ i, KT a (filt f M' i) := by
    intro i
    induction i with
    | zero => exact hKT₀.of_dvd (dvd_mul_right _ _)
    | succ i ih =>
      exact KT_filt_succ f M' i ih ((hall i).of_linearEquiv ((grEquiv f M' i).restrictScalars A))
  have hcov : ∀ m : M, ∃ i, m ∈ filt f M' i := by
    intro m
    have hm : m ∈ Submodule.span B'[X] (G : Set M) := by rw [hG]; trivial
    induction hm using Submodule.span_induction with
    | mem x hx => exact ⟨0, Submodule.subset_span hx⟩
    | zero => exact ⟨0, Submodule.zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨i, hi⟩ := hx
      obtain ⟨j, hj⟩ := hy
      exact ⟨max i j, Submodule.add_mem _ (filt_mono f M' (le_max_left i j) hi)
        (filt_mono f M' (le_max_right i j) hj)⟩
    | smul q x _ hx =>
      obtain ⟨i, hi⟩ := hx
      refine ⟨i + q.natDegree, ?_⟩
      have hq : q • x = aeval f q x := by
        rw [aeval_algHom_apply, aeval_X_left_apply, Algebra.lsmul_apply]
      rw [hq, aeval_endomorphism, Polynomial.sum_def]
      exact Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _ <|
        filt_mono f M' (Nat.add_le_add_left (le_natDegree_of_mem_supp n hn) i)
          (pow_apply_mem_filt f M' hi n)
  refine ⟨a, ha, ?_⟩
  refine KT.of_directed_cover (ι' := ℕ) (fun i => (filt f M' i).restrictScalars A) ?_ hcov hfilt
  exact (Monotone.directed_le fun i j hij => (filt_mono f M' hij : _))

end Step

section Induction

universe uM

variable [IsDomain A] [IsNoetherianRing A]

private lemma finite_of_surjective_ringHom {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Surjective φ) (M : Type*) [AddCommGroup M] [Module S M]
    [Module R M] (hsmul : ∀ (r : R) (m : M), r • m = φ r • m) [Module.Finite S M] :
    Module.Finite R M := by
  let := φ.toAlgebra
  have : IsScalarTower R S M := .of_algebraMap_smul fun r m => (hsmul r m).symm
  have : Module.Finite R S := .of_surjective (Algebra.linearMap R S) hφ
  exact .trans S M

private theorem mvPolynomial_case (n : ℕ) :
    ∀ (M : Type uM) [AddCommGroup M] [Module A M] [Module (MvPolynomial (Fin n) A) M]
      [IsScalarTower A (MvPolynomial (Fin n) A) M] [Module.Finite (MvPolynomial (Fin n) A) M],
      ∃ a : A, a ≠ 0 ∧ KT a M := by
  induction n with
  | zero =>
    intro M _ _ _ _ _
    have : Module.Finite A (MvPolynomial (Fin 0) A) :=
      Module.Finite.equiv (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).toLinearEquiv.symm
    have : Module.Finite A M := Module.Finite.trans (MvPolynomial (Fin 0) A) M
    exact base_case
  | succ n ih =>
    intro M _ _ _ _ _
    let P := MvPolynomial (Fin n) A
    let e : MvPolynomial (Fin (n + 1)) A ≃ₐ[A] Polynomial P := MvPolynomial.finSuccEquiv A n
    let mPX : Module (Polynomial P) M := Module.compHom M e.symm.toRingEquiv.toRingHom
    let mP : Module P M := Module.compHom M (e.symm.toRingEquiv.toRingHom.comp Polynomial.C)
    have hPX : ∀ (q : Polynomial P) (m : M), q • m = e.symm q • m := fun _ _ => rfl
    have hP : ∀ (p : P) (m : M), p • m = e.symm (Polynomial.C p) • m := fun _ _ => rfl
    have : IsScalarTower A P M := IsScalarTower.of_algebraMap_smul fun r m => by
      rw [hP, ← Polynomial.algebraMap_apply, AlgEquiv.commutes, algebraMap_smul]
    have : IsScalarTower P (Polynomial P) M := IsScalarTower.of_algebraMap_smul fun p m => by
      rw [hPX, hP, Polynomial.algebraMap_eq]
    have : Module.Finite (Polynomial P) M :=
      finite_of_surjective_ringHom e.symm.toRingEquiv.toRingHom e.symm.surjective M
        (fun q m => hPX q m)
    exact poly_step (B' := P) (fun N _ _ _ _ _ => ih N) M

private theorem finiteType_case {B : Type*} [CommRing B] [Algebra A B] [Algebra.FiniteType A B]
    (M : Type uM) [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    [Module.Finite B M] : ∃ a : A, a ≠ 0 ∧ KT a M := by
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType A B)
  let P := MvPolynomial (Fin n) A
  let mP : Module P M := Module.compHom M φ.toRingHom
  have hP : ∀ (p : P) (m : M), p • m = φ p • m := fun _ _ => rfl
  have : IsScalarTower A P M := IsScalarTower.of_algebraMap_smul fun r m => by
    rw [hP, AlgHom.commutes, algebraMap_smul]
  have : Module.Finite P M := finite_of_surjective_ringHom φ.toRingHom hφ M hP
  exact mvPolynomial_case n M

end Induction

section Convert

variable {M M' : Type*} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']

/-- If, for every ideal `I` of `A`, every element of the kernel of `M ⊗ I → M ⊗ A` is killed by a
power of `a`, then any localization `g : M → M'` of `M` at the powers of `a` has `M'` flat over
`A`. -/
private theorem KT.flat {a : A} (h : KT a M) (g : M →ₗ[A] M')
    [IsLocalizedModule (Submonoid.powers a) g] : Module.Flat A M' := by
  rw [Module.Flat.iff_lTensor_injective']
  intro I
  let GX := TensorProduct.AlgebraTensorModule.rTensor A (↥I) g
  let GY := TensorProduct.AlgebraTensorModule.rTensor A A g
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨⟨k, s⟩, hk : s • z = GX k⟩ := IsLocalizedModule.surj (Submonoid.powers a) GX z
  have hGY : GY (LinearMap.lTensor M I.subtype k) = 0 :=
    (lTensor_rTensor g I k).symm.trans ((congrArg _ hk.symm).trans (by
      rw [Submonoid.smul_def, map_smul, hz, smul_zero]))
  obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers a) GY).mp hGY
  obtain ⟨n, hn⟩ := h I (t • k) (by rw [Submonoid.smul_def, map_smul]; exact ht)
  have hz' : (⟨a ^ n, n, rfl⟩ * t : Submonoid.powers a) • k = 0 := by rw [mul_smul]; exact hn
  apply IsLocalizedModule.smul_injective GX s
  dsimp only
  rw [hk, smul_zero]
  exact (IsLocalizedModule.eq_zero_iff (Submonoid.powers a) GX).mpr ⟨_, hz'⟩

end Convert

end Module.Flat.GenericFlatness

open Module.Flat.GenericFlatness in
/-- **Generic flatness.** A finite module over a finite type algebra `B` over a Noetherian domain
`A` becomes flat over `A` after inverting the image of some nonzero `a : A`.

Source: [Stacks Project, Lemma 10.118.1 (Tag 051R)](https://stacks.math.columbia.edu/tag/051R),
which proves the stronger statement that the localized module is free over the localization of
`A`. -/
public theorem Module.Flat.exists_ne_zero_flat_localization_tensorProduct
    {A B M : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [CommRing B] [Algebra A B]
    [Algebra.FiniteType A B] [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    [Module.Finite B M] :
    ∃ a : A, a ≠ 0 ∧
      Module.Flat A (Localization (Submonoid.powers (algebraMap A B a)) ⊗[B] M) := by
  obtain ⟨a, ha, hKT⟩ := finiteType_case (A := A) (B := B) M
  refine ⟨a, ha, ?_⟩
  have := IsLocalizedModule.restrictScalars_powers a
    (TensorProduct.mk B (Localization (Submonoid.powers (algebraMap A B a))) M 1)
  exact hKT.flat ((TensorProduct.mk B (Localization (Submonoid.powers (algebraMap A B a))) M
    1).restrictScalars A)
