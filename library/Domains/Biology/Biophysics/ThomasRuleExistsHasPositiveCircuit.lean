/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.ThomasRule
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Thomas' rule: multistationarity requires a positive circuit

Let `Ω = ∏_i Ω_i ⊆ ℝ^n` be a product of open intervals and `F : ℝ^n → ℝ^n` differentiable on
`Ω`. If `F` has two distinct nondegenerate zeros in `Ω`, then for every `I ⊆ {1, …, n}` and
every permutation `σ` there is `x ∈ Ω` such that the interaction graph of `σ τ_I J(x)` has a
positive circuit (Soulé 2003, Theorem 1).

The proof applies Theorem 1′
(`WantedExt.Biology.Biophysics.ThomasRuleWanted.eq_of_principalMinors_nonneg`) to the conjugated
map `x ↦ σ τ_I F(x)`: if no `σ τ_I J(x)` had a positive circuit, every principal minor of each
negated Jacobian would be nonnegative — each term of the determinant expansion is a product over
the permutation's cycles of negated circuit products — forcing at most one nondegenerate zero.

## Main definitions

* `WantedExt.Biology.Biophysics.ThomasRuleWanted.conjLin`,
  `WantedExt.Biology.Biophysics.ThomasRuleWanted.conjMap`: the linear sign-change and
  row-permutation map and the conjugated map `x ↦ σ τ_I F(x)`.

## Main results

* `WantedExt.Biology.Biophysics.ThomasRuleWanted.exists_hasPositiveCircuit`: Thomas' rule.

The proof's private helpers are
`WantedExt.Biology.Biophysics.ThomasRuleWanted.prod_cycle_le_zero`,
`WantedExt.Biology.Biophysics.ThomasRuleWanted.prod_support_cycle_le_zero`,
`WantedExt.Biology.Biophysics.ThomasRuleWanted.diag_le_zero`,
`WantedExt.Biology.Biophysics.ThomasRuleWanted.principalMinor_nonneg`,
`WantedExt.Biology.Biophysics.ThomasRuleWanted.conjMap_apply`,
`WantedExt.Biology.Biophysics.ThomasRuleWanted.hasFDerivAt_conjMap`,
`WantedExt.Biology.Biophysics.ThomasRuleWanted.differentiableAt_conjMap`,
`WantedExt.Biology.Biophysics.ThomasRuleWanted.jacobian_conjMap`,
`WantedExt.Biology.Biophysics.ThomasRuleWanted.conjMap_zero`,
`WantedExt.Biology.Biophysics.ThomasRuleWanted.permRows_eq_mul_permMatrix`,
`WantedExt.Biology.Biophysics.ThomasRuleWanted.tauSign_eq_diagonal_mul` and
`WantedExt.Biology.Biophysics.ThomasRuleWanted.det_jacobian_conjMap_ne_zero`.

## References

* C. Soulé, "Graphic requirements for multistationarity", ComPlexUs 1 (2003) 123–133,
  Sections 1–3, Theorems 1 and 1′ (arXiv:q-bio/0403033).
* D. Gale, H. Nikaido, "The Jacobian matrix and global univalence of mappings",
  Math. Ann. 159 (1965) 81–93.
-/

open scoped BigOperators

namespace WantedExt.Biology.Biophysics.ThomasRuleWanted

/-- Without a positive circuit, every cyclic product of entries of `M` is nonpositive. -/
private theorem prod_cycle_le_zero {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (h : ¬HasPositiveCircuit M) (k : ℕ) (v : Fin (k + 1) → Fin m)
    (hv : Function.Injective v) : ∏ j, M (v (j + 1)) (v j) ≤ 0 := by
  by_contra hpos
  push Not at hpos
  exact h ⟨k, v, hv, hpos⟩

/-- Without a positive circuit, the product of `M` along any cycle of a permutation is
nonpositive. -/
private theorem prod_support_cycle_le_zero {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (h : ¬HasPositiveCircuit M) {S : Finset (Fin m)} (c : Equiv.Perm S) (hc : c.IsCycle) :
    ∏ i ∈ c.supportFinset, M ((c i : S) : Fin m) ((i : S) : Fin m) ≤ 0 := by
  have hcc := hc
  obtain ⟨x₀, hx₀, -⟩ := hcc
  have h2 : 2 ≤ c.supportFinset.card := hc.two_le_card_supportFinset
  have hne : c.supportFinset.card ≠ 0 := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
  rw [Nat.succ_eq_add_one] at hk
  have hx₀mem : x₀ ∈ c.supportFinset := Equiv.Perm.mem_supportFinset_iff.mpr hx₀
  have hpow_mem : ∀ t : ℕ, (c ^ t) x₀ ∈ c.supportFinset := by
    intro t
    induction t with
    | zero => simpa using hx₀mem
    | succ t ih =>
      have h1 : (c ^ (t + 1)) x₀ = c ((c ^ t) x₀) := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      rw [h1]
      rw [Equiv.Perm.mem_supportFinset_iff] at ih ⊢
      exact fun hcon => ih (c.injective hcon)
  have hinj : Function.Injective (fun j : Fin (k + 1) => (c ^ j.val) x₀) := by
    intro a b hab
    have hab' : (c ^ a.val) x₀ = (c ^ b.val) x₀ := hab
    have hpow : c ^ a.val = c ^ b.val := hc.pow_eq_pow_iff.mpr ⟨x₀, hx₀, hab'⟩
    have hmod : a.val ≡ b.val [MOD orderOf c] := pow_eq_pow_iff_modEq.mp hpow
    rw [hc.orderOf, hk] at hmod
    have ha : a.val % (k + 1) = b.val % (k + 1) := hmod
    rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at ha
    exact Fin.ext ha
  have hord : orderOf c = k + 1 := by rw [hc.orderOf, hk]
  have hcyc : ∀ j : Fin (k + 1), c ((c ^ j.val) x₀) = (c ^ (j + 1).val) x₀ := by
    intro j
    have h1 : c ((c ^ j.val) x₀) = (c ^ (j.val + 1)) x₀ := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    have h2v : (j + 1).val = (j.val + 1) % (k + 1) := by simp [Fin.val_add]
    have hmod : (j.val + 1) % (k + 1) = (j.val + 1) % orderOf c := by rw [hord]
    rw [h1, h2v, hmod, pow_mod_orderOf]
  have himg : c.supportFinset = Finset.univ.image (fun j : Fin (k + 1) => (c ^ j.val) x₀) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hy
      rw [Equiv.Perm.mem_supportFinset_iff] at hy
      obtain ⟨t, ht⟩ := hc.exists_pow_eq hx₀ hy
      have hlt : t % (k + 1) < k + 1 := Nat.mod_lt _ (Nat.succ_pos _)
      refine ⟨⟨t % (k + 1), hlt⟩, ?_⟩
      change (c ^ (t % (k + 1))) x₀ = y
      rw [← hord, pow_mod_orderOf]
      exact ht
    · rintro ⟨j, rfl⟩
      exact hpow_mem j.val
  have hinjV : Function.Injective
      (fun j : Fin (k + 1) => (((c ^ j.val) x₀ : S) : Fin m)) :=
    Subtype.coe_injective.comp hinj
  have hle : (∏ j : Fin (k + 1),
      M ((((c ^ (j + 1).val) x₀ : S)) : Fin m) ((((c ^ j.val) x₀ : S)) : Fin m)) ≤ 0 :=
    prod_cycle_le_zero h k _ hinjV
  have heq : (∏ i ∈ c.supportFinset, M ((c i : S) : Fin m) ((i : S) : Fin m))
      = ∏ j : Fin (k + 1),
        M ((((c ^ (j + 1).val) x₀ : S)) : Fin m) ((((c ^ j.val) x₀ : S)) : Fin m) := by
    rw [himg, Finset.prod_image hinj.injOn]
    apply Finset.prod_congr rfl
    intro j _
    have hccy := hcyc j
    simp only [hccy]
  rw [heq]
  exact hle

/-- Without a positive circuit, every diagonal entry of `M` is nonpositive (self-loops). -/
private theorem diag_le_zero {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (h : ¬HasPositiveCircuit M) (i : Fin m) : M i i ≤ 0 := by
  by_contra hpos
  push Not at hpos
  apply h
  refine ⟨0, fun _ => i, ?_, ?_⟩
  · change Function.Injective (fun _ : Fin 1 => i)
    intro a b _
    have ha : a = 0 := Fin.eq_zero a
    have hb : b = 0 := Fin.eq_zero b
    rw [ha, hb]
  · change (0 : ℝ) < ∏ _ : Fin 1, M i i
    rw [Fin.prod_univ_one]
    exact hpos

/-- Without a positive circuit, every principal minor of `-M` is nonnegative: each term of the
determinant expansion is a product over the permutation's cycles of negated circuit products. -/
private theorem principalMinor_nonneg {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (h : ¬HasPositiveCircuit M) (S : Finset (Fin m)) :
    0 ≤ ((-M).submatrix (fun i : S => (i : Fin m))
      (fun i : S => (i : Fin m))).det := by
  set A := (-M).submatrix (fun i : S => (i : Fin m))
    (fun i : S => (i : Fin m)) with hAdef
  rw [Matrix.det_apply']
  refine Finset.sum_nonneg (fun σ _ => ?_)
  have hA : ∀ p q : ↥S, A p q = -M (p : Fin m) (q : Fin m) := fun p q => rfl
  have hCyc : ∀ c ∈ σ.cycleFactorsFinset, c.IsCycle :=
    fun c hc => (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  have hEval : ∀ c ∈ σ.cycleFactorsFinset, ∀ a ∈ c.supportFinset, c a = σ a :=
    fun c hc => (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2
  have hDisj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ
  have hDisjS : (↑σ.cycleFactorsFinset : Set (Equiv.Perm ↥S)).PairwiseDisjoint
      (fun c => c.supportFinset) := by
    intro c hc d hd hcd
    exact Equiv.Perm.Disjoint.disjoint_supportFinset (hDisj hc hd hcd)
  have hSup : σ.supportFinset = σ.cycleFactorsFinset.biUnion (fun c => c.supportFinset) := by
    ext x
    rw [Finset.mem_biUnion]
    exact Equiv.Perm.mem_supportFinset_iff_mem_supportFinset_of_mem_cycleFactorsFinset
  have hSign : σ.sign = ∏ c ∈ σ.cycleFactorsFinset, c.sign := by
    have hprod := Equiv.Perm.cycleFactorsFinset_noncommProd σ
    have hmap := Finset.map_noncommProd σ.cycleFactorsFinset id
      (Equiv.Perm.cycleFactorsFinset_mem_commute σ) Equiv.Perm.sign
    rw [hprod] at hmap
    rw [Finset.noncommProd_eq_prod] at hmap
    exact hmap
  have hSignR : ((σ.sign : ℤˣ) : ℝ)
      = ∏ c ∈ σ.cycleFactorsFinset, ((c.sign : ℤˣ) : ℝ) := by
    rw [hSign, Units.coe_prod, Int.cast_prod]
  have hbi : (∏ x ∈ σ.supportFinset, A (σ x) x)
      = ∏ c ∈ σ.cycleFactorsFinset, ∏ i ∈ c.supportFinset, A (σ i) i := by
    rw [hSup, Finset.prod_biUnion hDisjS]
  have hfix : ∏ i ∈ Finset.univ \ σ.supportFinset, A (σ i) i
      = ∏ i ∈ Finset.univ \ σ.supportFinset, -M (i : Fin m) (i : Fin m) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hii : σ i = i :=
      Equiv.Perm.notMem_supportFinset_iff.mp (Finset.mem_sdiff.mp hi).2
    rw [hii, hA]
  have hcycEq : ∀ c ∈ σ.cycleFactorsFinset, ∏ i ∈ c.supportFinset, A (σ i) i
      = ∏ i ∈ c.supportFinset, -M ((c i : ↥S) : Fin m) ((i : ↥S) : Fin m) := by
    intro c hc
    apply Finset.prod_congr rfl
    intro i hi
    rw [← hEval c hc i hi, hA]
  have hmaster : ((σ.sign : ℤˣ) : ℝ) * ∏ i, A (σ i) i
      = (∏ i ∈ Finset.univ \ σ.supportFinset, -M (i : Fin m) (i : Fin m))
        * ∏ c ∈ σ.cycleFactorsFinset,
          (((c.sign : ℤˣ) : ℝ) * ∏ i ∈ c.supportFinset, -M (c i) i) := by
    have h1 : (∏ i, A (σ i) i)
        = (∏ x ∈ Finset.univ \ σ.supportFinset, A (σ x) x) * ∏ x ∈ σ.supportFinset, A (σ x) x :=
      (Finset.prod_sdiff (Finset.subset_univ _)).symm
    have h2 : (∏ c ∈ σ.cycleFactorsFinset, ∏ i ∈ c.supportFinset, A (σ i) i)
        = ∏ c ∈ σ.cycleFactorsFinset, ∏ i ∈ c.supportFinset, -M (c i) i :=
      Finset.prod_congr rfl (fun c hc => hcycEq c hc)
    rw [h1, hfix, hbi, h2, hSignR, Finset.prod_mul_distrib]
    ring
  have hfixNonneg : 0 ≤ ∏ i ∈ Finset.univ \ σ.supportFinset, -M (i : Fin m) (i : Fin m) := by
    refine Finset.prod_nonneg (fun i _ => ?_)
    exact neg_nonneg.mpr (diag_le_zero h (i : Fin m))
  have hcycNonneg : ∀ c ∈ σ.cycleFactorsFinset,
      0 ≤ ((c.sign : ℤˣ) : ℝ) * ∏ i ∈ c.supportFinset, -M (c i) i := by
    intro c hc
    have hP := prod_support_cycle_le_zero h c (hCyc c hc)
    have hprod : (∏ i ∈ c.supportFinset, -M (c i) i)
        = (-1 : ℝ) ^ c.supportFinset.card * ∏ i ∈ c.supportFinset, M (c i) i :=
      Finset.prod_neg _
    have hsign : ((c.sign : ℤˣ) : ℝ) = -(-1 : ℝ) ^ c.supportFinset.card := by
      have hs := (hCyc c hc).sign
      rw [hs]
      simp [Units.val_neg, Units.val_pow_eq_pow_val]
    have hk : ((-1 : ℝ) ^ c.supportFinset.card) * ((-1 : ℝ) ^ c.supportFinset.card) = 1 := by
      rw [← pow_add]
      exact Even.neg_one_pow ⟨_, rfl⟩
    rw [hprod, hsign]
    calc (0 : ℝ) ≤ -(∏ i ∈ c.supportFinset, M (c i) i) := neg_nonneg.mpr hP
      _ = -(-1) ^ c.supportFinset.card * ((-1) ^ c.supportFinset.card * ∏ i ∈ c.supportFinset, M (c i) i) := by
          rw [neg_mul, ← mul_assoc, hk, one_mul]
  rw [hmaster]
  exact mul_nonneg hfixNonneg (Finset.prod_nonneg hcycNonneg)

/-- The linear sign-change and row-permutation map `y ↦ σ τ_I y`. -/
private def conjLin {n : ℕ} (I : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi (fun i =>
    (if σ.symm i ∈ I then (-1 : ℝ) else 1) • ContinuousLinearMap.proj (σ.symm i))

/-- The conjugated map `x ↦ σ τ_I F(x)`, whose Jacobian is `σ τ_I J(x)`. -/
private def conjMap {n : ℕ} (F : (Fin n → ℝ) → Fin n → ℝ) (I : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) : (Fin n → ℝ) → Fin n → ℝ :=
  fun x => conjLin I σ (F x)

/-- The entries of the conjugated map. -/
private theorem conjMap_apply {n : ℕ} (F : (Fin n → ℝ) → Fin n → ℝ) (I : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    conjMap F I σ x i = (if σ.symm i ∈ I then (-1 : ℝ) else 1) * F x (σ.symm i) := by
  by_cases hi : σ.symm i ∈ I <;>
    simp [hi, conjMap, conjLin, ContinuousLinearMap.pi_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- The derivative of the conjugated map is the conjugated derivative. -/
private theorem hasFDerivAt_conjMap {n : ℕ} (F : (Fin n → ℝ) → Fin n → ℝ)
    (I : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) {x : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F x) :
    HasFDerivAt (conjMap F I σ) ((conjLin I σ).comp (fderiv ℝ F x)) x := by
  have h1 : HasFDerivAt F (fderiv ℝ F x) x := hF.hasFDerivAt
  have h2 := HasFDerivAt.comp x (ContinuousLinearMap.hasFDerivAt (conjLin I σ)) h1
  exact h2

/-- The conjugated map is differentiable wherever `F` is. -/
private theorem differentiableAt_conjMap {n : ℕ} (F : (Fin n → ℝ) → Fin n → ℝ)
    (I : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) {x : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F x) : DifferentiableAt ℝ (conjMap F I σ) x :=
  (hasFDerivAt_conjMap F I σ hF).differentiableAt

/-- The Jacobian of the conjugated map is the conjugated Jacobian. -/
private theorem jacobian_conjMap {n : ℕ} (F : (Fin n → ℝ) → Fin n → ℝ)
    (I : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) {x : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F x) :
    jacobian (conjMap F I σ) x = permRows σ (tauSign I (jacobian F x)) := by
  funext i j
  have hfd : fderiv ℝ (conjMap F I σ) x = (conjLin I σ).comp (fderiv ℝ F x) :=
    (hasFDerivAt_conjMap F I σ hF).fderiv
  simp only [jacobian, permRows, tauSign, hfd, ContinuousLinearMap.coe_comp,
    Function.comp_apply, conjLin, ContinuousLinearMap.pi_apply]
  by_cases hi : σ.symm i ∈ I <;>
    simp [hi, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, one_mul]

/-- Zeros of `F` are zeros of the conjugated map. -/
private theorem conjMap_zero {n : ℕ} (F : (Fin n → ℝ) → Fin n → ℝ) (I : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) {a : Fin n → ℝ} (ha0 : F a = 0) : conjMap F I σ a = 0 := by
  funext i
  simp [conjMap_apply, ha0]

/-- Row permutation is left multiplication by the inverse permutation matrix. -/
private theorem permRows_eq_mul_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ) :
    permRows σ M = Equiv.Perm.permMatrix ℝ σ.symm * M := by
  funext i j
  simp only [permRows]
  rw [PEquiv.toMatrix_toPEquiv_mul]
  rfl

/-- The sign change is left multiplication by a diagonal sign matrix. -/
private theorem tauSign_eq_diagonal_mul {n : ℕ} (I : Finset (Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ) :
    tauSign I M = Matrix.diagonal (fun i => if i ∈ I then (-1 : ℝ) else 1) * M := by
  funext i j
  simp only [tauSign, Matrix.diagonal_mul]
  by_cases hi : i ∈ I <;> simp [hi, one_mul]

/-- Nondegeneracy is preserved by conjugation: the Jacobian determinant changes by `±1`. -/
private theorem det_jacobian_conjMap_ne_zero {n : ℕ} (F : (Fin n → ℝ) → Fin n → ℝ)
    (I : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) {a : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F a) (hdet : (jacobian F a).det ≠ 0) :
    (jacobian (conjMap F I σ) a).det ≠ 0 := by
  rw [jacobian_conjMap F I σ hF, permRows_eq_mul_permMatrix, tauSign_eq_diagonal_mul,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_permutation, Matrix.det_diagonal]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ hdet)
  · have h1 : ((Equiv.Perm.sign σ.symm : ℤˣ) : ℤ) ≠ 0 := Units.ne_zero _
    exact Int.cast_ne_zero.mpr h1
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    by_cases hi : i ∈ I <;> simp [hi]

/-- **Thomas' rule** (Soulé 2003, Theorem 1). Let `Ω = ∏_i Ω_i ⊆ ℝ^n` where each `Ω_i` is an
open interval of `ℝ` (open and order-connected, possibly unbounded), and let `F : ℝ^n → ℝ^n` be
differentiable at every point of `Ω`. If `F` has two distinct nondegenerate zeros `a ≠ b` in `Ω`
(`F a = F b = 0`, `det J(a) ≠ 0`, `det J(b) ≠ 0`), then for every `I ⊆ {1, …, n}` and every
permutation `σ` there is `x ∈ Ω` such that the interaction graph of `σ τ_I J(x)` has a positive
circuit (with distinct vertices).

Source: C. Soulé, ComPlexUs 1 (2003) 123–133, Theorem 1. -/
public theorem exists_hasPositiveCircuit {n : ℕ} (Ωi : Fin n → Set ℝ) (hopen : ∀ i, IsOpen (Ωi i))
    (hconn : ∀ i, (Ωi i).OrdConnected) {F : (Fin n → ℝ) → Fin n → ℝ}
    (hF : ∀ x ∈ Set.univ.pi Ωi, DifferentiableAt ℝ F x) {a b : Fin n → ℝ}
    (ha : a ∈ Set.univ.pi Ωi) (hb : b ∈ Set.univ.pi Ωi) (hab : a ≠ b)
    (ha0 : IsNondegenerateZero F a) (hb0 : IsNondegenerateZero F b)
    (I : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    ∃ x ∈ Set.univ.pi Ωi, HasPositiveCircuit (permRows σ (tauSign I (jacobian F x))) := by
  have hGdiff : ∀ x ∈ Set.univ.pi Ωi, DifferentiableAt ℝ (conjMap F I σ) x :=
    fun x hx => differentiableAt_conjMap F I σ (hF x hx)
  obtain ⟨hFa0, hFadet⟩ := ha0
  obtain ⟨hFb0, hFbdet⟩ := hb0
  have hGa0 : IsNondegenerateZero (conjMap F I σ) a :=
    ⟨conjMap_zero F I σ hFa0, det_jacobian_conjMap_ne_zero F I σ (hF a ha) hFadet⟩
  have hGb0 : IsNondegenerateZero (conjMap F I σ) b :=
    ⟨conjMap_zero F I σ hFb0, det_jacobian_conjMap_ne_zero F I σ (hF b hb) hFbdet⟩
  by_contra hcon
  push Not at hcon
  have hminor : ∀ x ∈ Set.univ.pi Ωi, ∀ S : Finset (Fin n),
      0 ≤ ((-jacobian (conjMap F I σ) x).submatrix (fun i : S => (i : Fin n))
        (fun i : S => (i : Fin n))).det := by
    intro x hx S
    have hnox : ¬HasPositiveCircuit (jacobian (conjMap F I σ) x) := by
      rw [jacobian_conjMap F I σ (hF x hx)]
      exact hcon x hx
    exact principalMinor_nonneg _ hnox S
  have heq := eq_of_principalMinors_nonneg Ωi hopen hconn hGdiff hminor ha hb hGa0 hGb0
  exact hab heq

end WantedExt.Biology.Biophysics.ThomasRuleWanted
