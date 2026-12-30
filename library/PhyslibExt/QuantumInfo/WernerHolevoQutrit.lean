/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.Channels
public import QuantumInfo.ForMathlib.HermitianMat.Schatten
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Werner–Holevo nonmultiplicativity for qutrits at exponent five

## i. Overview

A pure input attains the largest fifth moment of a single output. Sending the two halves of a
maximally entangled pair through the same channel gives more than the square of that maximum.

## ii. Key results

`CPTPMap.wernerHolevoQutrit_apply` gives the action on arbitrary complex matrices.
`CPTPMap.wernerHolevo_fifth_moment` gives the attained single-copy maximum and the exact
joint-input value. `CPTPMap.wernerHolevo_schatten_five` states the strict comparison for the
Schatten norm itself. It does not assert a two-copy maximum.

## iii. Table of contents

* A. The qutrit channel
* B. The single-copy maximum
* C. The output on a maximally entangled pair
* D. The two-copy counterexample

## iv. References

R. F. Werner and A. S. Holevo, *Counterexample to an additivity conjecture for output purity of
quantum channels*, Journal of Mathematical Physics 43 (2002), no. 9, 4353–4357,
[DOI](https://doi.org/10.1063/1.1498491), read in arXiv:quant-ph/0203003v1, §II, equations
(6)–(13), p. 2. Figure 2 on p. 3 includes exponent five. The exact fifth moments below
specialize the general formulas.
-/

@[expose] public section

noncomputable section

open Matrix Complex
open scoped Matrix ComplexOrder Kronecker

namespace CPTPMap

/-! ## A. The qutrit channel -/

private abbrev Q := Fin 3
private abbrev M := Matrix Q Q ℂ

-- The unordered basis pairs are 01, 02 and 12.
private def skewUnit (i : Q) : M :=
  let a := ![(0 : Q), 0, 1] i
  let b := ![(1 : Q), 2, 2] i
  Matrix.single a b 1 - Matrix.single b a 1

private def skewSum : MatrixMap Q Q ℂ := (1 / 2 : ℂ) • ∑ i, MatrixMap.conj (skewUnit i)

set_option maxHeartbeats 750000 in -- Expand three conjugations at each of the nine entries.
private lemma skewSum_apply (A : M) : skewSum A = (1 / 2 : ℂ) • (A.trace • 1 - Aᵀ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skewSum, skewUnit, MatrixMap.conj, Fin.sum_univ_three, Matrix.trace,
      Matrix.mul_apply, Matrix.single, Matrix.smul_apply, smul_eq_mul] <;> ring

/-- **Werner–Holevo qutrit channel.** Sum the conjugations by the three skew matrix units
$E_{ab}-E_{ba}$ for $a<b$, with coefficient $1/2$. This defines a completely positive,
trace-preserving map on all complex three-by-three matrices.

Source: R. F. Werner and A. S. Holevo, *Counterexample to an additivity conjecture for output
purity of quantum channels*, Journal of Mathematical Physics 43 (2002), no. 9, 4353–4357,
[DOI](https://doi.org/10.1063/1.1498491), read in
[arXiv:quant-ph/0203003v1, §II, (6)–(7), p. 2](https://arxiv.org/pdf/quant-ph/0203003v1#page=2).
The two orders of each distinct pair in (7) give the same conjugation. -/
def wernerHolevoQutrit : CPTPMap (Fin 3) (Fin 3) where
  toLinearMap := (1 / 2 : ℂ) • ∑ i : Fin 3,
    let a := ![(0 : Fin 3), 0, 1] i
    let b := ![(1 : Fin 3), 2, 2] i
    MatrixMap.conj (Matrix.single a b 1 - Matrix.single b a 1)
  cp := by
    change skewSum.IsCompletelyPositive
    apply MatrixMap.IsCompletelyPositive.smul _ (by norm_num [Complex.nonneg_iff] : (0 : ℂ) ≤ 1/2)
    apply MatrixMap.IsCompletelyPositive.finset_sum
    intro i
    exact MatrixMap.conj_isCompletelyPositive _
  TP := by
    intro A
    change (skewSum A).trace = A.trace
    rw [skewSum_apply, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_transpose]
    simp [smul_eq_mul]; ring

/-- **Action of the Werner–Holevo qutrit channel.** In the fixed computational basis it sends $A$ to
$(\operatorname{Tr}(A) I-A^{\mathsf T})/2$. The transpose is not the conjugate transpose.

Source: R. F. Werner and A. S. Holevo, *Counterexample to an additivity conjecture for output
purity of quantum channels*, Journal of Mathematical Physics 43 (2002), no. 9, 4353–4357,
[DOI](https://doi.org/10.1063/1.1498491), read in
[arXiv:quant-ph/0203003v1, §II, (6)–(7), p. 2](https://arxiv.org/pdf/quant-ph/0203003v1#page=2),
specialized to $d=3$. -/
lemma wernerHolevoQutrit_apply (A : Matrix (Fin 3) (Fin 3) ℂ) :
    wernerHolevoQutrit.map A = (1 / 2 : ℂ) • (A.trace • 1 - Aᵀ) := skewSum_apply A

/-! ## B. The single-copy maximum -/

local notation "Φ" => wernerHolevoQutrit

private lemma output (ρ : MState Q) : (Φ ρ).m = (1 / 2 : ℂ) • (1 - ρ.mᵀ) := by
  change skewSum ρ.m = _
  rw [skewSum_apply, ρ.tr', one_smul]

open scoped MatrixOrder in
private lemma eigenvalue_le_half (ρ : MState Q) : ∀ i, (Φ ρ).Hermitian.eigenvalues i ≤ 1/2 := by
  apply (Matrix.PosSemidef.le_smul_one_of_eigenvalues_iff (Φ ρ).Hermitian _).mpr
  rw [output, Matrix.le_iff]
  convert ρ.psd.transpose.smul (by norm_num [Complex.nonneg_iff] : (0 : ℂ) ≤ 1/2) using 1
  ext i j; simp [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]; ring

private def moment {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) := (ρ.M ^ (5 : ℕ)).trace

private lemma upper (ρ : MState Q) : moment (Φ ρ) ≤ 1/16 := by
  let R := Φ ρ
  have small (i : Q) : R.Hermitian.eigenvalues i ^ 5 ≤ R.Hermitian.eigenvalues i * (1/2 : ℝ)^4 := by
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (R.eigenvalue_nonneg i) (eigenvalue_le_half ρ i) 4) (R.eigenvalue_nonneg i)
  change (R.M ^ (5 : ℕ)).trace ≤ _
  rw [← HermitianMat.cfc_pow, HermitianMat.trace_cfc_eq]
  calc
    _ ≤ ∑ i, R.Hermitian.eigenvalues i * (1/2 : ℝ)^4 := Finset.sum_le_sum fun i _ ↦ small i
    _ = _ := by
      rw [← Finset.sum_mul]
      change (∑ i, R.M.H.eigenvalues i) * _ = _
      rw [R.M.sum_eigenvalues_eq_trace, R.tr]; norm_num

private def basisInput := MState.pure (Ket.basis (0 : Q))

private lemma attain : moment (Φ basisInput) = 1/16 := by
  have hd : (Φ basisInput).m = Matrix.diagonal ![(0 : ℂ), 1/2, 1/2] := by
    rw [output]; ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [basisInput, MState.pure_apply, Ket.basis, Ket.apply, Matrix.one_apply,
        Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  unfold moment
  rw [HermitianMat.trace_eq_re_trace, HermitianMat.mat_pow]
  change ((Φ basisInput).m ^ 5).trace.re = _
  rw [hd, Matrix.diagonal_pow]
  norm_num [Matrix.trace, Fin.sum_univ_three, Pi.pow_apply, Complex.ext_iff]

/-! ## C. The output on a maximally entangled pair -/

private abbrev U := Q × Q
private abbrev MM := Matrix U U ℂ
private abbrev E (i j : Q) := (Matrix.single i j 1 : M)
private def bell := MState.pure (Ket.MES Q)

private lemma bell_entry (a b c d : Q) : bell.m (a, b) (c, d) =
    (if a = b then 1 else 0) * (if c = d then 1 else 0) / (3 : ℂ) := by
  unfold bell; rw [MState.pure_apply]; simp [Ket.MES, Ket.apply, apply_ite]
  split_ifs <;> simp_all [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt]

private lemma expand_bell : bell.m = (1/3 : ℂ) • ∑ i, ∑ j, (E i j ⊗ₖ E i j) := by
  ext ⟨a, b⟩ ⟨c, d⟩; rw [bell_entry]
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.kronecker_apply, smul_eq_mul]
  simp [Matrix.single, mul_ite, ite_and, Finset.sum_ite_irrel]; split_ifs <;> simp_all

private lemma matrix_unit (i j : Q) :
    skewSum (E i j) = (1/2 : ℂ) • ((if i = j then (1 : M) else 0) - E j i) := by
  rw [skewSum_apply]; congr 1
  have tr : (E i j).trace = if i = j then 1 else 0 := by
    simp [Matrix.trace, Matrix.single, ite_and, eq_comm]
  rw [tr, Matrix.transpose_single]; split_ifs <;> simp

private lemma unit_tensor_expansion (i j : Q) :
    (((if i = j then 1 else 0 : M) - E j i) ⊗ₖ ((if i = j then 1 else 0 : M) - E j i)) =
    (if i = j then (1 : MM) - ((1 : M) ⊗ₖ E i i) - (E i i ⊗ₖ (1 : M)) else 0) +
      (E j i ⊗ₖ E j i) := by
  by_cases h : i = j
  · subst j; ext ⟨a, b⟩ ⟨c, d⟩
    by_cases ha : a = c <;> by_cases hb : b = d <;> simp [Prod.mk.injEq, ha, hb] <;> ring
  · ext ⟨a, b⟩ ⟨c, d⟩; simp [h]

private lemma pair_output :
    ((CPTPMap.prod Φ Φ) bell).m = (1/12 : ℂ) • (1 : MM) + (1/4 : ℂ) • bell.m := by
  change skewSum.kron skewSum bell.m = _
  calc
    _ = (1/3 : ℂ) • ∑ i, ∑ j, (skewSum (E i j) ⊗ₖ skewSum (E i j)) := by
      rw [expand_bell, map_smul]; simp only [map_sum, MatrixMap.kron_map_of_kron_state]
    _ = _ := by
      simp_rw [matrix_unit, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
      rw [expand_bell]
      simp_rw [← Finset.smul_sum, unit_tensor_expansion, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      have idsum : (∑ i : Q, E i i) = 1 := by
        rw [Matrix.sum_single_eq_diagonal, Matrix.diagonal_one]
      have hL : (∑ i : Q, (1 : M) ⊗ₖ E i i) = (1 : MM) := by
        rw [← Matrix.one_kronecker_one (m := Q) (n := Q)]; ext ⟨a, b⟩ ⟨c, d⟩
        simp only [Matrix.sum_apply, Matrix.kronecker_apply, ← Finset.mul_sum]
        rw [← Matrix.sum_apply, idsum]
      have hR : (∑ i : Q, E i i ⊗ₖ (1 : M)) = (1 : MM) := by
        rw [← Matrix.one_kronecker_one (m := Q) (n := Q)]; ext ⟨a, b⟩ ⟨c, d⟩
        simp only [Matrix.sum_apply, Matrix.kronecker_apply, ← Finset.sum_mul]
        rw [← Matrix.sum_apply, idsum]
      simp only [Finset.sum_sub_distrib, hL, hR, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      rw [Finset.sum_comm (f := fun i j : Q ↦ E j i ⊗ₖ E j i)]; module

-- Separate the range and kernel of the Bell projector without choosing an eigenbasis.
private lemma split_power (P : MM) (hP : P * P = P) (a b : ℂ) (n : ℕ) :
    (a • (1 : MM) + b • P)^n = a^n • (1 : MM) + ((a+b)^n - a^n) • P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, add_mul, mul_add, mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hP, smul_smul, pow_succ]
    module

private lemma twoMoment :
    moment ((CPTPMap.prod Φ Φ) bell) = (1/3 : ℝ)^5 + 8*(1/12 : ℝ)^5 := by
  have idem : bell.m * bell.m = bell.m := MState.pure_mul_self _
  unfold moment; rw [HermitianMat.trace_eq_re_trace, HermitianMat.mat_pow]
  change (((CPTPMap.prod Φ Φ) bell).m ^ 5).trace.re = _
  rw [pair_output, split_power bell.m idem, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    bell.tr']
  norm_num [Matrix.trace_one, smul_eq_mul, Complex.ext_iff]

/-! ## D. The two-copy counterexample -/

/-- **Single-copy maximum and two-copy witness for the fifth moment.**
For the Werner–Holevo qutrit channel $\Phi$, the maximum of the output fifth moment over all
qutrit density states is $1/16$. For two copies acting on the maximally entangled pair, the
output fifth moment is $(1/3)^5+8(1/12)^5$, strictly greater than $(1/16)^2$.

Source: R. F. Werner and A. S. Holevo, *Counterexample to an additivity conjecture for output
purity of quantum channels*, Journal of Mathematical Physics 43 (2002), no. 9, 4353–4357,
[DOI](https://doi.org/10.1063/1.1498491), read in
[arXiv:quant-ph/0203003v1, §II, (8)–(13), p. 2](https://arxiv.org/pdf/quant-ph/0203003v1#page=2).
The formulas there are for general exponent. The displayed rational values and their strict
comparison are computed here at $p=5$. -/
theorem wernerHolevo_fifth_moment :
    IsGreatest (Set.range fun ρ : MState (Fin 3) ↦ ((Φ ρ).M ^ (5 : ℕ)).trace) (1/16) ∧
    (let β := MState.pure (Ket.MES (Fin 3)); (((CPTPMap.prod Φ Φ) β).M ^ (5 : ℕ)).trace =
      (1/3 : ℝ)^5 + 8*(1/12 : ℝ)^5) ∧ (1/16 : ℝ)^2 < (1/3 : ℝ)^5 + 8*(1/12 : ℝ)^5 :=
  ⟨⟨⟨basisInput, attain⟩, fun _ ⟨ρ, h⟩ ↦ h ▸ upper ρ⟩, twoMoment, by norm_num⟩

private lemma norm_five {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) :
    schattenNorm ρ.m 5 ^ (5 : ℕ) = moment ρ := by
  have hh := trace_eq_schattenNorm_rpow ρ.M ρ.nonneg 5 (by norm_num)
  unfold moment; rw [← HermitianMat.cfc_pow]
  rw [HermitianMat.rpow_eq_cfc] at hh; norm_num [Real.rpow_natCast] at hh; exact hh.symm

private lemma maximalNorm : IsGreatest (Set.range fun ρ : MState Q ↦ schattenNorm (Φ ρ).m 5)
    ((1/16 : ℝ) ^ (1/5 : ℝ)) := by
  have root (ρ : MState Q) : schattenNorm (Φ ρ).m 5 = moment (Φ ρ) ^ (1/5 : ℝ) := by
    rw [← norm_five, ← Real.rpow_natCast, ← Real.rpow_mul (schattenNorm_nonneg _ _)]
    norm_num
  refine ⟨⟨basisInput, by change schattenNorm (Φ basisInput).m 5 = _; rw [root, attain]⟩, ?_⟩
  rintro _ ⟨ρ, rfl⟩
  change schattenNorm (Φ ρ).m 5 ≤ _
  rw [root]; apply Real.rpow_le_rpow _ (upper ρ) (by norm_num)
  rw [← norm_five]; exact pow_nonneg (schattenNorm_nonneg _ _) 5

/-- **Failure of multiplicativity for the maximum output Schatten five-norm.**
For the Werner–Holevo qutrit channel $\Phi$, the attained single-copy maximum is $(1/16)^{1/5}$.
The norm for the explicit maximally entangled input to two copies is strictly larger than the
square of this maximum. No optimization over two-copy inputs or threshold in the exponent is
asserted.

Source: R. F. Werner and A. S. Holevo, *Counterexample to an additivity conjecture for output
purity of quantum channels*, Journal of Mathematical Physics 43 (2002), no. 9, 4353–4357,
[DOI](https://doi.org/10.1063/1.1498491), read in
[arXiv:quant-ph/0203003v1, (9), (11)–(13), p. 2](https://arxiv.org/pdf/quant-ph/0203003v1#page=2).
The authors give the maximal single-copy norm and evaluate the product channel on this input
for general $p$. This is the exact $p=5$ specialization. -/
theorem wernerHolevo_schatten_five :
    IsGreatest (Set.range fun ρ : MState (Fin 3) ↦ schattenNorm (Φ ρ).m 5)
      ((1/16 : ℝ) ^ (1/5 : ℝ)) ∧
    ((1/16 : ℝ) ^ (1/5 : ℝ)) ^ 2 <
      schattenNorm (((CPTPMap.prod Φ Φ) (MState.pure (Ket.MES (Fin 3)))).m) 5 := by
  refine ⟨maximalNorm, lt_of_not_ge fun h ↦ ?_⟩
  have hp := pow_le_pow_left₀ (schattenNorm_nonneg _ _) h 5
  rw [norm_five] at hp
  change moment ((CPTPMap.prod Φ Φ) bell) ≤ _ at hp
  rw [twoMoment] at hp
  have he : (((1/16 : ℝ) ^ (1/5 : ℝ)) ^ 2) ^ 5 = (1/16 : ℝ)^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]; congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1/16)]; norm_num
  rw [he] at hp; norm_num at hp

end CPTPMap
