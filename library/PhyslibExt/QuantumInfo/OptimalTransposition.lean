/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.Channels
public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/-!
# Optimal approximation of transposition

## i. Overview

Transpose is not completely positive in dimension at least two. How well can a channel
approximate it on every pure input? The optimal guaranteed overlap with the conjugated ket is
$2/(d+1)$ in dimension $d$. A finite weighted family of tests already certifies the upper bound.

## ii. Key results

* `OptimalTransposition.channel_apply` computes the optimal channel on all input matrices.
* `OptimalTransposition.finite_second_moment` computes the exact tensor second moment of the
  basis and flat four-phase kets. `OptimalTransposition.finite_test_bound` bounds the weighted
  mean fidelity for every completely positive trace-preserving competitor.
* `OptimalTransposition.optimal_transposition` gives the maximum worst-case guarantee and its
  pointwise attainment on every pure state.

## iii. Table of contents

* A. The symmetric Choi matrix and its channel
* B. Conjugation and pointwise fidelity
* C. A weighted finite ensemble in every dimension
* D. Choi contraction and the sharp upper bound

## iv. References

F. Buscemi, G. M. D'Ariano, P. Perinotti and M. F. Sacchi, *Optimal realization of the
transposition maps*, Physics Letters A 314 (2003), nos. 5–6, 374–379,
[DOI](https://doi.org/10.1016/S0375-9601(03)00954-X), read in arXiv:quant-ph/0304175v1,
(1)–(2), p. 2, (5)–(11), p. 3, and (12)–(18), p. 4. The paper imposes unitary covariance
in (8). The finite tests and their upper bound without a covariance assumption are proved here.
-/

@[expose] public section

noncomputable section
open Matrix HermitianMat Complex Real

open scoped Matrix ComplexOrder Kronecker

namespace OptimalTransposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## A. The symmetric Choi matrix and its channel -/

private abbrev M (a : Type*) := Matrix a a ℂ

private abbrev D (ι : Type*) [Fintype ι] : ℝ := Fintype.card ι

private abbrev N (ι : Type*) [Fintype ι] : ℂ := Fintype.card ι

private def S (ι : Type*) [DecidableEq ι] : M (ι × ι) :=
  Equiv.Perm.permMatrix ℂ (Equiv.prodComm ι ι)

omit [Fintype ι] in
private lemma Se (a b c e : ι) : S ι (a, b) (c, e) = if a = e ∧ b = c then 1 else 0 := by
  simp [S, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, and_comm]

omit [Fintype ι] in
private lemma Sh : (S ι)ᴴ = S ι := by simp [S, Matrix.conjTranspose_permMatrix]; rfl

private lemma SS : S ι*S ι = 1 := by
  change Equiv.Perm.permMatrix ℂ (Equiv.prodComm ι ι) *
    Equiv.Perm.permMatrix ℂ (Equiv.prodComm ι ι) = _
  rw [← Matrix.permMatrix_mul]; change Equiv.Perm.permMatrix ℂ (1 : Equiv.Perm (ι × ι)) = 1; simp

omit [Fintype ι] in
private lemma plus_ps [Finite ι] : ((1 : M (ι × ι))+S ι).PosSemidef := by
  let := Fintype.ofFinite ι
  have h :=
    (Matrix.posSemidef_conjTranspose_mul_self ((1 : M (ι × ι))+S ι)).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
  convert h using 1
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Sh, add_mul, mul_add, one_mul,
    mul_one, SS]
  module

omit [Fintype ι] in
private lemma minus_ps [Finite ι] : ((1 : M (ι × ι))-S ι).PosSemidef := by
  let := Fintype.ofFinite ι
  have h :=
    (Matrix.posSemidef_conjTranspose_mul_self ((1 : M (ι × ι))-S ι)).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
  convert h using 1
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Sh, sub_mul, mul_sub, one_mul,
    mul_one, SS]
  module

private def R (ι : Type*) [DecidableEq ι] [Fintype ι] := (1/(D ι + 1)) • ((1 : M (ι × ι))+S ι)

private lemma r_left : (R ι).traceLeft = 1 := by
  ext i j; change ∑ k, R ι (k, i) (k, j) = _
  simp only [R, Matrix.smul_apply, Complex.real_smul, Matrix.add_apply, Matrix.one_apply,
    Prod.mk.injEq, Se, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_add,
    Complex.ofReal_natCast, ← Finset.mul_sum, Finset.sum_add_distrib]
  by_cases h : i = j
  · subst j
    simp [show ∀ k : ι, (k = i ∧ i = k) ↔ k = i from fun k ↦ ⟨And.left, fun h ↦ ⟨h, h.symm⟩⟩]
    field_simp
  · simp [h, ite_and]

/-- **Optimal approximate transposition channel.** Its unnormalized Choi matrix is
$(I+\mathrm{SWAP})/(d+1)$ on the two copies of the finite system. This is a physical channel.
For $d≥2$ it differs from transposition; for $d=1$ it equals transposition.

Source: F. Buscemi et al., *Optimal realization of the transposition maps*, Physics Letters A
314 (2003), nos. 5–6, 374–379, [DOI](https://doi.org/10.1016/S0375-9601(03)00954-X), read in
[arXiv:quant-ph/0304175v1, (11)–(16), pp. 3–4](https://arxiv.org/pdf/quant-ph/0304175v1#page=4). -/
def channel : CPTPMap ι ι := CPTPMap.CPTP_of_choi_PSD_Tr
  (M := (1 / ((Fintype.card ι : ℝ) + 1)) •
    ((1 : Matrix (ι × ι) (ι × ι) ℂ) + Equiv.Perm.permMatrix ℂ (Equiv.prodComm ι ι)))
  (by exact plus_ps.smul (by positivity : 0 ≤ 1 / (D ι + 1))) (by exact r_left)

/-- **Action of the approximate transpose.** In dimension $d$, the output on a complex matrix
$A$ is $(\operatorname{Tr}(A)I+A^{\mathsf T})/(d+1)$. In particular, on a density matrix the
identity term has coefficient $1/(d+1)$. The transpose uses the computational basis.

Source: F. Buscemi et al., *Optimal realization of the transposition maps*, Physics Letters A
314 (2003), nos. 5–6, 374–379, [DOI](https://doi.org/10.1016/S0375-9601(03)00954-X), read in
[arXiv:quant-ph/0304175v1, (15), (17)–(18), p. 4](https://arxiv.org/pdf/quant-ph/0304175v1#page=4).
Equation (15) states the action on states; the linear action on all matrices is proved here. -/
theorem channel_apply (A : Matrix ι ι ℂ) : channel.map A =
    (1 / ((Fintype.card ι : ℂ) + 1)) • (A.trace • (1 : Matrix ι ι ℂ) + Aᵀ) := by
  ext i j; change ∑ k, ∑ l, A k l * R ι (i, k) (j, l) = _
  simp only [R, Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Matrix.add_apply,
    Matrix.one_apply, Prod.mk.injEq, Se, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_add, Complex.ofReal_natCast, Matrix.transpose_apply]
  simp_rw [← mul_assoc, mul_comm (A _ _) (1/(_+1) : ℂ), mul_assoc]
  simp_rw [← Finset.mul_sum]
  congr 1
  simp [mul_add, mul_ite, ite_and, Finset.sum_ite_irrel, Finset.sum_add_distrib, Matrix.trace,
    eq_comm]

/-! ## B. Conjugation and pointwise fidelity -/

/-- **Conjugated pure target ket.** Conjugate each amplitude in the computational basis. Its
rank-one projector is the transpose of the input projector.

Source: F. Buscemi et al., *Optimal realization of the transposition maps*, Physics Letters A
314 (2003), nos. 5–6, 374–379, [DOI](https://doi.org/10.1016/S0375-9601(03)00954-X), read in
[arXiv:quant-ph/0304175v1, (1)–(2), p. 2](https://arxiv.org/pdf/quant-ph/0304175v1#page=2). -/
def conjugateKet (ψ : Ket ι) : Ket ι :=
  ⟨fun i ↦ star (ψ i), by simpa [Complex.normSq_eq_norm_sq] using ψ.normalized⟩

private def P (ψ : Ket ι) := (MState.pure ψ).m

private lemma Pe (ψ : Ket ι) (i j : ι) : P ψ i j = ψ i * star (ψ j) := rfl

private lemma Pc (ψ : Ket ι) : P (conjugateKet ψ) = (P ψ)ᵀ := by
  ext i j; change star (ψ i)*star (star (ψ j)) = ψ j * star (ψ i); simp [mul_comm]

/-- **Fidelity with the transposed input.** For one pure input, this is the probability that
the channel output passes the projector test for its complex conjugate. There is no square root
in this overlap, and the channel need not be covariant.

Source: F. Buscemi et al., *Optimal realization of the transposition maps*, Physics Letters A
314 (2003), nos. 5–6, 374–379, [DOI](https://doi.org/10.1016/S0375-9601(03)00954-X), read in
[arXiv:quant-ph/0304175v1, (2), p. 2; (6),
p. 3](https://arxiv.org/pdf/quant-ph/0304175v1#page=2). -/
def fidelity (Φ : CPTPMap ι ι) (ψ : Ket ι) :=
  (Φ (MState.pure ψ)).exp_val (MState.pure (conjugateKet ψ)).M

private lemma fscore (Φ : CPTPMap ι ι) (ψ : Ket ι) :
    fidelity Φ ψ = ((Φ.map (P ψ) * (P ψ)ᵀ).trace).re := by
  unfold fidelity
  rw [MState.exp_val, HermitianMat.inner_eq_re_trace]
  change ((Φ.map (P ψ)*P (conjugateKet ψ)).trace).re = _
  rw [Pc]

private lemma witness (ψ : Ket ι) : fidelity channel ψ = 2/(D ι + 1) := by
  rw [fscore, channel_apply]; have ht : (P ψ).trace = 1 := (MState.pure ψ).tr'
  have hh : P ψ * P ψ = P ψ := MState.pure_mul_self ψ
  rw [ht, one_smul, Matrix.smul_mul, add_mul, one_mul, ← Matrix.transpose_mul, hh,
    Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose, ht]
  change ((1 / (N ι + 1)) * (1+1)).re = _
  rw [show N ι = ((D ι : ℝ) : ℂ) by simp [N, D], ← Complex.ofReal_one, ← Complex.ofReal_add,
    ← Complex.ofReal_div, ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-! ## C. A weighted finite ensemble in every dimension -/

private def root (k : Fin 4) : ℂ := ![1, I, -1, -I] k

private lemma root_norm (k : Fin 4) : Complex.normSq (root k) = 1 := by
  fin_cases k <;> norm_num [root]

private lemma root_pair (k : Fin 4) : root k * star (root k) = 1 := by
  rw [RCLike.star_def, Complex.mul_conj, root_norm, Complex.ofReal_one]

private def bump (t : ι) : Equiv.Perm (ι → Fin 4) := Equiv.addRight (Pi.single t 1)

private def phase (t i : ι) : ℂ := if t = i then I else 1

omit [Fintype ι] in
private lemma rotate (t i : ι) (k : ι → Fin 4) : root (bump t k i) = phase t i * root (k i) := by
  change root (k i + (Pi.single t 1 : ι → Fin 4) i) = _
  by_cases h : t = i
  · subst i
    simp only [Pi.single_eq_same, phase, ite_true]
    generalize k t = j
    fin_cases j <;> norm_num [root]
  · simp [phase, h]

private def mon (k : ι → Fin 4) (a b c e : ι) :=
  root (k a)*root (k b)*star (root (k c))*star (root (k e))

private def moment (a b c e : ι) := ∑ k : ι → Fin 4, mon k a b c e

private lemma mom_rot (a b c e t : ι) :
    moment a b c e = (phase t a*phase t b*star (phase t c)*star (phase t e))*moment a b c e := by
  unfold moment; rw [Finset.mul_sum]; calc
    _ = ∑ k, mon (bump t k) a b c e := (Equiv.sum_comp (bump t) (fun k ↦ mon k a b c e)).symm
    _ = _ := by apply Finset.sum_congr rfl; intro k _; simp only [mon, rotate, star_mul]; ring

-- Rotating one coordinate isolates any mismatch of the two index multisets.
private lemma off (a b c e : ι) (hn : ¬ ((a = c ∧ b = e) ∨ (a = e ∧ b = c))) :
    moment a b c e = 0 := by
  have force (t : ι) (h : phase t a * phase t b * star (phase t c) * star (phase t e) ≠ 1) :
      moment a b c e = 0 := by
    have hh := mom_rot a b c e t
    by_contra hz; apply h; exact mul_right_cancel₀ hz (by simpa using hh.symm)
  by_cases h1 : a = c
  · subst c; have hj : b ≠ e := by aesop
    apply force b; by_cases he : b = a
    · subst a; norm_num [phase, hj, Complex.ext_iff]
    · norm_num [phase, he, hj, Complex.ext_iff]
  · by_cases h2 : a = e
    · subst e; have hj : b ≠ c := by aesop
      apply force b; by_cases he : b = a
      · subst a; norm_num [phase, hj, Complex.ext_iff]
      · norm_num [phase, he, hj, Complex.ext_iff]
    · apply force a; by_cases he : a = b
      · subst b; norm_num [phase, h1, h2, Complex.ext_iff]
      · norm_num [phase, he, h1, h2, Complex.ext_iff]

private lemma on_mom (a b c e : ι) (h : (a = c ∧ b = e) ∨ (a = e ∧ b = c)) :
    moment a b c e = (4 : ℂ)^(Fintype.card ι) := by
  have ht (k : ι → Fin 4) : mon k a b c e = 1 := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold mon <;> calc
      _ = (root (k a)*star (root (k a)))*(root (k b)*star (root (k b))) := by ring
      _ = 1 := by simp only [root_pair, mul_one]
  simp [moment, ht]

variable [Nonempty ι]

/-- **Flat four-phase test ket.** In dimension $d$, choose one of $1,i,-1,-i$ independently
at each of the $d$ coordinates and divide every amplitude by $\sqrt d$. Different phase strings
are retained as separate labels even if they differ only by a global phase.

Source: F. Buscemi et al., *Optimal realization of the transposition maps*, Physics Letters A
314 (2003), nos. 5–6, 374–379, [DOI](https://doi.org/10.1016/S0375-9601(03)00954-X), read in
[arXiv:quant-ph/0304175v1, (6)–(11), p. 3](https://arxiv.org/pdf/quant-ph/0304175v1#page=3)
for the Choi form of the transposition problem. This finite test family is defined here. -/
def phaseKet (k : ι → Fin 4) : Ket ι :=
  ⟨fun i ↦ (![1, I, -1, -I] (k i) : ℂ) / (Real.sqrt (Fintype.card ι : ℝ) : ℝ), by
    change (∑ i, ‖root (k i) / ((Real.sqrt (D ι) : ℝ) : ℂ)‖ ^ 2) = 1
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_div, root_norm, Complex.normSq_ofReal,
      ← sq, Real.sq_sqrt (Nat.cast_nonneg _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp⟩

private lemma flat_e (k : ι → Fin 4) (a b : ι) :
    P (phaseKet k) a b = (root (k a)*star (root (k b)))/(N ι) := by
  change root _ / ((Real.sqrt (D ι) : ℝ) : ℂ) *
    star (root _ / ((Real.sqrt (D ι) : ℝ) : ℂ)) = _
  have hs : ((Real.sqrt (D ι) : ℝ) : ℂ)*((Real.sqrt (D ι) : ℝ) : ℂ) = N ι := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; rfl
  rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, hs]

omit [Nonempty ι] in
private lemma basis_sum (a b c e : ι) :
    (∑ i : ι, (P (Ket.basis i) ⊗ₖ P (Ket.basis i)) (a, b) (c, e)) =
      if a = c ∧ b = e ∧ a = b then 1 else 0 := by
  classical
  calc
    _ = ∑ x : ι, (if x = a then (if a = c ∧ b = e ∧ a = b then (1 : ℂ) else 0) else 0) := by
      apply Finset.sum_congr rfl; intro x _
      by_cases hx : x = a
      · subst x; by_cases h1 : a = c
        · subst c; by_cases h2 : a = b
          · subst b; by_cases h3 : a = e <;> simp [Pe, Ket.basis, Ket.apply, h3]
          · simp [Pe, Ket.basis, Ket.apply, h2]
        · simp [Pe, Ket.basis, Ket.apply, h1]
      · simp [Pe, Ket.basis, Ket.apply, hx]
    _ = _ := by simp

private lemma flat_sum (a b c e : ι) :
    (∑ k : ι → Fin 4, (P (phaseKet k) ⊗ₖ P (phaseKet k)) (a, b) (c, e)) =
      moment a b c e / (N ι)^2 := by
  unfold moment; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro k _
  simp only [Matrix.kroneckerMap_apply, flat_e, mon]; ring

private lemma design :
  (1/(N ι*(N ι + 1))) • (∑ i : ι, P (Ket.basis i) ⊗ₖ P (Ket.basis i)) +
  (N ι/((4 : ℂ)^(Fintype.card ι)*(N ι + 1))) • (∑ k : ι → Fin 4, P (phaseKet k) ⊗ₖ P (phaseKet k)) =
  (1/(N ι*(N ι + 1))) • ((1 : M (ι × ι))+S ι) := by
  have hN : N ι ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hD : N ι + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (Fintype.card ι)
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Se,
    Matrix.one_apply, Prod.mk.injEq, basis_sum, flat_sum]
  by_cases h : (a = c ∧ b = e) ∨ (a = e ∧ b = c)
  · rw [on_mom _ _ _ _ h]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> by_cases he : a = b <;> simp_all <;> field_simp
  · rw [off _ _ _ _ h]; push Not at h; split_ifs <;> simp_all

/-- **Second moment of the finite transposition tests.** Give each of the $d$ basis kets weight
$1/[d(d+1)]$ and each of the $4^d$ flat four-phase kets weight $d/[4^d(d+1)]$. The weights
sum to one. For their pure projectors $P$, the weighted mean of $P\otimes P$ is
$(I+\mathrm{SWAP})/[d(d+1)]$. This holds for every positive dimension.

Source: F. Buscemi et al., *Optimal realization of the transposition maps*, Physics Letters A
314 (2003), nos. 5–6, 374–379, [DOI](https://doi.org/10.1016/S0375-9601(03)00954-X), read in
[arXiv:quant-ph/0304175v1, (6)–(11), p. 3](https://arxiv.org/pdf/quant-ph/0304175v1#page=3)
for the symmetric and antisymmetric subspaces. The finite weighted second moment is proved here. -/
theorem finite_second_moment (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    let d : ℂ := Fintype.card ι
    let pair := fun ψ : Ket ι ↦ (MState.pure ψ).m ⊗ₖ (MState.pure ψ).m
    (1 / (d * (d+1))) • (∑ i : ι, pair (Ket.basis i)) +
      (d / ((4 : ℂ) ^ Fintype.card ι * (d+1))) • (∑ k : ι → Fin 4, pair (phaseKet k)) =
      (1 / (d * (d+1))) • ((1 : Matrix (ι × ι) (ι × ι) ℂ) +
        Equiv.Perm.permMatrix ℂ (Equiv.prodComm ι ι)) := by exact design

/-! ## D. Choi contraction and the sharp upper bound -/

omit [Nonempty ι] in
private lemma contract (Φ : CPTPMap ι ι) (X : M ι) :
    (Φ.map X * Xᵀ).trace = (Φ.choi * (Xᵀ ⊗ₖ Xᵀ)).trace := by
  have he (i j : ι) : Φ.map X i j = ∑ k, ∑ l, X k l * Φ.choi (i, k) (j, l) := by
    change Φ.map X i j = MatrixMap.of_choi_matrix Φ.choi X i j
    rw [CPTPMap.choi, MatrixMap.choi_map_inv]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, he,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm (f := fun j k ↦ ∑ l, X k l * Φ.choi (i, k) (j, l) * X i j)]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  ring

private def sc (Φ : CPTPMap ι ι) (ψ : Ket ι) := (Φ.choi*(P ψ ⊗ₖ P ψ)).trace.re

omit [Nonempty ι] in
private lemma eval_ck (Φ : CPTPMap ι ι) (ψ : Ket ι) : fidelity Φ (conjugateKet ψ) = sc Φ ψ := by
  rw [fscore, contract, Pc, Matrix.transpose_transpose]; rfl

private def wb (ι : Type*) [Fintype ι] : ℝ := 1/(D ι*(D ι + 1))

private def wf (ι : Type*) [Fintype ι] : ℝ := D ι/((4 : ℝ)^Fintype.card ι*(D ι + 1))

private lemma av (Φ : CPTPMap ι ι) :
    wb ι * ∑ i, sc Φ (Ket.basis i) + wf ι * ∑ k, sc Φ (phaseKet k) =
      wb ι*(Φ.choi*(1+S ι)).trace.re := by
  have hh := congrArg (fun X : M (ι × ι) ↦ (Φ.choi*X).trace) (design (ι := ι))
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_add, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul] at hh
  have hB : ((wb ι : ℝ) : ℂ) = 1/(N ι*(N ι + 1)) := by simp [wb, D, N]
  have hF : ((wf ι : ℝ) : ℂ) = N ι/((4 : ℂ)^Fintype.card ι*(N ι + 1)) := by simp [wf, D, N]
  rw [← hB, ← hF] at hh; have hr := congrArg Complex.re hh
  simpa only [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum, sc] using hr

omit [Nonempty ι] in
private lemma tr_bound (Φ : CPTPMap ι ι) : (Φ.choi*(1+S ι)).trace.re ≤ 2*D ι := by
  -- Positivity of J and I − SWAP bounds their trace pairing.
  let A : HermitianMat (ι × ι) ℂ := ⟨Φ.choi, Φ.choi_PSD_of_CPTP.1⟩
  let B : HermitianMat (ι × ι) ℂ := ⟨1-S ι, minus_ps.1⟩
  have h := HermitianMat.inner_ge_zero
    (show 0 ≤ A from HermitianMat.zero_le_iff.mpr Φ.choi_PSD_of_CPTP)
    (show 0 ≤ B from HermitianMat.zero_le_iff.mpr minus_ps)
  rw [HermitianMat.inner_eq_re_trace] at h; change 0 ≤ (Φ.choi*(1-S ι)).trace.re at h
  rw [Matrix.mul_sub, mul_one, Matrix.trace_sub, Complex.sub_re] at h
  have ht : Φ.choi.trace.re = D ι := by rw [Φ.Tr_of_choi_of_CPTP]; simp
  rw [Matrix.mul_add, mul_one, Matrix.trace_add, Complex.add_re]; linarith

private lemma weights : wb ι * D ι + wf ι * (Fintype.card (ι → Fin 4) : ℝ) = 1 := by
  unfold wb wf
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hp : 0 < D ι := Nat.cast_pos.mpr Fintype.card_pos
  field_simp
  ring

omit [Nonempty ι] [DecidableEq ι] in
private lemma cb (i : ι) : conjugateKet (Ket.basis i) = Ket.basis i := by
  classical
  ext j; by_cases h : i = j <;> simp [conjugateKet, Ket.basis, Ket.apply, h]

omit [DecidableEq ι] in
private lemma cf (k : ι → Fin 4) : conjugateKet (phaseKet k) = phaseKet (-k) := by
  ext i; change star (root (k i) / ((Real.sqrt (D ι) : ℝ) : ℂ)) = root (-(k i)) / _
  rw [star_div₀]
  have ch (j : Fin 4) : star (root j) = root (-j) := by fin_cases j <;> norm_num [root]
  rw [ch, Complex.star_def, Complex.conj_ofReal]

private lemma avg_upper (Φ : CPTPMap ι ι) :
    wb ι * ∑ i, fidelity Φ (Ket.basis i) + wf ι * ∑ k, fidelity Φ (phaseKet k) ≤ 2/(D ι + 1) := by
  have hb (i : ι) : sc Φ (Ket.basis i) = fidelity Φ (Ket.basis i) :=
    (eval_ck Φ _).symm.trans (congrArg (fidelity Φ) (cb i))
  have hf : (∑ k, sc Φ (phaseKet k)) = ∑ k, fidelity Φ (phaseKet k) := by
    simp_rw [← eval_ck, cf]
    exact Equiv.sum_comp (Equiv.neg (ι → Fin 4)) (fun k ↦ fidelity Φ (phaseKet k))
  have he := av Φ; simp_rw [hb] at he; rw [hf] at he; rw [he]
  calc
    _ ≤ wb ι * (2*D ι) := mul_le_mul_of_nonneg_left (tr_bound Φ) (by unfold wb; positivity)
    _ = _ := by unfold wb; have hp : 0 < D ι := Nat.cast_pos.mpr Fintype.card_pos; field_simp

/-- **Finite-test bound for transposition fidelity.** For an arbitrary channel on a finite
$d$-dimensional system, test its overlap with the conjugated input. Weight each basis ket
by $1/[d(d+1)]$ and each flat four-phase ket by $d/[4^d(d+1)]$. The mean fidelity is at
most $2/(d+1)$, without assuming any symmetry of the channel.

Source: F. Buscemi et al., *Optimal realization of the transposition maps*, Physics Letters A
314 (2003), nos. 5–6, 374–379, [DOI](https://doi.org/10.1016/S0375-9601(03)00954-X), read in
[arXiv:quant-ph/0304175v1, (6)–(11), p. 3; (16),
p. 4](https://arxiv.org/pdf/quant-ph/0304175v1#page=3).
The finite-test bound for unrestricted channels is proved here. -/
theorem finite_test_bound (Φ : CPTPMap ι ι) :
    let d : ℝ := Fintype.card ι
    (1 / (d * (d+1))) * (∑ i : ι, fidelity Φ (Ket.basis i)) +
      (d / ((4 : ℝ) ^ Fintype.card ι * (d+1))) * (∑ k : ι → Fin 4, fidelity Φ (phaseKet k)) ≤
      2 / (d+1) := by exact avg_upper Φ

/-- **Optimal universal approximation to transposition.** Over all CPTP maps on a nonempty
finite complex system of dimension $d$, the largest fidelity guaranteed with the conjugated
ket for every pure input is $2/(d+1)$. The channel $A\mapsto(\operatorname{Tr}(A)I+A^{\mathsf T})/
(d+1)$ attains that value on each input separately. The guarantee holds in particular for every
$d\ge2$; it is one in dimension one.

Source: F. Buscemi et al., *Optimal realization of the transposition maps*, Physics Letters A
314 (2003), nos. 5–6, 374–379, [DOI](https://doi.org/10.1016/S0375-9601(03)00954-X), read in
[arXiv:quant-ph/0304175v1, (8), p. 3; (14)–(16),
p. 4](https://arxiv.org/pdf/quant-ph/0304175v1#page=4).
The paper derives the channel and fidelity under the covariance condition (8). The worst-case
optimum over unrestricted channels is proved here. -/
theorem optimal_transposition (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    let B := 2 / ((Fintype.card ι : ℝ) + 1)
    IsGreatest {r : ℝ | ∃ Φ : CPTPMap ι ι, ∀ ψ : Ket ι, r ≤ fidelity Φ ψ} B ∧
    ∀ ψ : Ket ι, fidelity channel ψ = B := by
  intro B
  refine ⟨⟨⟨channel, fun ψ ↦ (witness ψ).ge⟩, ?_⟩, witness⟩
  rintro r ⟨Φ, hr⟩
  have a := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hr (Ket.basis i))
  have b := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) ↦ hr (phaseKet k))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at a b
  have w₁ : 0 ≤ wb ι := by unfold wb; positivity
  have w₂ : 0 ≤ wf ι := by unfold wf; positivity
  calc
    r = (wb ι * D ι + wf ι * (Fintype.card (ι → Fin 4) : ℝ)) * r := by rw [weights, one_mul]
    _ ≤ wb ι * ∑ i, fidelity Φ (Ket.basis i) + wf ι * ∑ k, fidelity Φ (phaseKet k) := by
      rw [add_mul, mul_assoc, mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left a w₁) (mul_le_mul_of_nonneg_left b w₂)
    _ ≤ B := finite_test_bound Φ

end OptimalTransposition
