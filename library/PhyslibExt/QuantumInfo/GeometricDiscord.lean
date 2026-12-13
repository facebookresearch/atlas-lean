/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Mixed.MState
public import QuantumInfo.States.Pure.Qubit
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Squared Hilbert–Schmidt geometric discord of two qubits

## i. The classical states

Alice is classical in some orthonormal basis, not necessarily the computational basis. The two
conditional states on Bob are unrestricted. The distance used here is squared and not doubled.

## ii. The projection and its direction

In each basis the nearest classical state is the block-diagonal part of the given density matrix.
Compressing onto each block supplies valid probabilities and conditional states. In the Pauli
coordinates the remaining minimization is a three-dimensional Rayleigh quotient.
-/

noncomputable section
open Matrix
open scoped Matrix MatrixOrder ComplexOrder Kronecker
namespace PhyslibExt.QuantumInfo.GeometricDiscord

/-- One qubit index. -/
private abbrev Q := Qubit
/-- The computational basis of two qubits. -/
private abbrev B := Q × Q
/-- One-qubit matrices. -/
private abbrev O := Matrix Q Q ℂ
/-- Two-qubit matrices. -/
private abbrev M := Matrix B B ℂ
/-- Real Bloch coordinates. -/
private abbrev V := Fin 3 → ℝ
/-- Real matrices acting on Bloch vectors. -/
private abbrev R := Matrix (Fin 3) (Fin 3) ℝ
/-- Changes of qubit orthonormal basis. -/
private abbrev U := unitaryGroup Q ℂ
/-- Pauli matrices in coordinate order. -/
private abbrev σ : Fin 3 → O := ![Qubit.X.val, Qubit.Y.val, Qubit.Z.val]
/-- Projector onto one basis column. -/
private abbrev proj (u : U) (k : Q) := vecMulVec (u.val.col k) (star (u.val.col k))

/-- **Classical on the first qubit.** Some orthonormal basis of Alice, given by the columns of a
unitary, makes the state a mixture of its two basis projectors tensored with density states of Bob.
The two probabilities may include zero.

Source: B. Dakić, V. Vedral and Č. Brukner, *Necessary and sufficient condition for non-zero
quantum discord*, Phys. Rev. Lett. 105 (2010), 190502,
[DOI](https://doi.org/10.1103/PhysRevLett.105.190502), read in arXiv:1004.0190v2,
[pp. 2–3](https://arxiv.org/pdf/1004.0190v2#page=2), following (9). -/
@[expose] public def ClassicalOnAlice (χ : MState (Qubit × Qubit)) : Prop :=
  ∃ (u : unitaryGroup Qubit ℂ) (p : Qubit → ℝ) (τ : Qubit → MState Qubit),
    (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧ χ.m = ∑ k, p k •
      (vecMulVec (u.val.col k) (star (u.val.col k)) ⊗ₖ (τ k).m)

/-- Embed Bob's space as the block for one Alice outcome. -/
private def embed (u : U) (k : Q) : Matrix B Q ℂ := of fun ij j ↦ u.val ij.1 k * (1 : O) ij.2 j
private lemma embed_outer (u : U) (k) (A : O) :
    embed u k * A * (embed u k)ᴴ = proj u k ⊗ₖ A := by
  ext ⟨i, a⟩ ⟨j, b⟩; fin_cases a <;> fin_cases b <;>
    simp [embed, proj, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply,
      kroneckerMap_apply, vecMulVec_apply]; all_goals ring
private lemma proj_sum (u : U) : ∑ k, proj u k = 1 := by
  have h := mem_unitaryGroup_iff.mp u.2; ext i j; exact congrFun₂ h i j
private lemma proj_mul (u : U) (i j : Q) : proj u i * proj u j = if i = j then proj u i else 0 := by
  rw [vecMulVec_mul_vecMulVec]
  have h : star (u.val.col i) ⬝ᵥ u.val.col j = (1 : O) i j :=
    congrFun₂ (mem_unitaryGroup_iff'.mp u.2) i j
  rw [h, Matrix.one_apply]; split_ifs with e <;> simp_all only [one_smul, zero_smul, vecMulVec_zero]
private lemma proj_H (u : U) (k) : (proj u k).IsHermitian := (PosSemidef.outer_self_conj _).1
/-- Difference of the two basis projectors, with eigenvalues $+1,-1$. -/
private def S (u : U) := proj u 0 - proj u 1
private lemma S_H (u : U) : (S u).IsHermitian := (proj_H u 0).sub (proj_H u 1)
private lemma S_sq (u : U) : S u * S u = 1 := by
  have sum := proj_sum u; rw [Fin.sum_univ_two] at sum
  simp [S, Matrix.sub_mul, Matrix.mul_sub, proj_mul, sum]
private lemma S_tr (u : U) : (S u).trace = 0 := by
  have h (k : Q) : (proj u k).trace = 1 := by
    rw [proj, trace_vecMulVec, dotProduct_comm]
    exact (congrFun₂ (mem_unitaryGroup_iff'.mp u.2) k k).trans (Matrix.one_apply_eq ..)
  rw [S, Matrix.trace_sub, h, h, sub_self]
/-- The local involution on both qubits. -/
private abbrev W (u : U) := S u ⊗ₖ (1 : O)
private lemma W_H (u : U) : (W u).IsHermitian := by
  change _ᴴ = _; rw [conjTranspose_kronecker, (S_H u).eq, conjTranspose_one]
private lemma W_sq (u : U) : W u * W u = 1 := by
  rw [← mul_kronecker_mul, S_sq, Matrix.one_mul, one_kronecker_one]
/-- Conjugating by the basis sign and averaging removes just the off-diagonal blocks. -/
private def pinch (u : U) (A : M) := (1 / 2 : ℝ) • (A + W u * A * W u)
private lemma flip (u : U) (A : M) : W u * (W u * A * W u) * W u = A := by
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (W u) (W u), W_sq, Matrix.one_mul, Matrix.mul_one]
private lemma pinch_fixed (u : U) (A : M) : W u * pinch u A * W u = pinch u A := by
  simp only [pinch, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    flip, add_comm]
private lemma pure_fixed (u : U) (k : Q) (A : O) : W u * (proj u k ⊗ₖ A) * W u = proj u k ⊗ₖ A := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]; congr 1
  fin_cases k <;> simp [S, Matrix.sub_mul, Matrix.mul_sub, proj_mul]
private lemma pinch_eq (u : U) (A : M) : pinch u A =
    ∑ k, embed u k * ((embed u k)ᴴ * A * embed u k) * (embed u k)ᴴ := by
  have h (k : Q) : embed u k * (embed u k)ᴴ = proj u k ⊗ₖ (1 : O) := by
    simpa using embed_outer u k 1
  have re (k : Q) : embed u k * ((embed u k)ᴴ * A * embed u k) * (embed u k)ᴴ =
      (proj u k ⊗ₖ (1 : O)) * A * (proj u k ⊗ₖ (1 : O)) := by rw [← h]; simp only [Matrix.mul_assoc]
  let P := proj u 0 ⊗ₖ (1 : O); let F := proj u 1 ⊗ₖ (1 : O)
  have add : P + F = 1 := by
    rw [← add_kronecker]; rw [← Fin.sum_univ_two, proj_sum, one_kronecker_one]
  have sub : W u = P - F := by ext i j; simp [W, S, P, F, kroneckerMap_apply, sub_mul]
  have e : A = (P + F) * A * (P + F) := by rw [add, Matrix.one_mul, Matrix.mul_one]
  simp only [re, Fin.sum_univ_two, pinch, sub]
  change (1 / 2 : ℝ) • (A + (P - F) * A * (P - F)) = P * A * P + F * A * F
  nth_rw 1 [e]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
  ext i j; simp [Complex.real_smul]; ring

private lemma normalized_block (A : O) (hp : A.PosSemidef) :
    ∃ τ : MState Q, A = A.trace.re • τ.m := by
  have hn : 0 ≤ A.trace.re := (RCLike.nonneg_iff.mp hp.trace_nonneg).1
  by_cases z : A.trace.re = 0
  · have e : A.trace = 0 :=
      (hp.1.re_trace_eq_trace).symm.trans (by rw [show RCLike.re A.trace = 0 from z]; simp)
    exact ⟨MState.uniform, by rw [z, zero_smul, hp.trace_eq_zero_iff.mp e]⟩
  · let H : HermitianMat Q ℂ := ⟨A, hp.1⟩; let t := A.trace.re
    let τ : MState Q := ⟨t⁻¹ • H, HermitianMat.zero_le_iff.mpr (hp.smul (inv_nonneg.mpr hn)), by
      rw [HermitianMat.trace_smul]; change t⁻¹ * t = 1; simp [t, z]⟩
    refine ⟨τ, ?_⟩; change A = t • (t⁻¹ • A); rw [smul_smul]; simp [t, z]
private lemma pinch_state (ρ : MState B) (u : U) :
    ∃ χ : MState B, ClassicalOnAlice χ ∧ χ.m = pinch u ρ.m := by
  let A (k : Q) := (embed u k)ᴴ * ρ.m * embed u k
  have ps (k) : (A k).PosSemidef := ρ.psd.conjTranspose_mul_mul_same _
  choose τ eq using fun k ↦ normalized_block (A k) (ps k)
  have sum : pinch u ρ.m = ∑ k, (A k).trace.re • (proj u k ⊗ₖ (τ k).m) := by
    rw [pinch_eq]; apply Finset.sum_congr rfl; intro k _; rw [embed_outer]; change _ ⊗ₖ A k = _
    nth_rw 1 [eq k]; rw [kronecker_smul]
  have tr : (pinch u ρ.m).trace.re = 1 := by
    rw [pinch, Matrix.trace_smul, Matrix.trace_add, trace_mul_cycle, W_sq, Matrix.one_mul, ρ.tr']
    norm_num [Complex.real_smul]
  have hp : (pinch u ρ.m).PosSemidef := by
    have ps := ρ.psd.mul_mul_conjTranspose_same (W u); rw [(W_H u).eq] at ps
    exact (ρ.psd.add ps).smul (show 0 ≤ (1 / 2 : ℝ) by norm_num)
  let χ : MState B := ⟨⟨_, hp.1⟩, HermitianMat.zero_le_iff.mpr hp, tr⟩
  refine ⟨χ, ⟨u, fun k ↦ (A k).trace.re, τ,
    fun k ↦ (RCLike.nonneg_iff.mp (ps k).trace_nonneg).1, ?_, sum⟩, rfl⟩
  have tt (k : Q) : (proj u k).trace = 1 := by
    rw [proj, trace_vecMulVec, dotProduct_comm]
    exact (congrFun₂ (mem_unitaryGroup_iff'.mp u.2) k k).trans (Matrix.one_apply_eq ..)
  rw [sum, Matrix.trace_sum] at tr
  simpa [Matrix.trace_smul, trace_kronecker, tt, (τ _).tr', Complex.real_smul] using tr
/-- The real trace pairing. -/
private def pair (A B : M) := (A * B).trace.re
/-- The squared Hilbert–Schmidt distance on Hermitian inputs. -/
private abbrev distSq (A B : M) := pair (A - B) (A - B)
private lemma fixed_best (u : U) (A C : M) (hA : A.IsHermitian) (hC : C.IsHermitian)
    (h : W u * C * W u = C) : distSq A (pinch u A) ≤ distSq A C := by
  let P := pinch u A; let H := A - P; let L := P - C
  have pfix := pinch_fixed u A
  have neg : W u * H * W u = -H := by
    dsimp only [H, P]; rw [Matrix.mul_sub, Matrix.sub_mul, pfix]; unfold pinch; ext i j
    simp [Complex.real_smul]; ring
  have pos : W u * L * W u = L := by dsimp only [L, P]; rw [Matrix.mul_sub, Matrix.sub_mul, pfix, h]
  have cross : pair H L = 0 := by
    have e : pair (W u * H * W u) (W u * L * W u) = pair H L := by
      unfold pair
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (W u) (W u), W_sq, Matrix.one_mul]
      rw [← Matrix.mul_assoc (W u), trace_mul_cycle]
      simp [Matrix.mul_assoc, W_sq, trace_mul_comm L H]
    rw [neg, pos] at e; simp [pair] at e ⊢; linarith
  have ph : P.IsHermitian := by
    apply Matrix.IsHermitian.smul
    · apply hA.add
      change _ᴴ = _; rw [conjTranspose_mul, conjTranspose_mul, (W_H u).eq, hA.eq, Matrix.mul_assoc]
    · exact IsSelfAdjoint.all _
  have ll := Matrix.posSemidef_conjTranspose_mul_self L
  rw [(ph.sub hC).eq] at ll
  have nn : 0 ≤ pair L L := (RCLike.nonneg_iff.mp ll.trace_nonneg).1
  change pair H H ≤ _; have sub : A - C = H + L := by dsimp [H, L]; abel
  rw [distSq, sub]; unfold pair at *; rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.trace_add, Complex.add_re]; rw [trace_mul_comm L H, cross]; linarith

/-- Traceless Pauli observable $n\cdot\sigma$. -/
private def spin (n : V) : O := !![(n 2 : ℂ), (n 0 : ℂ) - Complex.I * n 1;
  (n 0 : ℂ) + Complex.I * n 1, -(n 2 : ℂ)]
private lemma spin_H (n : V) : (spin n).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spin, conjTranspose_apply]; ring
private lemma spin_tr (n : V) : (spin n).trace = 0 := by simp [spin, Matrix.trace, Fin.sum_univ_two]
private lemma spin_sq (n : V) : spin n * spin n = (n ⬝ᵥ n) • (1 : O) := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [spin, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul,
      dotProduct, Fin.sum_univ_three, Complex.mul_re, Complex.mul_im] <;> ring
private lemma spin_sum (n : V) : spin n = ∑ j, n j • σ j := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [spin, σ, Qubit.X, Qubit.Y, Qubit.Z, Fin.sum_univ_three,
    Matrix.smul_apply, Complex.real_smul] <;> ring
private lemma from_basis (u : U) : ∃ n : V, n ⬝ᵥ n = 1 ∧ S u = spin n := by
  let A := S u; let n : V := ![(A 0 1).re, -(A 0 1).im, (A 0 0).re]
  have eq (i j) := congrFun₂ (S_H u).eq i j
  have real (i) : (A i i).im = 0 := by
    have a := congrArg Complex.im (eq i i); dsimp [A]; simp [conjTranspose_apply] at a; linarith
  have off := eq 0 1; change (starRingEnd ℂ) (A 1 0) = A 0 1 at off
  have tr : A 0 0 + A 1 1 = 0 := by
    simpa only [Matrix.trace, Fin.sum_univ_two, diag_apply] using S_tr u
  have tr' := congrArg Complex.re tr
  have re := congrArg Complex.re off; have im := congrArg Complex.im off
  simp only [Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.zero_re] at re im tr'
  have e : A = spin n := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [spin, n, Complex.mul_re, Complex.mul_im, real] <;> linarith
  refine ⟨n, ?_, e⟩; have sq : A * A = 1 := S_sq u
  rw [e, spin_sq] at sq; have z := congrArg Complex.re (congrFun₂ sq 0 0)
  simpa [Complex.real_smul] using z
private lemma S_eq (u : U) : S u = u.val * σ 2 * u.valᴴ := by
  ext i j; simp [S, proj, vecMulVec_apply, Matrix.mul_apply,
    Fin.sum_univ_two, σ, Qubit.Z, Matrix.conjTranspose_apply]; ring
private lemma to_basis (n : V) (hn : n ⬝ᵥ n = 1) : ∃ u : U, S u = spin n ∨ S u = -spin n := by
  let H := spin_H n; let u := H.eigenvectorUnitary; let d := H.eigenvalues
  have dec : spin n = u.val * diagonal (fun i ↦ (d i : ℂ)) * u.valᴴ := H.spectral_theorem
  have tr := congrArg Complex.re H.trace_eq_sum_eigenvalues; rw [spin_tr] at tr
  change 0 = (∑ j : Q, (d j : ℂ)).re at tr
  simp only [Fin.sum_univ_two, Complex.add_re, Complex.ofReal_re] at tr
  have det : (spin n).det.re = -1 := by
    have e : (spin n).det.re = -(n ⬝ᵥ n) := by
      simp [spin, Matrix.det_fin_two, dotProduct, Fin.sum_univ_three,
        Complex.mul_re, Complex.mul_im]
      ring
    rw [e, hn]
  have mul := congrArg Complex.re H.det_eq_prod_eigenvalues; rw [det] at mul
  change -1 = (∏ j : Q, (d j : ℂ)).re at mul
  rw [Fin.prod_univ_two, ← Complex.ofReal_mul, Complex.ofReal_re] at mul
  have z : d 0 = 1 ∨ d 0 = -1 := by
    apply eq_or_eq_neg_of_sq_eq_sq; nlinarith [mul, tr, congrArg (d 0 * ·) tr]
  refine ⟨u, ?_⟩; rcases z with h | h
  · left; rw [dec, S_eq]; congr 2; ext i j
    fin_cases i <;> fin_cases j <;> simp [σ, Qubit.Z, h, show d 1 = -1 by linarith]
  · right; rw [dec, S_eq, ← Matrix.neg_mul, ← Matrix.mul_neg]; congr 2; ext i j
    fin_cases i <;> fin_cases j <;> simp [σ, Qubit.Z, h, show d 1 = 1 by linarith]

/-- The identity followed by the three Pauli matrices. -/
private abbrev pauli : Fin 4 → O := ![1, Qubit.X.val, Qubit.Y.val, Qubit.Z.val]
/-- The coordinate $\mathrm{Re}\,\mathrm{tr}(A(L\otimes R))$, equal to the trace for Hermitian
$A,L,R$. -/
private def coeff (A : M) (L R : O) := (A * (L ⊗ₖ R)).trace.re
private lemma pauli_H (i : Fin 4) : (pauli i).IsHermitian := by
  ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [pauli, σ, Qubit.X, Qubit.Y, Qubit.Z, conjTranspose_apply]
private lemma coeff_real (A : M) (hA : A.IsHermitian) (i j : Fin 4) :
    (coeff A (pauli i) (pauli j) : ℂ) = (A * (pauli i ⊗ₖ pauli j)).trace := by
  let P := pauli i ⊗ₖ pauli j
  have h : Pᴴ = P := by rw [conjTranspose_kronecker, (pauli_H i).eq, (pauli_H j).eq]
  apply Complex.conj_eq_iff_re.mp; change star (A * P).trace = (A * P).trace
  rw [← trace_conjTranspose, conjTranspose_mul, h, hA.eq, trace_mul_comm]
-- Each of the sixteen entry identities is a polynomial in the matrix entries.
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1400000 in
-- Expanding both Pauli indices and all four two-qubit matrix indices needs extra heartbeats.
private lemma pauli_expand (A : M) : (4 : ℂ) • A = ∑ i : Fin 4, ∑ j : Fin 4,
    (A * (pauli i ⊗ₖ pauli j)).trace • (pauli i ⊗ₖ pauli j) := by
  ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Fin.sum_univ_four, pauli, σ, Qubit.X, Qubit.Y, Qubit.Z,
      Matrix.trace, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply,
      kroneckerMap_apply, Matrix.add_apply,
      Matrix.smul_apply, Complex.I_sq] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring
private lemma parseval (A : M) (hA : A.IsHermitian) :
    4 * pair A A = ∑ i : Fin 4, ∑ j : Fin 4, (coeff A (pauli i) (pauli j)) ^ 2 := by
  have h := congrArg (fun Z : M ↦ (A * Z).trace.re) (pauli_expand A)
  simp only [Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum, Complex.re_sum,
    smul_eq_mul, ← coeff_real A hA, ← Complex.ofReal_mul, Complex.ofReal_re] at h
  simpa [pair, pow_two] using h
private lemma anti (n : V) (i : Fin 3) : spin n * σ i + σ i * spin n = (2 * n i) • (1 : O) := by
  ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;>
    apply Complex.ext <;> norm_num [spin, σ, Qubit.X, Qubit.Y, Qubit.Z, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.one_apply, Complex.real_smul,
      Complex.mul_re, Complex.mul_im] <;> ring
private lemma refl_sigma (n : V) (hn : n ⬝ᵥ n = 1) (i) :
    spin n * σ i * spin n = (2 * n i) • spin n - σ i := by
  have e := congrArg (· * spin n) (anti n i)
  simp only [Matrix.add_mul, Matrix.mul_assoc (σ i), spin_sq, hn, one_smul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.one_mul] at e; exact eq_sub_of_add_eq e

/-- Three Alice Pauli coordinates for each of Bob's four Pauli indices. -/
private abbrev F (A : M) : Matrix (Fin 3) (Fin 4) ℝ := of fun i j ↦ coeff A (σ i) (pauli j)
private lemma residual (A : M) (u : U) (L R : O) : coeff (A - pinch u A) L R =
    (coeff A L R - coeff A (S u * L * S u) R) / 2 := by
  have flip : ((W u * A * W u) * (L ⊗ₖ R)).trace = (A * ((S u * L * S u) ⊗ₖ R)).trace := by
    have kron : W u * (L ⊗ₖ R) * W u = (S u * L * S u) ⊗ₖ R := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [← kron, Matrix.mul_assoc (W u) A, Matrix.mul_assoc (W u), trace_mul_comm (W u)]
    simp only [Matrix.mul_assoc]
  simp only [coeff, pinch, Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, flip, Complex.sub_re, Complex.add_re, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
private lemma coeff_dir (A : M) (n : V) (i : Fin 3) (j : Fin 4) :
    coeff A ((2 * n i) • spin n - σ i) (pauli j) = 2 * n i * (n ⬝ᵥ (F A).col j) - F A i j := by
  have sub (L K B : O) : (L - K) ⊗ₖ B = L ⊗ₖ B - K ⊗ₖ B := by
    ext a b; simp [kroneckerMap_apply, sub_mul]
  simp only [coeff, sub, spin_sum, Fin.sum_univ_three, add_kronecker, smul_kronecker,
    Matrix.mul_sub,
    Matrix.mul_smul, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add]
  simp [Complex.real_smul, F, coeff, dotProduct, Fin.sum_univ_three]; ring
private lemma cost (A : M) (hA : A.IsHermitian) (u : U) (n : V) (hn : n ⬝ᵥ n = 1)
    (axis : S u = spin n ∨ S u = -spin n) :
    4 * distSq A (pinch u A) = (F A * (F A)ᵀ).trace - n ⬝ᵥ ((F A * (F A)ᵀ) *ᵥ n) := by
  let Z := A - pinch u A
  have hp : (pinch u A).IsHermitian := by
    apply Matrix.IsHermitian.smul
    · apply hA.add; change _ᴴ = _
      rw [conjTranspose_mul, conjTranspose_mul, (W_H u).eq, hA.eq, Matrix.mul_assoc]
    · exact IsSelfAdjoint.all _
  have id (j) : coeff Z (pauli 0) (pauli j) = 0 := by
    dsimp only [Z]; rw [residual]
    change (_ - coeff A (S u * 1 * S u) (pauli j)) / 2 = 0; rw [Matrix.mul_one, S_sq]; simp [pauli]
  have sv (i : Fin 3) : pauli i.succ = σ i := by fin_cases i <;> rfl
  have row (i j) : coeff Z (pauli i.succ) (pauli j) = F A i j - n i * (n ⬝ᵥ (F A).col j) := by
    dsimp only [Z]; rw [residual, sv]
    have e : S u * σ i * S u = spin n * σ i * spin n := by rcases axis with h | h <;> simp [h]
    rw [e, refl_sigma n hn, coeff_dir]; change (_ - (2 * _ * _ - _)) / 2 = _
    dsimp only [F, Matrix.of_apply]; ring
  have col (j : Fin 4) : ∑ i, (F A i j - n i * (n ⬝ᵥ (F A).col j)) ^ 2 =
      (∑ i, (F A i j) ^ 2) - (n ⬝ᵥ (F A).col j) ^ 2 := by
    let t := n ⬝ᵥ (F A).col j
    have eql : (∑ i, n i * F A i j) = t := rfl
    have ns : (∑ i, n i ^ 2) = 1 := by simpa [dotProduct, pow_two] using hn
    calc _ = ∑ i, ((F A i j) ^ 2 - 2 * t * (n i * F A i j) + t ^ 2 * n i ^ 2) := by
               apply Finset.sum_congr rfl; intro i _; dsimp only [t]; ring
         _ = _ := by
               rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                 ← Finset.mul_sum, eql, ns]
               dsimp only [t]; ring
  change 4 * pair Z Z = _; rw [parseval Z (hA.sub hp), Fin.sum_univ_succ]
  simp only [id, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, zero_add, row]
  rw [Finset.sum_comm]; simp_rw [col]; rw [Finset.sum_sub_distrib]; congr 1
  · rw [Finset.sum_comm]; simp [Matrix.trace, Matrix.mul_apply, pow_two]
  · let X := F A; let w := Xᵀ *ᵥ n
    have e (j) : n ⬝ᵥ X.col j = w j := by simp [w, Matrix.mulVec, dotProduct, mul_comm]
    change (∑ j, (n ⬝ᵥ X.col j) ^ 2) = n ⬝ᵥ ((X * Xᵀ) *ᵥ n)
    simp_rw [e]; rw [← mulVec_mulVec, dotProduct_mulVec]; change (∑ j, w j ^ 2) = (n ᵥ* X) ⬝ᵥ w
    rw [← mulVec_transpose]; simp only [pow_two, dotProduct, w]

private lemma rayleigh (K : R) (hK : K.IsHermitian) :
    let top := Finset.univ.sup' Finset.univ_nonempty hK.eigenvalues
    (∀ n : V, n ⬝ᵥ n = 1 → n ⬝ᵥ (K *ᵥ n) ≤ top) ∧ ∃ n : V, n ⬝ᵥ n = 1 ∧ K *ᵥ n = top • n := by
  intro c
  have le (i) : hK.eigenvalues i ≤ c := Finset.le_sup' _ (Finset.mem_univ i)
  constructor
  · intro n hn; have e := (Matrix.PosSemidef.le_smul_one_of_eigenvalues_iff hK c).mp le
    have z := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr e)).dotProduct_mulVec_nonneg n
    simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      hn, sub_nonneg] using z
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hK.eigenvalues
    let n : V := ⇑(hK.eigenvectorBasis i)
    have hn : n ⬝ᵥ n = 1 := by
      have ht := congrFun₂ ((mem_orthogonalGroup_iff' _ _).mp hK.eigenvectorUnitary.2) i i
      exact ht.trans (Matrix.one_apply_eq ..)
    refine ⟨n, hn, ?_⟩; change c = hK.eigenvalues i at hi
    rw [hi]; exact hK.mulVec_eigenvectorBasis i

private lemma gram_eq (A : M) : F A * (F A)ᵀ =
    vecMulVec (fun i ↦ coeff A (σ i) 1) (fun i ↦ coeff A (σ i) 1) +
    (of fun i j ↦ coeff A (σ i) (σ j)) * (of fun i j ↦ coeff A (σ i) (σ j))ᵀ := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three,
    pauli, F, vecMulVec_apply, σ, Function.swap]; ring

/-- **Two-qubit geometric discord, measured on Alice.** The least squared Hilbert–Schmidt distance
from $\rho$ to a state classical on Alice is $(\operatorname{tr}K-\lambda_{\max}(K))/4$, where
$K=aa^T+TT^T$, $a$ is Alice's Bloch vector and $T$ is the unweighted Pauli correlation matrix.
A minimizing state is obtained by dephasing Alice along a unit top eigenvector of $K$. The squared
distance is not doubled, and the top eigenvalue need not be simple.

Source: B. Dakić, V. Vedral and Č. Brukner, *Necessary and sufficient condition for non-zero
quantum discord*, Phys. Rev. Lett. 105 (2010), 190502,
[DOI](https://doi.org/10.1103/PhysRevLett.105.190502), read in arXiv:1004.0190v2,
[(8)–(9), p. 2](https://arxiv.org/pdf/1004.0190v2#page=2), and
[(10)–(16), p. 3](https://arxiv.org/pdf/1004.0190v2#page=3). Equation (8) defines the undoubled
squared distance and (16) gives its minimum for two qubits. -/
public theorem isLeast_sqDistance (ρ : MState (Qubit × Qubit)) :
    let σ : Fin 3 → Matrix Qubit Qubit ℂ := ![Qubit.X.val, Qubit.Y.val, Qubit.Z.val]
    let a : Fin 3 → ℝ := fun i ↦ (ρ.m * (σ i ⊗ₖ 1)).trace.re
    let T : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ (ρ.m * (σ i ⊗ₖ σ j)).trace.re
    let K : Matrix (Fin 3) (Fin 3) ℝ := vecMulVec a a + T * Tᵀ
    have hK : K.IsHermitian := by
      exact (PosSemidef.outer_self_conj a).1.add (posSemidef_self_mul_conjTranspose T).1
    let top := Finset.univ.sup' Finset.univ_nonempty hK.eigenvalues
    let value := (K.trace - top) / 4
    let dist := fun χ : MState (Qubit × Qubit) ↦ ((ρ.m - χ.m) * (ρ.m - χ.m)).trace.re
    IsLeast {d | ∃ χ : MState (Qubit × Qubit), ClassicalOnAlice χ ∧ d = dist χ} value ∧
      ∃ (n : Fin 3 → ℝ) (χ : MState (Qubit × Qubit)), n ⬝ᵥ n = 1 ∧ K *ᵥ n = top • n ∧
        ClassicalOnAlice χ ∧ dist χ = value ∧
        let J := (∑ i, n i • σ i) ⊗ₖ (1 : Matrix Qubit Qubit ℂ)
        χ.m = (1 / 2 : ℝ) • (ρ.m + J * ρ.m * J) := by
  intro sig a T K hK top value dist
  have gram : F ρ.m * (F ρ.m)ᵀ = K := gram_eq ρ.m
  obtain ⟨bound, n, hn, en⟩ := rayleigh K hK
  change K *ᵥ n = top • n at en
  have max : n ⬝ᵥ (K *ᵥ n) = top := by rw [en, dotProduct_smul, hn]; simp
  obtain ⟨u, axis⟩ := to_basis n hn
  obtain ⟨χ, cχ, mχ⟩ := pinch_state ρ u
  have opt : dist χ = value := by
    have h := cost ρ.m ρ.psd.1 u n hn axis; rw [gram, max] at h
    change distSq ρ.m χ.m = _; rw [mχ]; dsimp only [value]; linarith
  refine ⟨⟨⟨χ, cχ, opt.symm⟩, ?_⟩, ⟨n, χ, hn, en, cχ, opt, ?_⟩⟩
  · rintro d ⟨τ, ⟨v, p, states, _, _, rep⟩, rfl⟩
    obtain ⟨m, hm, sm⟩ := from_basis v
    have f : W v * τ.m * W v = τ.m := by
      rw [rep, Matrix.mul_sum, Matrix.sum_mul]
      simp_rw [Matrix.mul_smul, Matrix.smul_mul, pure_fixed]
    have lb := fixed_best v ρ.m τ.m ρ.psd.1 τ.psd.1 f
    have h := cost ρ.m ρ.psd.1 v m hm (Or.inl sm); rw [gram] at h
    have le := bound m hm; change m ⬝ᵥ (K *ᵥ m) ≤ top at le
    change (K.trace - top) / 4 ≤ distSq ρ.m τ.m; linarith
  · change χ.m = (1 / 2 : ℝ) • (ρ.m + ((∑ i, n i • σ i) ⊗ₖ (1 : O)) *
      ρ.m * ((∑ i, n i • σ i) ⊗ₖ (1 : O)))
    rw [mχ, ← spin_sum]; unfold pinch W; rcases axis with h | h
    · rw [h]
    · have eq : (-spin n) ⊗ₖ (1 : O) = -(spin n ⊗ₖ (1 : O)) := by ext i j; simp [kroneckerMap_apply]
      rw [h, eq]; simp

end PhyslibExt.QuantumInfo.GeometricDiscord
