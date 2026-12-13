/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Operators.Unitary
public import QuantumInfo.ForMathlib.HermitianMat.Inner
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith

/-!
# Ergotropy and a strict-gap certificate for passive states

How much energy can a unitary remove from a finite system while leaving its Hamiltonian unchanged?

## i. Overview

The input is a density matrix $\rho$ and a complex Hermitian Hamiltonian $H$. An endpoint unitary
$U$ extracts $\operatorname{Tr}(H\rho)-\operatorname{Tr}(HU\rho U^*)$. Pairing the largest
state populations with the lowest energies gives the least final energy. This optimal rotation
works for any ordered choices of eigenbases, including ties. Only the endpoint of the cyclic
process is modeled; no equation for the intermediate driving Hamiltonian is imposed or solved.

## ii. Key results

* `FiniteErgotropy.maximal_work` computes the greatest work over all unitaries, and
  `FiniteErgotropy.ordered_alignment` gives an attaining unitary and its final density matrix.
* `FiniteErgotropy.deficit_certificate` expresses the excess final energy as a sum of energy
  gaps times nonnegative low-energy population deficits, for every unitary.
* `FiniteErgotropy.passivity_iff` shows that zero extractable work is equivalent to saturation
  of the low-energy population bound at each strict energy gap. Equal energies impose no test.

## iii. Table of contents

* A. Complex eigenframes and ordered populations
* B. Bounds on low-energy populations
* C. Summation by parts and attaining rotations
* D. Endpoint work, its maximum and passivity

## iv. References

A. E. Allahverdyan, R. Balian and Th. M. Nieuwenhuizen, *Maximal work extraction from
finite quantum systems*, Europhysics Letters 67 (2004), no. 4, 565–571,
[DOI](https://doi.org/10.1209/epl/i2004-10101-2), read in
[arXiv:cond-mat/0401574v1](https://arxiv.org/pdf/cond-mat/0401574v1), (2), p. 1;
(5)–(9) and the degeneracy discussion, p. 2; (11)–(12), p. 3. They give the optimal energy,
work and aligning unitary. Their (12) compares ordered spectra at equal initial energy. The
all-unitary deficit identity and its strict-gap passivity criterion are proved here.
-/

@[expose] public section

noncomputable section

open Matrix Finset Complex
open scoped Matrix MatrixOrder ComplexOrder

namespace FiniteErgotropy

/-! ## A. Complex eigenframes and ordered populations -/

variable {n : ℕ}

/-- Index set of a nonempty finite spectrum. -/
private abbrev I (n : ℕ) :=
  Fin (n + 1)

/-- Complex Hermitian matrices for the physical system. -/
private abbrev H (n : ℕ) :=
  HermitianMat (I n) ℂ

/-- Group of unitary endpoint transformations. -/
private abbrev G (n : ℕ) :=
  Matrix.unitaryGroup (I n) ℂ

/-- Conjugate a Hermitian operator by a unitary. -/
private def rotate (V : G n) (A : H n) :=
  A.conj V.val

/-- Real diagonal in the computational basis, viewed as a complex Hermitian matrix. -/
private def diag (v : I n → ℝ) :=
  HermitianMat.diagonal ℂ v

/-- Rotate a real diagonal into a specified eigenbasis. -/
private def frame (V : G n) (s : I n → ℝ) :=
  rotate V (diag s)

private lemma groupLaw (U V : G n) (A : H n) : rotate U (rotate V A) = rotate (U * V) A :=
  HermitianMat.conj_conj ..

private lemma cancel (U V : G n) (A : H n) :
    rotate (U * star V) (rotate V A) = rotate U A := by
  rw [groupLaw, mul_assoc, Unitary.star_mul_self, mul_one]

private lemma diag_ip (a b : I n → ℝ) : inner ℝ (diag a) (diag b) = ∑ j, a j * b j := by
  rw [HermitianMat.inner_eq_re_trace]
  change
    ((Matrix.diagonal (fun i ↦ (a i : ℂ)) * Matrix.diagonal (fun i ↦ (b i : ℂ))).trace).re =
      _
  simp [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]

private lemma framed_ip (V : G n) (a b : I n → ℝ) :
    inner ℝ (frame V a) (frame V b) = ∑ j, a j * b j := by
  unfold frame rotate
  rw [HermitianMat.inner_conj_unitary, diag_ip]

/-- Identify the decreasing order indices with the native spectral-theorem labels. -/
private def order (n : ℕ) : I n ≃ I n :=
  (finCongr (Fintype.card_fin (n + 1)).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin _))

/-- Eigenvalues reindexed in decreasing order. -/
private def spectrum (A : H n) (i : I n) :=
  A.H.eigenvalues (order n i)

private lemma decreasing (A : H n) : Antitone (spectrum A) := by
  intro i j h
  unfold spectrum Matrix.IsHermitian.eigenvalues order
  simpa using
    A.H.eigenvalues₀_antitone
      (show
        (finCongr (Fintype.card_fin (n + 1)).symm i) ≤
          (finCongr (Fintype.card_fin (n + 1)).symm j)
        from h)

/-- Unitary implementing a relabeling of diagonal coordinates. -/
private def permU (p : Equiv.Perm (I n)) : G n :=
  ⟨p.permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
    simp⟩

private lemma permDiag (p : Equiv.Perm (I n)) (a : I n → ℝ) :
    rotate (permU p) (diag a) = diag (a ∘ p) := by
  ext1; ext i j
  change (p.permMatrix ℂ * Matrix.diagonal (fun l ↦ (a l : ℂ)) * (p.permMatrix ℂ)ᴴ) i j = _
  rw [Matrix.mul_apply, Finset.sum_eq_single (p i)]
  · by_cases h : i = j <;>
      simp [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
        Matrix.diagonal_apply, diag, HermitianMat.diagonal, h, eq_comm]
  · intro k _ hk
    simp [Matrix.mul_diagonal, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Ne.symm hk]
  · simp

/-- Eigenvector unitary reordered by a prescribed permutation. -/
private def eig (A : H n) (p : Equiv.Perm (I n)) : G n :=
  A.H.eigenvectorUnitary * permU p.symm

private lemma eig_frame (A : H n) (p : Equiv.Perm (I n)) :
    frame (eig A p) (A.H.eigenvalues ∘ p) = A := by
  rw [frame, eig, ← groupLaw, permDiag]
  have h : (A.H.eigenvalues ∘ p) ∘ p.symm = A.H.eigenvalues := by ext; simp
  rw [h]; ext1; exact A.H.spectral_theorem.symm

/-! ## B. Bounds on low-energy populations -/

/-- Indicator of the first $k+1$ order indices, with zero-based index $k$. -/
private def cut (j : Fin n) (i : I n) : ℝ :=
  if i.val ≤ j.val then 1 else 0

/-- Sum of entries through an inclusive prefix of an ordered list. -/
private def mass (r : I n → ℝ) (j : Fin n) :=
  ∑ i, cut j i * r i

private lemma cutSum (j : Fin n) : ∑ i, cut j i = (j.val + 1 : ℝ) := by
  change (∑ i : I n, if i ≤ j.castSucc then (1 : ℝ) else 0) = _; rw [← Finset.sum_filter]
  simp [show (univ.filter fun i : I n ↦ i ≤ j.castSucc) = Iic j.castSucc by ext; simp,
    Fin.card_Iic]

-- Subtract the population at the cut. Each term to its left has nonnegative excess,
-- and each term to its right has nonpositive excess. The constant terms cancel.
private lemma capped (r : I n → ℝ) (hr : Antitone r) (c : I n → ℝ) (j : Fin n)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) (hw : ∑ i, c i = ∑ i, cut j i) :
    ∑ i, c i * r i ≤ mass r j := by
  let a := r j.castSucc
  have h (i : I n) : c i * (r i - a) ≤ cut j i * (r i - a) := by
    by_cases hi : i ≤ j.castSucc
    · rw [show cut j i = 1 from ite_eq_left hi, one_mul]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hc i).2) (sub_nonneg.mpr (hr hi))]
    · rw [show cut j i = 0 from ite_eq_right hi, zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (hc i).1 (sub_nonpos.mpr (hr (le_of_not_ge hi)))
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ univ) ↦ h i)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw] at hh; unfold mass
  linarith

private lemma vals_frame (V : G n) (r : I n → ℝ) :
    ∃ p : Equiv.Perm (I n), (frame V r).H.eigenvalues ∘ p = r :=
  (frame V r).H.eigenvalues_eq_of_unitary_similarity_diagonal V.prop rfl

-- Apply the complex overlap expansion, then split the overlap matrix into permutations.
-- For each permutation the projector weights have the correct total and stay in [0,1].
private lemma fan_bound (R F : H n) (r : I n → ℝ) (hr : Antitone r) (j : Fin n)
    (pr pf : Equiv.Perm (I n)) (har : R.H.eigenvalues ∘ pr = r)
    (haf : F.H.eigenvalues ∘ pf = cut j) : inner ℝ R F ≤ mass r j := by
  let C := star R.H.eigenvectorUnitary * F.H.eigenvectorUnitary
  let P : Matrix (I n) (I n) ℝ := .of fun i l ↦ ‖C.val i l‖ ^ 2
  have hp : P ∈ doublyStochastic ℝ (I n) := by
    rw [mem_doublyStochastic_iff_sum]
    exact
      ⟨fun _ _ ↦ sq_nonneg _, Matrix.unitary_row_sum_norm_sq C.val C.prop.2,
        Matrix.unitary_col_sum_norm_sq C.val C.prop.1⟩
  obtain ⟨w, hw, hw1, hP⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hp
  have expand : inner ℝ R F = ∑ i, ∑ l, (R.H.eigenvalues i * F.H.eigenvalues l) * P i l :=
    HermitianMat.inner_eq_doubly_stochastic_sum ..
  have per (σ : Equiv.Perm (I n)) :
    (∑ i, R.H.eigenvalues i * F.H.eigenvalues (σ i)) ≤ mass r j := by
    let c := fun i ↦ F.H.eigenvalues (σ (pr i))
    have hc (i : I n) : c i = cut j (pf.symm (σ (pr i))) := by rw [← haf]; simp [c]
    have sumc : ∑ i, c i = ∑ i, cut j i := by
      simp_rw [hc]
      exact Equiv.sum_comp ((pr.trans σ).trans pf.symm) _
    rw [← Equiv.sum_comp pr]
    refine
      le_trans (le_of_eq ?_)
        (capped r hr c j (fun i ↦ by rw [hc]; unfold cut; split <;> norm_num) sumc)
    apply Finset.sum_congr rfl; intro i _; rw [mul_comm, ← congrFun har i]; rfl
  rw [expand, ← hP]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply
    le_trans _ (show ∑ σ, w σ * mass r j ≤ mass r j by rw [← Finset.sum_mul, hw1, one_mul])
  apply Finset.sum_le_sum; intro σ _; have hh := mul_le_mul_of_nonneg_left (per σ) (hw σ)
  rw [Finset.mul_sum] at hh; refine le_trans (le_of_eq ?_) hh; apply Finset.sum_congr rfl
  intro i _
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, mul_ite, eq_comm, mul_comm]

/-- Diagonal populations of a state expressed in the supplied frame. -/
private def pop (V : G n) (ρ : MState (I n)) (i : I n) :=
  ((ρ.uConj (star V)).m i i).re

private lemma pop_sum (V : G n) (ρ : MState (I n)) : ∑ i, pop V ρ i = 1 := by
  have h := (ρ.uConj (star V)).tr'; have he := congrArg Complex.re h
  simpa only [pop, Matrix.trace, Matrix.diag, Complex.re_sum, Complex.one_re] using he

private lemma frame_weight (V : G n) (e : I n → ℝ) (ρ : MState (I n)) :
    inner ℝ (frame V e) ρ.M = ∑ i, e i * pop V ρ i := by
  have inv : rotate V (ρ.uConj (star V)).M = ρ.M := by
    change rotate V (rotate (star V) ρ.M) = _; rw [groupLaw, Unitary.mul_star_self]
    simp [rotate]
  calc
    _ = inner ℝ (rotate V (diag e)) (rotate V (ρ.uConj (star V)).M) := by rw [inv]; rfl
    _ = inner ℝ (diag e) (ρ.uConj (star V)).M := HermitianMat.inner_conj_unitary ..
    _ = _ := by
      rw [HermitianMat.inner_eq_re_trace]
      change ((Matrix.diagonal (fun i ↦ (e i : ℂ)) * (ρ.uConj (star V)).m).trace).re = _
      simp [pop, Matrix.trace, Matrix.diagonal_mul, Complex.re_sum]

/-! ## C. Summation by parts and attaining rotations -/

/-- Difference between two consecutive energies. -/
private def gap (e : I n → ℝ) (j : Fin n) :=
  e j.succ - e j.castSucc

private lemma cut_diff (i j : Fin n) :
    cut j i.castSucc - cut j i.succ = if j = i then 1 else 0 := by
  unfold cut
  split_ifs <;> simp_all <;> omega

private lemma telescopes (e : I n → ℝ) (i : I n) :
    e i + (∑ j : Fin n, gap e j * cut j i) = e (Fin.last n) := by
  induction i using Fin.reverseInduction with
  | last => simp [cut, Fin.last, Nat.not_le.mpr (Fin.isLt _)]
  | cast i
    ih =>
    have hh : (∑ j, gap e j * cut j i.castSucc) - (∑ j, gap e j * cut j i.succ) = gap e i :=
      by
      rw [← Finset.sum_sub_distrib]
      simp only [← mul_sub, cut_diff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        mem_univ, ite_true]
    change _ - _ = e i.succ - e i.castSucc at hh; linarith

private lemma abel_gap (e r b : I n → ℝ) (h : ∑ i, b i = ∑ i, r i) :
    (∑ i, e i * b i) - (∑ i, e i * r i) = ∑ j, gap e j * (mass r j - mass b j) := by
  have eval (v : I n → ℝ) :
    (∑ i, e i * v i) + (∑ j, gap e j * mass v j) = e (Fin.last n) * (∑ i, v i) := by
    simp only [mass, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j i ↦ gap e j * (cut j i * v i)), ←
      Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    simp only [← mul_assoc, ← Finset.sum_mul, ← add_mul, telescopes]
  have hr := eval r; have hb := eval b; rw [h] at hb
  simp only [mul_sub, Finset.sum_sub_distrib]; linarith

/-- Energy expectation as a real Hilbert–Schmidt pairing. -/
private abbrev en (H₀ : H n) (ρ : MState (I n)) :=
  ρ.exp_val H₀

/-- Energy lost by the system under an endpoint rotation. -/
private def work (H₀ : H n) (ρ : MState (I n)) (V : G n) :=
  en H₀ ρ - en H₀ (ρ.uConj V)

/-- Energy difference from the anti-ordered spectral pairing. -/
private def excess (H₀ : H n) (ρ : MState (I n)) (r e : I n → ℝ) :=
  en H₀ ρ - ∑ i, e i * r i

/-- Largest possible prefix population minus its measured weight in an energy frame. -/
private def deficit (V : G n) (r : I n → ℝ) (σ : MState (I n)) (k : Fin n) :=
  mass r k - inner ℝ (frame V (cut k)) σ.M

private lemma certificate (H₀ : H n) (ρ : MState (I n)) (R V : G n) (r e : I n → ℝ)
    (hr : Antitone r) (hρ : frame R r = ρ.M) (hH : frame V e = H₀) (U : G n) :
    (∀ k, 0 ≤ deficit V r (ρ.uConj U) k) ∧
      en H₀ (ρ.uConj U) - (∑ i, e i * r i) = ∑ k, gap e k * deficit V r (ρ.uConj U) k := by
  let σ := ρ.uConj U
  have hR : frame (U * R) r = σ.M := by
    unfold frame; rw [← groupLaw]
    change rotate U (frame R r) = _; rw [hρ]; rfl
  obtain ⟨s, hs⟩ := vals_frame (U * R) r; rw [hR] at hs
  have sumr : ∑ i, r i = 1 := by
    rw [← hs]; simp only [Function.comp_apply, Equiv.sum_comp]
    rw [HermitianMat.sum_eigenvalues_eq_trace, σ.tr]
  constructor
  · intro k; obtain ⟨t, ht⟩ := vals_frame V (cut k); apply sub_nonneg.mpr
    rw [real_inner_comm]; exact fan_bound σ.M _ r hr k s t hs ht
  · have h := abel_gap e r (pop V σ) ((pop_sum V σ).trans sumr.symm)
    change inner ℝ σ.M H₀ - _ = _; rw [real_inner_comm, ← hH, frame_weight]; rw [h]
    apply Finset.sum_congr rfl; intro k _; rw [deficit, frame_weight]; rfl

private lemma reach (H₀ : H n) (ρ : MState (I n)) (R V : G n) (r e : I n → ℝ)
    (hρ : frame R r = ρ.M) (hH : frame V e = H₀) :
    (ρ.uConj (V * star R)).M = frame V r ∧ work H₀ ρ (V * star R) = excess H₀ ρ r e := by
  have hout : (ρ.uConj (V * star R)).M = frame V r := by
    change rotate (V * star R) ρ.M = _
    rw [← hρ]; exact cancel ..
  refine ⟨hout, ?_⟩; unfold work excess; congr 1; change inner ℝ _ H₀ = _
  rw [real_inner_comm, hout, ← hH, framed_ip]

private lemma maximum (H₀ : H n) (ρ : MState (I n)) (R V : G n) (r e : I n → ℝ)
    (hr : Antitone r) (he : Monotone e) (hρ : frame R r = ρ.M) (hH : frame V e = H₀) :
    IsGreatest (Set.range (work H₀ ρ)) (excess H₀ ρ r e) := by
  refine ⟨⟨V * star R, (reach H₀ ρ R V r e hρ hH).2⟩, ?_⟩; rintro _ ⟨U, rfl⟩
  have h := certificate H₀ ρ R V r e hr hρ hH U
  have nn : 0 ≤ ∑ i, gap e i * deficit V r (ρ.uConj U) i :=
    Finset.sum_nonneg (s := univ) fun k _ ↦
      mul_nonneg (show 0 ≤ gap e k from sub_nonneg.mpr (he (Fin.castSucc_le_succ k)))
        (h.1 k)
  change en H₀ ρ - en H₀ (ρ.uConj U) ≤ en H₀ ρ - ∑ i, e i * r i; linarith [h.2]

private lemma passive (H₀ : H n) (ρ : MState (I n)) (R V : G n) (r e : I n → ℝ)
    (hr : Antitone r) (he : Monotone e) (hρ : frame R r = ρ.M) (hH : frame V e = H₀) :
    excess H₀ ρ r e = 0 ↔ ∀ k : Fin n, e k.castSucc < e k.succ → deficit V r ρ k = 0 := by
  have hid : ρ.uConj (1 : G n) = ρ := by
    ext1
    change ρ.M.conj (1 : Matrix (I n) (I n) ℂ) = ρ.M; simp
  have h := certificate H₀ ρ R V r e hr hρ hH 1; rw [hid] at h
  change en H₀ ρ - _ = 0 ↔ _
  rw [h.2,
    Finset.sum_eq_zero_iff_of_nonneg
      (fun k (_ : k ∈ univ) ↦
        mul_nonneg (show 0 ≤ gap e k from sub_nonneg.mpr (he (Fin.castSucc_le_succ k)))
          (h.1 k))]
  constructor
  · intro hz k hk
    exact (mul_eq_zero.mp (hz k (mem_univ k))).resolve_left (sub_pos.mpr hk).ne'
  · intro hz k _; by_cases hh : e k.castSucc < e k.succ
    · rw [hz k hh, mul_zero]
    · have eq : e k.succ = e k.castSucc :=
        le_antisymm (le_of_not_gt hh) (he (Fin.castSucc_le_succ k))
      rw [gap, eq, sub_self, zero_mul]

/-- Energy list obtained by reversing the decreasing spectral order. -/
private def asc (H₀ : H n) (i : I n) :=
  spectrum H₀ i.rev

private lemma asc_mono (H₀ : H n) : Monotone (asc H₀) := fun _ _ h ↦
  decreasing H₀ (Fin.rev_le_rev.mpr h)

private lemma energyBasis (H₀ : H n) :
    frame (eig H₀ (Fin.revPerm.trans (order n))) (asc H₀) = H₀ :=
  eig_frame ..

private lemma stateBasis (ρ : MState (I n)) :
    frame (eig ρ.M (order n)) (spectrum ρ.M) = ρ.M :=
  eig_frame ..


/-! ## D. Endpoint work, its maximum and passivity -/

/-- **Energy expectation.** The energy of a density matrix $\rho$ for the Hamiltonian $H$ is
$\operatorname{Tr}(H\rho)$, a real number. The energies of individual levels may be negative.

Source: A. E. Allahverdyan, R. Balian and Th. M. Nieuwenhuizen, *Maximal work extraction from
finite quantum systems*, Europhysics Letters 67 (2004), no. 4, 565–571,
[DOI](https://doi.org/10.1209/epl/i2004-10101-2), read in
[arXiv:cond-mat/0401574v1, (2), p. 1](https://arxiv.org/pdf/cond-mat/0401574v1#page=1). -/
abbrev energy (K : HermitianMat (Fin (n + 1)) ℂ) (ρ : MState (Fin (n + 1))) : ℝ := ρ.exp_val K

/-- **Extracted work of a cyclic process, in the endpoint model.** The Hamiltonian $H$ is the
same before and after the drive. For a unitary $U$, extracted work is the initial energy minus
the final energy of $U\rho U^*$. A positive value means that energy has left the system.

Source: A. E. Allahverdyan, R. Balian and Th. M. Nieuwenhuizen, *Maximal work extraction from
finite quantum systems*, Europhysics Letters 67 (2004), no. 4, 565–571,
[DOI](https://doi.org/10.1209/epl/i2004-10101-2), read in
[arXiv:cond-mat/0401574v1, (2), p. 1](https://arxiv.org/pdf/cond-mat/0401574v1#page=1). -/
def extractedWork (K : HermitianMat (Fin (n + 1)) ℂ) (ρ : MState (Fin (n + 1)))
    (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) : ℝ := energy K ρ - energy K (ρ.uConj U)

/-- **Density or Hamiltonian in a specified eigenframe.** For a list $s$ and a unitary $V$,
form $V\operatorname{diag}(s)V^*$. The columns of $V$ are eigenvectors paired with the entries;
choosing a different orthonormal frame inside a tied eigenspace is allowed.

Source: A. E. Allahverdyan, R. Balian and Th. M. Nieuwenhuizen, *Maximal work extraction from
finite quantum systems*, Europhysics Letters 67 (2004), no. 4, 565–571,
[DOI](https://doi.org/10.1209/epl/i2004-10101-2), read in
[arXiv:cond-mat/0401574v1, (5)–(7), p. 2](https://arxiv.org/pdf/cond-mat/0401574v1#page=2). -/
def inFrame (V : Matrix.unitaryGroup (Fin (n + 1)) ℂ) (s : Fin (n + 1) → ℝ) :
    HermitianMat (Fin (n + 1)) ℂ := (HermitianMat.diagonal ℂ s).conj V.val

/-- **Spectral ergotropy.** Subtract the energy obtained by assigning the decreasing populations
$r_j$ of $\rho$ to the increasing energies $\varepsilon_j$ of $H$ from the actual initial energy.
Both lists count multiplicities. The resulting number is the greatest extractable work.

Source: A. E. Allahverdyan, R. Balian and Th. M. Nieuwenhuizen, *Maximal work extraction from
finite quantum systems*, Europhysics Letters 67 (2004), no. 4, 565–571,
[DOI](https://doi.org/10.1209/epl/i2004-10101-2), read in
[arXiv:cond-mat/0401574v1, (5)–(9), p. 2](https://arxiv.org/pdf/cond-mat/0401574v1#page=2). -/
def ergotropy (K : HermitianMat (Fin (n + 1)) ℂ) (ρ : MState (Fin (n + 1))) : ℝ :=
  energy K ρ - ∑ j : Fin (Fintype.card (Fin (n + 1))),
    ρ.M.H.eigenvalues₀ j * K.H.eigenvalues₀ j.rev

/-- **Population missing below an energy cut.** Let $r$ list the initial populations in
decreasing order and $V$ be a frame of energy eigenvectors in increasing energy order. For a
final state $\sigma$ and a zero-based cut $k$, subtract the Born weight on the first $k+1$
columns of $V$ from the sum of the largest $k+1$ initial populations. The projector is
$V\operatorname{diag}(1_{i\le k})V^*$, so its weight is defined also for coherent states.

Source: A. E. Allahverdyan, R. Balian and Th. M. Nieuwenhuizen, *Maximal work extraction from
finite quantum systems*, Europhysics Letters 67 (2004), no. 4, 565–571,
[DOI](https://doi.org/10.1209/epl/i2004-10101-2), read in
[arXiv:cond-mat/0401574v1, (11)–(12), p. 3](https://arxiv.org/pdf/cond-mat/0401574v1#page=3).
The deficit for an arbitrary final state and a chosen energy frame is defined here. -/
def prefixDeficit (V : Matrix.unitaryGroup (Fin (n + 1)) ℂ) (r : Fin (n + 1) → ℝ)
    (σ : MState (Fin (n + 1))) (k : Fin n) : ℝ :=
  (∑ i : Fin (n + 1), (if i.val ≤ k.val then (1 : ℝ) else 0) * r i) -
    inner ℝ (inFrame V (fun i ↦ if i.val ≤ k.val then 1 else 0)) σ.M

private lemma value_eq (K : H n) (ρ : MState (I n)) :
    ergotropy K ρ = excess K ρ (spectrum ρ.M) (asc K) := by
  unfold ergotropy excess; congr 1
  let c := finCongr (Fintype.card_fin (n+1)).symm
  rw [← Equiv.sum_comp c]; apply Finset.sum_congr rfl; intro j _
  simp only [spectrum, asc, Matrix.IsHermitian.eigenvalues, order, Equiv.trans_apply,
    Equiv.symm_apply_apply, c]; rw [mul_comm]; congr 2; apply Fin.ext; simp [Fin.rev]

/-- **An optimal unitary for any ordered eigenframes.** Suppose $R$ diagonalizes the input
state with decreasing populations $r$, and $V$ diagonalizes $H$ with increasing energies $e$.
Then $VR^*$ attains the greatest work $\operatorname{Tr}(H\rho)-\sum_i e_i r_i$, and its final
state is exactly $V\operatorname{diag}(r)V^*$. No choice of vectors within a tied block is
privileged. In particular this is not a uniqueness result for the optimal state or unitary.

Source: A. E. Allahverdyan, R. Balian and Th. M. Nieuwenhuizen, *Maximal work extraction from
finite quantum systems*, Europhysics Letters 67 (2004), no. 4, 565–571,
[DOI](https://doi.org/10.1209/epl/i2004-10101-2), read in
[arXiv:cond-mat/0401574v1, (5)–(9), p. 2](https://arxiv.org/pdf/cond-mat/0401574v1#page=2). -/
theorem ordered_alignment (K : HermitianMat (Fin (n + 1)) ℂ) (ρ : MState (Fin (n + 1)))
    (R V : Matrix.unitaryGroup (Fin (n + 1)) ℂ) (r e : Fin (n + 1) → ℝ) (hr : Antitone r)
    (he : Monotone e) (hρ : inFrame R r = ρ.M) (hK : inFrame V e = K) :
    IsGreatest (Set.range (extractedWork K ρ)) (energy K ρ - ∑ i, e i * r i) ∧
    (ρ.uConj (V * star R)).M = inFrame V r ∧
    extractedWork K ρ (V * star R) = energy K ρ - ∑ i, e i * r i := by
  exact ⟨maximum K ρ R V r e hr he hρ hK, reach K ρ R V r e hρ hK⟩

/-- **Greatest extractable work in finite dimension.** For every complex density matrix and
Hermitian Hamiltonian on a nonempty finite system, the ergotropy is the greatest initial-minus-final
energy over all endpoint unitaries. It is a maximum, not only a supremum. No simple-spectrum or
positive-energy assumption is needed. The drive itself is not a time-dependent object here.

Source: A. E. Allahverdyan, R. Balian and Th. M. Nieuwenhuizen, *Maximal work extraction from
finite quantum systems*, Europhysics Letters 67 (2004), no. 4, 565–571,
[DOI](https://doi.org/10.1209/epl/i2004-10101-2), read in
[arXiv:cond-mat/0401574v1, (5)–(9), p. 2](https://arxiv.org/pdf/cond-mat/0401574v1#page=2). -/
theorem maximal_work (K : HermitianMat (Fin (n + 1)) ℂ) (ρ : MState (Fin (n + 1))) :
    IsGreatest (Set.range (extractedWork K ρ)) (ergotropy K ρ) := by
  rw [value_eq]; exact maximum K ρ _ _ _ _ (decreasing ρ.M) (asc_mono K) (stateBasis ρ)
    (energyBasis K)

/-- **Energy-gap certificate for any final state on the unitary orbit.** For each endpoint
$U$, the energy of $\sigma=U\rho U^*$ above the passive minimum is the sum over consecutive
energy gaps $e_{k+1}-e_k$ of that gap times the low-energy population deficit of $\sigma$.
Each deficit is nonnegative, including at cuts inside a degenerate energy level. In particular
a zero gap contributes zero regardless of its deficit.

Source: A. E. Allahverdyan, R. Balian and Th. M. Nieuwenhuizen, *Maximal work extraction from
finite quantum systems*, Europhysics Letters 67 (2004), no. 4, 565–571,
[DOI](https://doi.org/10.1209/epl/i2004-10101-2), read in
[arXiv:cond-mat/0401574v1, (11)–(12), p. 3](https://arxiv.org/pdf/cond-mat/0401574v1#page=3).
ABN's (12) compares ordered spectra at equal initial energy. The identity for an arbitrary
endpoint and the individual nonnegative deficits are proved here. -/
theorem deficit_certificate (K : HermitianMat (Fin (n + 1)) ℂ) (ρ : MState (Fin (n + 1)))
    (R V : Matrix.unitaryGroup (Fin (n + 1)) ℂ) (r e : Fin (n + 1) → ℝ) (hr : Antitone r)
    (he : Monotone e) (hρ : inFrame R r = ρ.M) (hK : inFrame V e = K)
    (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    let σ := ρ.uConj U
    (∀ k, 0 ≤ prefixDeficit V r σ k) ∧
      (∀ k : Fin n, 0 ≤ e k.succ - e k.castSucc) ∧
      energy K σ - (∑ i, e i * r i) =
        ∑ k : Fin n, (e k.succ - e k.castSucc) * prefixDeficit V r σ k := by
  obtain ⟨hh, eqn⟩ := certificate K ρ R V r e hr hρ hK U
  exact ⟨hh, fun k ↦ sub_nonneg.mpr (he (Fin.castSucc_le_succ k)), eqn⟩

/-- **Zero ergotropy exactly at saturated strict energy gaps.** A state is passive if every
unitary extracts at most zero work. Equivalently, its ergotropy is zero. For any ordered
energy frame, this occurs precisely when, at every **strict** gap, the total probability in the
lower levels equals the sum of the largest populations filling those levels. No equality is
required at a cut inside a tied energy block.

Source: A. E. Allahverdyan, R. Balian and Th. M. Nieuwenhuizen, *Maximal work extraction from
finite quantum systems*, Europhysics Letters 67 (2004), no. 4, 565–571,
[DOI](https://doi.org/10.1209/epl/i2004-10101-2), read in
[arXiv:cond-mat/0401574v1, (11)–(12), p. 3](https://arxiv.org/pdf/cond-mat/0401574v1#page=3).
ABN describe the passive arrangement in (6)–(7), p. 2, and note that degeneracies can give
nonunique final states. The strict-gap equivalence for arbitrary ordered eigenframes is proved here.
-/
theorem passivity_iff (K : HermitianMat (Fin (n + 1)) ℂ) (ρ : MState (Fin (n + 1)))
    (R V : Matrix.unitaryGroup (Fin (n + 1)) ℂ) (r e : Fin (n + 1) → ℝ) (hr : Antitone r)
    (he : Monotone e) (hρ : inFrame R r = ρ.M) (hK : inFrame V e = K) :
    ((∀ U, extractedWork K ρ U ≤ 0) ↔ ergotropy K ρ = 0) ∧
    (ergotropy K ρ = 0 ↔ ∀ k : Fin n, e k.castSucc < e k.succ → prefixDeficit V r ρ k = 0) := by
  have h := maximal_work K ρ
  have hval := h.unique (ordered_alignment K ρ R V r e hr he hρ hK).1
  have hz : extractedWork K ρ 1 = 0 := by
    have hid : ρ.uConj 1 = ρ := by ext1; exact HermitianMat.conj_one _
    rw [extractedWork, hid, sub_self]
  refine ⟨⟨fun hall ↦ ?_, fun heq U ↦ (h.2 (Set.mem_range_self U)).trans_eq heq⟩, ?_⟩
  · obtain ⟨U, hU⟩ := h.1
    exact le_antisymm (hU ▸ hall U) (hz ▸ h.2 (Set.mem_range_self (1 : G n)))
  · rw [hval]; exact passive K ρ R V r e hr he hρ hK

end FiniteErgotropy
