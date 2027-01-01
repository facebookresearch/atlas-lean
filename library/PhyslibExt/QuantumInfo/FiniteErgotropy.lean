/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Operators.Unitary
public import QuantumInfo.ForMathlib.HermitianMat.Inner
import Mathlib.LinearAlgebra.Matrix.Permutation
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

private lemma unframe (V : G n) (e : I n → ℝ) : rotate (star V) (frame V e) = diag e := by
  rw [frame, groupLaw, Unitary.star_mul_self]
  exact HermitianMat.conj_one _

private lemma frame_weight (V : G n) (e : I n → ℝ) (A : H n) :
    inner ℝ (frame V e) A = ∑ i, e i * ((rotate (star V) A).mat i i).re := by
  rw [← HermitianMat.inner_conj_unitary _ _ (star V)]
  change inner ℝ (rotate (star V) (frame V e)) (rotate (star V) A) = _
  rw [unframe, HermitianMat.inner_eq_re_trace]
  change ((Matrix.diagonal (fun i ↦ (e i : ℂ)) * (rotate (star V) A).mat).trace).re = _
  simp [Matrix.trace, Matrix.diagonal_mul, Complex.re_sum]

private lemma framed_ip (V : G n) (a b : I n → ℝ) :
    inner ℝ (frame V a) (frame V b) = ∑ j, a j * b j := by
  rw [frame_weight, unframe]
  simp [diag, HermitianMat.diagonal]

private lemma frame_sum (V : G n) (a : I n → ℝ) :
    ∑ i, ((frame V a).mat i i).re = ∑ i, a i := by
  rw [← Complex.re_sum]
  change (frame V a).trace = _
  rw [frame, rotate, HermitianMat.trace_conj_unitary, diag, HermitianMat.trace_diagonal]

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
  ⟨p.permMatrix ℂ, p.permMatrix_mem_unitaryGroup⟩

private lemma permDiag (p : Equiv.Perm (I n)) (a : I n → ℝ) :
    rotate (permU p) (diag a) = diag (a ∘ p) := by
  ext1
  change p.permMatrix ℂ * Matrix.diagonal (fun l ↦ (a l : ℂ)) * (p.permMatrix ℂ)ᴴ = _
  rw [Matrix.conjTranspose_permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  exact Matrix.submatrix_diagonal_equiv (fun l ↦ (a l : ℂ)) p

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

-- In the state eigenbasis the cut projector has diagonal weights in [0,1]
-- whose sum is its trace, unchanged by the change of basis.
private lemma fan_bound (W V : G n) (r : I n → ℝ) (hr : Antitone r) (j : Fin n) :
    inner ℝ (frame W r) (frame V (cut j)) ≤ mass r j := by
  let U := star W * V
  have hc (i : I n) : 0 ≤ cut j i ∧ cut j i ≤ 1 := by unfold cut; split <;> simp
  have h₀ : 0 ≤ frame U (cut j) :=
    HermitianMat.conj_nonneg U.val (HermitianMat.diagonal_nonneg.mpr fun i ↦ (hc i).1)
  have h₁ : frame U (cut j) ≤ 1 := by
    rw [frame, rotate, ← HermitianMat.conj_one_unitary U]
    apply HermitianMat.conj_mono
    rw [diag, ← HermitianMat.diagonal_one, HermitianMat.diagonal_le_diagonal]
    exact fun i ↦ (hc i).2
  rw [frame_weight, frame, groupLaw]
  simp_rw [mul_comm (r _)]
  refine capped r hr (fun i ↦ ((frame U (cut j)).mat i i).re) j (fun i ↦ ⟨?_, ?_⟩)
    (frame_sum U (cut j))
  · exact (Complex.nonneg_iff.mp (HermitianMat.zero_le_iff.mp h₀).diag_nonneg).1
  · simpa only [HermitianMat.mat_sub, HermitianMat.mat_one, Matrix.sub_apply,
      Matrix.one_apply_eq, Complex.sub_re, Complex.one_re, sub_nonneg] using
      (Complex.nonneg_iff.mp ((HermitianMat.le_iff.mp h₁).diag_nonneg (i := i))).1

/-- Diagonal populations of a state expressed in the supplied frame. -/
private def pop (V : G n) (ρ : MState (I n)) (i : I n) :=
  ((ρ.uConj (star V)).m i i).re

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
  constructor
  · intro k; apply sub_nonneg.mpr
    rw [real_inner_comm, ← hR]
    exact fan_bound (U * R) V r hr k
  · change inner ℝ σ.M H₀ - _ = _
    rw [real_inner_comm, ← hH]
    simp only [deficit, frame_weight]
    refine abel_gap e r (pop V σ) ?_
    change ∑ i, ((rotate (star V) σ.M).mat i i).re = _
    rw [← hR, frame, groupLaw]
    exact frame_sum ..

private lemma reach (H₀ : H n) (ρ : MState (I n)) (R V : G n) (r e : I n → ℝ)
    (hρ : frame R r = ρ.M) (hH : frame V e = H₀) :
    (ρ.uConj (V * star R)).M = frame V r ∧ work H₀ ρ (V * star R) = excess H₀ ρ r e := by
  have hout : (ρ.uConj (V * star R)).M = frame V r := by
    change rotate (V * star R) ρ.M = _
    rw [← hρ, ← groupLaw, unframe]; rfl
  refine ⟨hout, ?_⟩; unfold work excess; congr 1; change inner ℝ _ H₀ = _
  rw [real_inner_comm, hout, ← hH, framed_ip]

private lemma gap_mul_nonneg {e : I n → ℝ} {d : Fin n → ℝ} (he : Monotone e)
    (hd : ∀ k, 0 ≤ d k) (k : Fin n) : 0 ≤ gap e k * d k :=
  mul_nonneg (sub_nonneg.mpr (he (Fin.castSucc_le_succ k))) (hd k)

private lemma maximum (H₀ : H n) (ρ : MState (I n)) (R V : G n) (r e : I n → ℝ)
    (hr : Antitone r) (he : Monotone e) (hρ : frame R r = ρ.M) (hH : frame V e = H₀) :
    IsGreatest (Set.range (work H₀ ρ)) (excess H₀ ρ r e) := by
  refine ⟨⟨V * star R, (reach H₀ ρ R V r e hρ hH).2⟩, ?_⟩; rintro _ ⟨U, rfl⟩
  have h := certificate H₀ ρ R V r e hr hρ hH U
  apply sub_le_sub_left
  rw [← sub_nonneg, h.2]
  exact Finset.sum_nonneg fun k _ ↦ gap_mul_nonneg he h.1 k

private lemma passive (H₀ : H n) (ρ : MState (I n)) (R V : G n) (r e : I n → ℝ)
    (hr : Antitone r) (he : Monotone e) (hρ : frame R r = ρ.M) (hH : frame V e = H₀) :
    excess H₀ ρ r e = 0 ↔ ∀ k : Fin n, e k.castSucc < e k.succ → deficit V r ρ k = 0 := by
  have hid : ρ.uConj 1 = ρ := by ext1; exact HermitianMat.conj_one _
  have h := certificate H₀ ρ R V r e hr hρ hH 1; rw [hid] at h
  change en H₀ ρ - _ = 0 ↔ _
  rw [h.2, Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ gap_mul_nonneg he h.1 k)]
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
