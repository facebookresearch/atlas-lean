/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import QuantumInfo.States.Pure.Qubit
public import QuantumInfo.Operators.Unitary
public import QuantumInfo.States.Mixed.TraceDistance

/-!
# Negativity created by coherently measuring one qubit

## i. Overview

The measurement copies Alice's basis label into a qubit pointer without discarding Bob.
The partial transpose is taken on the pointer alone. In measurement coordinates its
trace norm is the sum of the trace norms of the four Bob blocks. The single off-diagonal
block controls both the created negativity and the disturbance. Reflecting the phase of the
second outcome bounds the disturbance by the distance to any state diagonal in this basis.
Compactness then gives a common minimizer.

## ii. Key results

- `premeasurement`, `apparatusNegativity`, `dephased`: the coherent measurement of Alice's
  qubit, the negativity it creates across the cut $AB:M$, and the dephased state.
- `basis_identity`: in every basis, the created negativity equals the trace distance from the
  input to its dephasing, and both equal the trace norm of the off-diagonal Bob block.
- `common_minimum`: some basis minimizes both at once, and the common value is the least
  trace distance from the input to a state classical on Alice.

## iii. Table of contents

- A. The apparatus cut
- B. The three distances

## iv. References

- T. Nakano, M. Piani and G. Adesso, *Negativity of quantumness and its interpretations*,
  Phys. Rev. A 88 (2013), 012117, read in arXiv:1211.4022v2.
-/

noncomputable section
open Matrix Set
open scoped Matrix ComplexOrder MatrixOrder Kronecker
namespace PhyslibExt.QuantumInfo.PremeasurementNegativity

variable {B : Type} [Fintype B] [DecidableEq B]

/-! ## A. The apparatus cut -/

/-- Square complex matrices on a finite register. -/
private abbrev Mat (a : Type) := Matrix a a ℂ
/-- Joint input register, with Alice first. -/
private abbrev AB (b : Type) := Qubit × b
/-- Pointer appended to the joint input. -/
private abbrev ABM (b : Type) := AB b × Qubit
/-- Change from measurement coordinates to the original joint basis. -/
private abbrev localU (u : unitaryGroup Qubit ℂ) := Matrix.unitary_kron u (1 : unitaryGroup B ℂ)
/-- One Bob block, with Alice row and column fixed. -/
private abbrev blk (r : Mat (AB B)) (i j : Qubit) := r.submatrix (Prod.mk i) (Prod.mk j)
/-- Copying a computational label leaves both its original register and Bob untouched. -/
private def copyM : Matrix (ABM B) (AB B) ℂ := of fun x j ↦ if x = (j, j.1) then 1 else 0
private lemma copy_iso : (copyM (B := B))ᴴ * (copyM (B := B)) = 1 := by
  ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (i, i.1)]
  · by_cases h : i = j
    · subst j; simp [copyM, conjTranspose_apply]
    · simp [copyM, conjTranspose_apply, h]
  · intro x _ h; simp [copyM, conjTranspose_apply, h]
  · simp
/-- The lifted state in computational measurement coordinates. -/
private def copied (r : MState (AB B)) : MState (ABM B) where
  M := r.M.conj copyM
  nonneg := HermitianMat.conj_nonneg _ r.nonneg
  tr := by
    rw [HermitianMat.trace_eq_re_trace]
    change ((copyM (B := B)) * r.m * (copyM (B := B))ᴴ).trace.re = 1
    rw [trace_mul_cycle, copy_iso, Matrix.one_mul, r.tr', Complex.one_re]
private lemma copied_entry (r : MState (AB B)) (x y : ABM B) : (copied r).m x y=
    if x.2 = x.1.1 ∧ y.2 = y.1.1 then r.m x.1 y.1 else 0 := by
  change ((copyM (B := B)) * r.m * (copyM (B := B))ᴴ) x y = _
  rcases x with ⟨x, a⟩
  rcases y with ⟨y, b⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, copyM, of_apply, Prod.mk.injEq, apply_ite,
    star_one, star_zero, mul_one, mul_zero, ite_mul, one_mul, zero_mul, ite_and,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  split_ifs <;> simp_all
/-- Transpose just the pointer, not Bob or Alice. -/
private abbrev pt {a : Type} (X : Mat (a × Qubit)) : Mat (a × Qubit) :=
  of fun i j ↦ X (i.1, j.2) (j.1, i.2)
/-- Matrix that changes the enumeration of an orthonormal basis. -/
private def perm {a b : Type} [DecidableEq b] (e : a ≃ b) : Matrix a b ℂ :=
  of fun i j ↦ if e i = j then 1 else 0
private lemma perm_iso {a b : Type} [Fintype a] [DecidableEq b] (e : a ≃ b) :
    (perm e)ᴴ * perm e = 1 := by
  let _ : Fintype b := Fintype.ofEquiv a e
  ext i j
  rw [Matrix.mul_apply, ← e.symm.sum_comp]
  simp [perm, conjTranspose_apply, apply_ite, Matrix.one_apply, eq_comm]
private lemma perm_norm {a b : Type} [Fintype a] [Fintype b]
    (e f : a ≃ b) (X : Mat b) : (X.submatrix e f).traceNorm = X.traceNorm := by
  classical
  have eq : X.submatrix e f = perm e * X * (perm f)ᴴ := by
    ext i j; simp [Matrix.mul_apply, perm, conjTranspose_apply, apply_ite, ite_mul]
  have hf : (perm f).Isometry := perm_iso f
  have he : (perm e).Isometry := perm_iso e
  rw [eq, Matrix.traceNorm_isometry_right hf, Matrix.traceNorm_isometry_left he]
private lemma block_pos {a b : Type} [Finite a] [Finite b] [DecidableEq b]
    (X : b → Mat a) (hp : ∀ j, (X j).PosSemidef) : (blockDiagonal X).PosSemidef := by
  classical
  let _ := Fintype.ofFinite a
  let _ := Fintype.ofFinite b
  let F j := CFC.sqrt (X j)
  have sq (j) : (F j)ᴴ * F j = X j := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (X j))).1.eq]
    exact CFC.sqrt_mul_sqrt_self _ (hp j).nonneg
  have de : (blockDiagonal F)ᴴ * blockDiagonal F = blockDiagonal X := by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    congr 1; funext j; exact sq j
  rw [← de]; exact posSemidef_conjTranspose_mul_self _
private lemma block_norm {a b : Type} [Fintype a] [Fintype b] [DecidableEq b]
    (X : b → Mat a) : (blockDiagonal X).traceNorm = ∑ j, (X j).traceNorm := by
  classical
  let G j := (X j)ᴴ * X j
  let F j := CFC.sqrt (G j)
  have nn j : (F j).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have square : blockDiagonal F * blockDiagonal F = blockDiagonal G := by
    rw [← blockDiagonal_mul]
    congr 1; funext j
    exact CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self _).nonneg
  unfold Matrix.traceNorm
  rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  change (CFC.sqrt (blockDiagonal G)).trace.re = _
  rw [← square, CFC.sqrt_mul_self _ (block_pos F nn).nonneg, trace_blockDiagonal, Complex.re_sum]
  rfl
/-- Permuting output sectors gives one block per ordered pair of outcome labels. -/
private def sector : ABM B ≃ B × (Qubit × Qubit) :=
  ⟨fun x ↦ (x.1.2, x.1.1, x.2), fun y ↦ ((y.2.1, y.1), y.2.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
private lemma pt_norm (r : MState (AB B)) : (pt (copied r).m).traceNorm =
    ∑ i : Qubit, ∑ j : Qubit, (blk r.m i j).traceNorm := by
  let X (k : Qubit × Qubit) := blk r.m k.1 k.2
  let f : ABM B ≃ B × (Qubit × Qubit) :=
    sector.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm ..))
  have eq : pt (copied r).m = (blockDiagonal X).submatrix sector f := by
    ext ⟨⟨i, a⟩, m⟩ ⟨⟨j, b⟩, l⟩
    rw [submatrix_apply, blockDiagonal_apply]
    change (copied r).m ((i, a), l) ((j, b), m) =
      (if (i, m) = (l, j) then r.m (i, a) (m, b) else 0)
    rw [copied_entry]; by_cases h : i = l <;> by_cases k : m = j <;> simp [h, k, eq_comm]
  rw [eq, perm_norm, block_norm, Fintype.sum_prod_type]
private lemma tr_diag (r : MState (AB B)) :
    (blk r.m 0 0).trace.re + (blk r.m 1 1).trace.re = 1 := by
  have e := congrArg Complex.re r.tr'; change (∑ x : AB B, r.m x x).re = 1 at e
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Complex.add_re] at e; exact e
private lemma blk_star (r : MState (AB B)) (i j : Qubit) : blk r.m j i = (blk r.m i j)ᴴ := by
  ext a b; exact (congrFun₂ r.Hermitian.eq (j, a) (i, b)).symm
private lemma pt_value (r : MState (AB B)) :
    ((pt (copied r).m).traceNorm - 1) / 2 = (blk r.m 0 1).traceNorm := by
  have h (i : Qubit) : (blk r.m i i).traceNorm = (blk r.m i i).trace.re := by
    have e := (r.psd.submatrix (Prod.mk i)).traceNorm_eq_trace
    change ((blk r.m i i).traceNorm : ℂ) = (blk r.m i i).trace at e
    have ee := congrArg Complex.re e
    simpa only [Complex.ofReal_re] using ee
  rw [pt_norm, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, h, h, blk_star r 1 0,
    Matrix.traceNorm_conjTranspose]
  linarith [tr_diag r]

private lemma conj_entry {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (u : unitaryGroup a ℂ) (X : Mat (a × b)) (i j : a) (k l : b) :
    ((unitary_kron u (1 : unitaryGroup b ℂ)).val * X * (unitary_kron u (1 : unitaryGroup b ℂ)).valᴴ)
      (i, k) (j, l) =
      ∑ y, (∑ x, u.val i x * X (x, k) (y, l)) * star (u.val j y) := by
  change ((u.val ⊗ₖ (1 : Mat b)) * X * (u.val ⊗ₖ (1 : Mat b))ᴴ) (i, k) (j, l) = _
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, kronecker_apply,
    Matrix.one_apply, mul_one, mul_zero, ite_mul, zero_mul, apply_ite, star_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
/-- The state in measurement-basis coordinates (Bob's coordinates do not change). -/
private abbrev coords (ρ : MState (AB B)) (u : unitaryGroup Qubit ℂ) := ρ.uConj (star (localU u))
private lemma unrotate (ρ : MState (AB B)) (u : unitaryGroup Qubit ℂ) :
    ρ.m = (localU u).val * (coords ρ u).m * (localU u).valᴴ := by
  let U := localU (B := B) u; change ρ.m = U.val * (U.valᴴ * ρ.m * U.valᴴᴴ) * U.valᴴ
  have rightU : U.val * U.valᴴ = 1 := mem_unitaryGroup_iff.mp U.2
  rw [conjTranspose_conjTranspose, ← Matrix.mul_assoc U.val (U.valᴴ * ρ.m),
    ← Matrix.mul_assoc U.val U.valᴴ, rightU, Matrix.one_mul, Matrix.mul_assoc ρ.m, rightU,
    Matrix.mul_one]
/-- **Coherent measurement of a qubit.** The columns $b_i$ of the supplied unitary specify
Alice's basis. Apply the isometry $b_i\otimes x\mapsto b_i\otimes x\otimes|i\rangle$:
keep Alice and Bob and append a qubit pointer.

Source: T. Nakano, M. Piani and G. Adesso, *Negativity of quantumness and its interpretations*,
Phys. Rev. A 88 (2013), 012117, [DOI](https://doi.org/10.1103/PhysRevA.88.012117), read in
[arXiv:1211.4022v2, Definitions III.4–5, p. 4](https://arxiv.org/pdf/1211.4022v2#page=4)
and [proof of Theorem IV.5, p. 7](https://arxiv.org/pdf/1211.4022v2#page=7). -/
public def premeasurement (ρ : MState (Qubit × B)) (u : unitaryGroup Qubit ℂ) :
    MState ((Qubit × B) × Qubit) := (copied (coords ρ u)).uConj (unitary_kron (localU u) 1)
/-- **Apparatus negativity.** The entanglement created across the cut $AB:M$ is half the
trace norm of the pointer partial transpose minus one half. Neither Alice nor Bob is
traced out in this definition.

Source: Nakano, Piani and Adesso, Phys. Rev. A 88 (2013), 012117,
[DOI](https://doi.org/10.1103/PhysRevA.88.012117), read in
[arXiv:1211.4022v2, Definition IV.1, p. 5](https://arxiv.org/pdf/1211.4022v2#page=5) and
[Theorem IV.5, p. 7](https://arxiv.org/pdf/1211.4022v2#page=7). They credit the negativity
to G. Vidal and R. F. Werner [33]. -/
public def apparatusNegativity (ρ : MState (Qubit × B)) (u : unitaryGroup Qubit ℂ) : ℝ :=
  ((of fun i j : (Qubit × B) × Qubit ↦ (premeasurement ρ u).m (i.1, j.2) (j.1,
    i.2)).traceNorm - 1) / 2
/-- **Dephasing in Alice's basis.** Discard the pointer after coherent measurement. This
removes off-diagonal blocks of Alice's basis without measuring Bob.

Source: Nakano, Piani and Adesso, Phys. Rev. A 88 (2013), 012117,
[DOI](https://doi.org/10.1103/PhysRevA.88.012117), read in
[arXiv:1211.4022v2, Theorem V.4, (18), pp. 8–9](https://arxiv.org/pdf/1211.4022v2#page=8). -/
@[expose] public def dephased (ρ : MState (Qubit × B)) (u : unitaryGroup Qubit ℂ) :=
  (premeasurement ρ u).traceRight
private lemma pt_cov {a : Type} [Fintype a] [DecidableEq a]
    (U : unitaryGroup a ℂ) (X : Mat (a × Qubit)) :
    pt ((unitary_kron U (1 : unitaryGroup Qubit ℂ)).val * X *
      (unitary_kron U (1 : unitaryGroup Qubit ℂ)).valᴴ)=
    (unitary_kron U (1 : unitaryGroup Qubit ℂ)).val * pt X *
      (unitary_kron U (1 : unitaryGroup Qubit ℂ)).valᴴ := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp only [pt, of_apply, conj_entry]
private lemma norm_conj {a : Type} [Fintype a] [DecidableEq a] (U : unitaryGroup a ℂ) (X : Mat a) :
    (U.val * X * U.valᴴ).traceNorm = X.traceNorm := by
  have h : U.valᴴ * U.val = (1 : Mat a) := mem_unitaryGroup_iff'.mp U.2
  apply (Matrix.traceNorm_isometry_right (u := U.val) (A := U.val * X) ?_).trans
  · apply Matrix.traceNorm_isometry_left (u := U.val)
    unfold Matrix.Isometry; rw [h]; ext i j; by_cases e : i = j <;> simp [Matrix.one_apply, e]
  · unfold Matrix.Isometry; rw [h]; ext i j; by_cases e : i = j <;> simp [Matrix.one_apply, e]
private lemma amt (ρ : MState (AB B)) (u : unitaryGroup Qubit ℂ) :
    apparatusNegativity ρ u = (blk (coords ρ u).m 0 1).traceNorm := by
  let X := (copied (coords ρ u)).m
  let L := unitary_kron (localU (B := B) u) (1 : unitaryGroup Qubit ℂ)
  change ((pt (L.val * X * L.valᴴ)).traceNorm - 1) / 2 = _; rw [pt_cov, norm_conj]; exact pt_value _
/-- Delete the cross blocks in computational coordinates. -/
private abbrev pin (r : Mat (AB B)) : Mat (AB B) := of fun x y ↦ if x.1 = y.1 then r x y else 0
private lemma drop_cov {a : Type} [Fintype a] [DecidableEq a]
    (U : unitaryGroup a ℂ) (X : Mat (a × Qubit)) :
    ((unitary_kron U (1 : unitaryGroup Qubit ℂ)).val * X *
      (unitary_kron U (1 : unitaryGroup Qubit ℂ)).valᴴ).traceRight =
      U.val * X.traceRight * U.valᴴ := by
  ext i j
  rw [Matrix.traceRight]
  simp_rw [conj_entry]
  simp only [of_apply]
  rw [Finset.sum_comm]
  simp only [Matrix.mul_apply, conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.sum_mul, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum]
  rfl
private lemma pin_copy (r : MState (AB B)) : (copied r).m.traceRight = pin r.m := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change (∑ m, (copied r).m ((i, a), m) ((j, b), m)) = _
  simp only [copied_entry, ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl
private lemma drop (ρ : MState (AB B)) (u : unitaryGroup Qubit ℂ) :
    (dephased ρ u).m = (localU u).val * pin (coords ρ u).m * (localU u).valᴴ := by
  let X := (copied (coords ρ u)).m
  let L := unitary_kron (localU (B := B) u) (1 : unitaryGroup Qubit ℂ)
  change (L.val * X * L.valᴴ).traceRight = _
  rw [drop_cov]
  change _ * (copied (coords ρ u)).m.traceRight * _ = _
  rw [pin_copy]
private lemma cross_norm (r : MState (AB B)) :
    (r.m - pin r.m).traceNorm = 2 * (blk r.m 0 1).traceNorm := by
  let e : AB B ≃ B × Qubit := Equiv.prodComm ..
  let f := e.trans (Equiv.prodCongr (Equiv.refl B) (Equiv.swap (0:Qubit) 1))
  let X (i : Qubit) := blk r.m i ((Equiv.swap 0 1) i)
  have eq : r.m - pin r.m = (blockDiagonal X).submatrix e f := by
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i <;> fin_cases j <;> simp [e, f, X, blockDiagonal_apply, submatrix_apply, blk,
      pin, Equiv.swap_apply_def]
  rw [eq, perm_norm, block_norm, Fin.sum_univ_two]
  simp only [X, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [blk_star r 0 1, Matrix.traceNorm_conjTranspose]
  ring
/-- **Negativity equals dephasing disturbance in each basis.** With a qubit on Alice and
arbitrary finite Bob, the created negativity and the trace distance from the input to its
dephasing both equal the trace norm of the $01$ block in Alice's measurement basis.

Source: Nakano, Piani and Adesso, Phys. Rev. A 88 (2013), 012117,
[DOI](https://doi.org/10.1103/PhysRevA.88.012117), read in
[arXiv:1211.4022v2, proof of Theorem IV.5, p. 7](https://arxiv.org/pdf/1211.4022v2#page=7)
and [Theorem V.4, (18), pp. 8–9](https://arxiv.org/pdf/1211.4022v2#page=8). -/
public theorem basis_identity (ρ : MState (Qubit × B)) (u : unitaryGroup Qubit ℂ) :
    apparatusNegativity ρ u = TrDistance ρ (dephased ρ u) ∧
    apparatusNegativity ρ u = ((ρ.uConj (star (unitary_kron u (1 : unitaryGroup B ℂ)))).m.submatrix
      (Prod.mk (0:Qubit)) (Prod.mk (1:Qubit))).traceNorm := by
  rw [amt]
  refine ⟨?_, rfl⟩
  rw [TrDistance, drop]
  nth_rw 1 [unrotate ρ u]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, norm_conj, cross_norm]
  ring

/-! ## B. The three distances -/

/-- Set a minus sign on Alice's second basis vector. -/
private def flipU : unitaryGroup (AB B) ℂ :=
  ⟨diagonal fun i ↦ if i.1 = 0 then 1 else - 1, by
    apply mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
    ext i j
    by_cases e : i = j <;> by_cases h : j.1 = 0 <;> simp [Matrix.one_apply, e, h]⟩
private lemma reflect (X : Mat (AB B)) :
    X - pin X = (1 / 2 : ℂ) • (X - (flipU (B := B)).val * X * (flipU (B := B)).valᴴ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases j <;> simp [flipU, Matrix.diagonal_mul, Matrix.mul_diagonal,
    diagonal_conjTranspose, pin] <;> ring
private lemma disturb_le (ρ σ : MState (AB B)) (u : unitaryGroup Qubit ℂ)
    (hσ : ∀ i j : Qubit, i ≠ j → ∀ a b, (coords σ u).m (i, a) (j, b) = 0) :
    TrDistance ρ (dephased ρ u) ≤ TrDistance ρ σ := by
  let r := (coords ρ u).m; let s := (coords σ u).m; let X := r - s; let W := flipU (B := B)
  have pinX : X - pin X = r - pin r := by
    ext ⟨i, a⟩ ⟨j, b⟩; by_cases e : i = j <;> simp [X, r, s, pin, e, hσ]
  have tri := Matrix.traceNorm_add_le X (-(W.val * X * W.valᴴ))
  rw [Matrix.traceNorm_neg, norm_conj] at tri
  have le : (r - pin r).traceNorm ≤ X.traceNorm := by
    rw [← pinX, reflect, Matrix.traceNorm_smul]
    rw [← sub_eq_add_neg] at tri
    norm_num at *
    linarith
  rw [TrDistance, TrDistance, drop]
  nth_rw 1 [unrotate ρ u]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, norm_conj]
  have ds : (ρ.m - σ.m).traceNorm = X.traceNorm := by
    rw [unrotate ρ u, unrotate σ u, ← Matrix.sub_mul, ← Matrix.mul_sub, norm_conj]
  rw [ds]; exact mul_le_mul_of_nonneg_left le (by norm_num)
private lemma deph_diag (ρ : MState (AB B)) (u : unitaryGroup Qubit ℂ) :
    ∀ i j : Qubit, i ≠ j → ∀ a b, (coords (dephased ρ u) u).m (i, a) (j, b) = 0 := by
  let U := localU (B := B) u; have lU : U.valᴴ * U.val = 1 := mem_unitaryGroup_iff'.mp U.2
  have eq : (coords (dephased ρ u) u).m = pin (coords ρ u).m := by
    change U.valᴴ * (dephased ρ u).m * U.valᴴᴴ = _
    rw [drop, conjTranspose_conjTranspose]
    change U.valᴴ * (U.val * _ * U.valᴴ) * U.val = _
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ U.val, lU, Matrix.one_mul,
      Matrix.mul_one]
  intro i j ne a b; rw [eq]; simp [pin, ne]
private lemma compact_U : CompactSpace (unitaryGroup Qubit ℂ) := by
  let s : Set (Mat Qubit) := unitaryGroup Qubit ℂ
  apply (isCompact_iff_compactSpace (s := s)).mp
  have closed : IsClosed s := by
    have e : s={X : Mat Qubit | X * Xᴴ = 1} := Set.ext (fun _ ↦ mem_unitaryGroup_iff)
    rw [e]; apply isClosed_eq _ continuous_const; fun_prop
  apply (isCompact_univ_pi (fun _ : Qubit ↦ isCompact_univ_pi (fun _ : Qubit ↦
    isCompact_closedBall (0 : ℂ) 1))).of_isClosed_subset closed
  intro X h i _ j _; let U : unitaryGroup Qubit ℂ := ⟨X, h⟩
  have norm := unitaryGroup_row_norm U j
  have le := Finset.single_le_sum (s := Finset.univ) (f := fun k ↦ ‖U.val k j‖ ^ 2)
    (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
  change ∑ k, ‖U.val k j‖ ^ 2 = 1 at norm
  rw [norm] at le
  change dist (U.val i j) 0 ≤ 1
  rw [dist_zero_right]
  nlinarith [norm_nonneg (U.val i j)]
open scoped Matrix.Norms.L2Operator in
omit [DecidableEq B] in
private lemma cont_norm : Continuous (fun X : Mat B ↦ X.traceNorm) := by
  classical
  have a : Continuous (fun X : Mat B ↦ CFC.sqrt (Xᴴ * X)) :=
    CFC.continuousOn_sqrt.comp_continuous (by fun_prop)
      (fun X ↦ (posSemidef_conjTranspose_mul_self X).nonneg)
  change Continuous (fun X : Mat B ↦ (CFC.sqrt (Xᴴ * X)).trace.re); exact Complex.continuous_re.comp
    (continuous_finsetSum _ (fun i _ ↦ (a.matrix_elem i i)))
private lemma cont_block (ρ : MState (AB B)) :
    Continuous (fun u : unitaryGroup Qubit ℂ ↦ (blk (coords ρ u).m 0 1).traceNorm) := by
  apply cont_norm.comp; apply continuous_matrix; intro a b
  let L (u : unitaryGroup Qubit ℂ) := (localU (B := B) u).val
  have lc : Continuous L := by
    apply continuous_matrix
    intro ⟨i, x⟩ ⟨j, y⟩
    change Continuous (fun u : unitaryGroup Qubit ℂ ↦ u.val i j * (1 : Mat B) x y)
    exact ((continuous_subtype_val
      (p := fun v : Mat Qubit ↦ v ∈ unitaryGroup Qubit ℂ)).matrix_elem i j).mul continuous_const
  change Continuous (fun u ↦ ((L u)ᴴ * ρ.m * (L u)ᴴᴴ) (0, a) (1, b)); fun_prop

/-- **Three attained minima for a measured qubit.** Some basis simultaneously minimizes
system–pointer negativity and the trace distance from the input to its dephasing. That
dephased state is a closest density state classical on Alice: in some orthonormal basis its
off-diagonal Bob blocks vanish. Trace distance here is half the Schatten one-norm.
Other closest states or bases may exist.

Source: T. Nakano, M. Piani and G. Adesso, *Negativity of quantumness and its interpretations*,
Phys. Rev. A 88 (2013), 012117, [DOI](https://doi.org/10.1103/PhysRevA.88.012117), read in
[arXiv:1211.4022v2, Theorem IV.5, p. 7](https://arxiv.org/pdf/1211.4022v2#page=7),
[Theorem V.4, (18), p. 8](https://arxiv.org/pdf/1211.4022v2#page=8) and
[Theorem V.5, (19), p. 9](https://arxiv.org/pdf/1211.4022v2#page=9).
The authors credit the minimized negativity in Definition IV.2, (11), p. 5, to M. Piani et al.
[20]. The fixed-basis distance bound is proved here by phase reflection. -/
public theorem common_minimum (ρ : MState (Qubit × B)) : ∃ u : unitaryGroup Qubit ℂ,
    let m := apparatusNegativity ρ u
    m = TrDistance ρ (dephased ρ u) ∧ IsLeast (Set.range (apparatusNegativity ρ)) m ∧
    IsLeast (Set.range (fun v ↦ TrDistance ρ (dephased ρ v))) m ∧
    IsLeast {t : ℝ | ∃ σ : MState (Qubit × B), t = TrDistance ρ σ ∧ ∃ v : unitaryGroup Qubit ℂ,
      ∀ i j : Qubit, i ≠ j → ∀ a b : B, (σ.uConj (star (unitary_kron v (1 : unitaryGroup B ℂ)))).m
        (i, a) (j, b) = 0} m := by
  let _ := compact_U
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (cont_block ρ).continuousOn
  have least (v) : apparatusNegativity ρ u ≤ apparatusNegativity ρ v := by
    rw [amt, amt]
    exact hu (Set.mem_univ v)
  have e := (basis_identity ρ u).1
  refine ⟨u, e, ⟨⟨u, rfl⟩, ?_⟩, ⟨⟨u, e.symm⟩, ?_⟩, ⟨⟨dephased ρ u, e, u, deph_diag ρ u⟩, ?_⟩⟩
  · rintro _ ⟨v, rfl⟩; exact least v
  · rintro _ ⟨v, rfl⟩; exact (least v).trans_eq (basis_identity ρ v).1
  · rintro _ ⟨σ, rfl, v, hv⟩
    exact ((least v).trans_eq (basis_identity ρ v).1).trans (disturb_le ρ σ v hv)

end PhyslibExt.QuantumInfo.PremeasurementNegativity
