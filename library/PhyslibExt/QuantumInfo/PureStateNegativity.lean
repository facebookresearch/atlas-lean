/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Mixed.MState
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
import PhyslibExt.QuantumInfo.TraceNormDuality
import MathlibExt.LinearAlgebra.Matrix.ComplexSVD
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Ring

/-!
# Negativity of a finite bipartite pure state

## i. Overview

The first partial transpose exchanges only the two indices of the first subsystem. The
result is a matrix, not in general a density matrix. Its trace norm determines the negativity.

## ii. Main results

For a pure state with Schmidt coefficients $s_i$, the trace norm of the partial transpose is
$(\sum_i s_i)^2$, and the negativity is $\sum_{i<j}s_i s_j$. The formula works in any given
Schmidt frames, including for unequal subsystem dimensions. A rectangular complex SVD gives
such frames for every finite bipartite ket with numbered coordinates.

## iii. Proof

In Schmidt coordinates the partially transposed density matrix is a flip weighted by
$s_i s_j$. The first local frame is conjugated in the embedding into the product space;
the two frames need only be column isometries.
-/

open Matrix Braket Finset
open scoped Kronecker ComplexConjugate

namespace PhyslibExt.QuantumInfo.PureStateNegativity

variable {a b : Type*} {r : ℕ}

/-- **Partial transpose on the first subsystem in the fixed product basis.**

If row and column indices are $(i,j)$ and $(k,l)$, this matrix has entry $A_{(k,j),(i,l)}$.
It changes neither the labels of the second subsystem nor the scalar by complex conjugation.

Source: G. Vidal and R. F. Werner, *A computable measure of entanglement*, Physical Review A
65 (2002), 032314, [DOI](https://doi.org/10.1103/PhysRevA.65.032314), read in
[arXiv:quant-ph/0102117v1, (3), p. 2](https://arxiv.org/pdf/quant-ph/0102117v1#page=2).
The source uses density matrices; the entry permutation on all product-indexed complex matrices
is defined here. -/
@[expose] public def partialTransposeLeft (A : Matrix (a × b) (a × b) ℂ) :
    Matrix (a × b) (a × b) ℂ :=
  Matrix.of fun x y ↦ A (y.1, x.2) (x.1, y.2)

/-- **Entanglement negativity from the trace norm of the first partial transpose.**

For a finite bipartite density matrix $ρ$, subtract one from the trace norm of its first
partial transpose and divide by two. This is negativity, not logarithmic negativity.

Source: G. Vidal and R. F. Werner, *A computable measure of entanglement*, Physical Review A
65 (2002), 032314, [DOI](https://doi.org/10.1103/PhysRevA.65.032314), read in
[arXiv:quant-ph/0102117v1, (1), p. 1](https://arxiv.org/pdf/quant-ph/0102117v1#page=1). -/
@[expose] public noncomputable def negativity [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b]
    (ρ : MState (a × b)) : ℝ := ((partialTransposeLeft ρ.m).traceNorm - 1) / 2

/-- Coordinates of a vector in a supplied pair of Schmidt frames. -/
private noncomputable def coeff (U : Matrix a (Fin r) ℂ) (V : Matrix b (Fin r) ℂ)
    (s : Fin r → ℝ) (i : a) (j : b) : ℂ := ∑ k, (s k : ℂ) * U i k * V j k

/-- The isometric embedding after conjugating the first local frame. -/
private noncomputable def frame (U : Matrix a (Fin r) ℂ) (V : Matrix b (Fin r) ℂ) :
    Matrix (a × b) (Fin r × Fin r) ℂ := (U.map (starRingEnd ℂ)) ⊗ₖ V

/-- The weighted flip on pairs of Schmidt indices. -/
private noncomputable def core (s : Fin r → ℝ) : Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ :=
  Matrix.of fun p q ↦ if q = p.swap then ((s p.1 * s p.2 : ℝ) : ℂ) else 0

section

variable {a b : Type*} [Fintype a] [Fintype b] {r : ℕ}
variable {U : Matrix a (Fin r) ℂ} {V : Matrix b (Fin r) ℂ}

/- Entrywise conjugation preserves the column Gram identity. -/
private lemma conj_isometry (hU : U.Isometry) : (U.map (starRingEnd ℂ)).Isometry := by
  change (Uᴴ.map (starRingEnd ℂ)) * U.map (starRingEnd ℂ) = 1
  rw [← Matrix.map_mul, show Uᴴ * U = 1 from hU]
  exact Matrix.map_one _ (map_zero _) (map_one _)

/- The conjugated left Schmidt columns and the right Schmidt columns form an isometric frame. -/
private lemma frame_isometry (hU : U.Isometry) (hV : V.Isometry) : (frame U V).Isometry := by
  have hC := conj_isometry hU
  unfold Matrix.Isometry at hC hV ⊢
  rw [frame, conjTranspose_kronecker, ← mul_kronecker_mul, hC, hV, one_kronecker_one]

/- Embedding the Schmidt core in the local spaces preserves its trace norm. -/
private lemma frame_traceNorm (s : Fin r → ℝ) (hU : U.Isometry) (hV : V.Isometry) :
    (frame U V * core s * (frame U V)ᴴ).traceNorm = (core s).traceNorm := by
  -- The trace-norm lemmas use classical equality on the column labels.
  let : DecidableEq (Fin r × Fin r) := Classical.decEq _
  have hF : (frame U V).Isometry := by
    convert frame_isometry hU hV using 1
  rw [traceNorm_isometry_right hF, traceNorm_isometry_left hF]

/- Embedding the Schmidt core in the local spaces preserves its trace. -/
private lemma frame_trace (s : Fin r → ℝ) (hU : U.Isometry) (hV : V.Isometry) :
    (frame U V * core s * (frame U V)ᴴ).trace = (core s).trace := by
  have hF := frame_isometry hU hV
  unfold Matrix.Isometry at hF
  rw [trace_mul_comm, ← Matrix.mul_assoc, hF, Matrix.one_mul]

end

section

/- Transposing the first subsystem of a pure state conjugates the first factor of its
coefficient frame. The factorization does not require orthonormal columns. -/
private lemma partialT_pure_factor {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] {r : ℕ} (ψ : Ket (a × b))
    (U : Matrix a (Fin r) ℂ) (V : Matrix b (Fin r) ℂ) (s : Fin r → ℝ)
    (h : ∀ i j, ψ (i, j) = coeff U V s i j) :
    partialTransposeLeft (MState.pure ψ).m = frame U V * core s * (frame U V)ᴴ := by
  rw [Matrix.mul_assoc]
  ext ⟨i, j⟩ ⟨i', j'⟩
  have hswap (p : Fin r × Fin r) :
      (core s * (frame U V)ᴴ) p (i', j') =
        ((s p.1 * s p.2 : ℝ) : ℂ) * conj (frame U V (i', j') p.swap) := by
    simp [Matrix.mul_apply, core, ite_mul]
  rw [Matrix.mul_apply]
  simp only [hswap, Fintype.sum_prod_type]
  simp only [partialTransposeLeft, Matrix.of_apply, MState.pure_apply, h, coeff, map_sum,
    Prod.swap_prod_mk, frame, Matrix.kronecker_apply, Matrix.map_apply, map_mul,
    Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.ofReal_mul,
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ac_rfl

end

section

variable {r : ℕ}

/- The flip is unitary, so the trace norm is the sum of the nonnegative weights. -/
private lemma core_traceNorm (s : Fin r → ℝ) (hs : ∀ i, 0 ≤ s i) :
    (core s).traceNorm = (∑ i, s i) ^ 2 := by
  -- Use the same equality instance as `Matrix.traceNorm_isometry_left`.
  let : DecidableEq (Fin r × Fin r) := Classical.decEq _
  let flip : Equiv.Perm (Fin r × Fin r) := Equiv.prodComm _ _
  let w (p : Fin r × Fin r) : ℂ := ↑(s p.1 * s p.2)
  have hcore : core s = flip.permMatrix ℂ * Matrix.diagonal w := by
    change core s = flip.toPEquiv.toMatrix * Matrix.diagonal w
    rw [PEquiv.toMatrix_toPEquiv_mul]
    ext p q
    by_cases h : q = p.swap
    · subst q
      simp [core, flip, w, mul_comm]
    · simp [core, flip, h, Ne.symm h]
  have hiso := ((Matrix.mem_unitaryGroup_iff_isometry (flip.permMatrix ℂ)).mp
    flip.permMatrix_mem_unitaryGroup).1
  rw [hcore, Matrix.traceNorm_isometry_left hiso,
    PhyslibExt.QuantumInfo.TraceNormDuality.traceNorm_diagonal]
  simp only [w, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hs _) (hs _))]
  rw [Fintype.sum_prod_type, pow_two, Finset.sum_mul]
  simp only [Finset.mul_sum]

/- Only fixed points of the flip contribute to the trace. -/
private lemma core_trace (s : Fin r → ℝ) : (core s).trace = ((∑ i, s i ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace, Fintype.sum_prod_type, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hfixed (j : Fin r) : (i, j) = (i, j).swap ↔ j = i := by
    simp [Prod.mk.injEq, eq_comm]
  change (∑ j : Fin r, if (i, j) = (i, j).swap then ((s i * s j : ℝ) : ℂ) else 0) = _
  simp_rw [hfixed]
  simp [pow_two]

end

section

private theorem pure_partialT_trace {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (ψ : Ket (a × b)) :
    (partialTransposeLeft (MState.pure ψ).m).trace = 1 := by
  have hn : ∑ i, ‖ψ i‖ ^ 2 = 1 := ψ.normalized'
  calc
    _ = ∑ i, ((‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, diag_apply, partialTransposeLeft, of_apply, MState.pure_apply,
        Prod.mk.eta]
      apply Finset.sum_congr rfl
      intro i _
      rw [Complex.sq_norm, Complex.mul_conj]
    _ = 1 := by exact_mod_cast hn

private theorem sum_square_split {r : ℕ} (s : Fin r → ℝ) :
    (∑ i, s i) ^ 2 = ∑ i, s i ^ 2 + 2 * (∑ i, ∑ j with i < j, s i * s j) := by
  have splitTerm (i j : Fin r) : s i * s j =
      (if i = j then s i ^ 2 else 0) + (if i < j then s i * s j else 0) +
        (if j < i then s j * s i else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, h.not_gt]
    · simp [pow_two]
    · simp [h, h.ne', h.not_gt, mul_comm]
  have hfull := congrArg (fun f : Fin r → Fin r → ℝ ↦ ∑ i, ∑ j, f i j)
    (funext fun i ↦ funext (splitTerm i))
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hfull
  have hswap : (∑ i, ∑ j, if j < i then s j * s i else 0) =
      ∑ i, ∑ j, if i < j then s i * s j else 0 := Finset.sum_comm
  rw [hswap] at hfull
  have hp : (∑ i, s i) ^ 2 = ∑ i, ∑ j, s i * s j := by
    rw [pow_two, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  rw [hp, hfull, two_mul]
  simp only [Finset.sum_filter, add_assoc]

end

section

private lemma isometry_firstColumns {d r : ℕ} (W : Matrix.unitaryGroup (Fin d) ℂ)
    (h : r ≤ d) : (W.val.submatrix id (Fin.castLE h)).Isometry := by
  let e := Fin.castLE h
  have hW : W.valᴴ * W.val = 1 := Matrix.mem_unitaryGroup_iff'.mp W.2
  calc
    _ = (W.valᴴ * W.val).submatrix e e :=
      Matrix.submatrix_mul_equiv _ _ e (Equiv.refl _) e
    _ = 1 := by rw [hW, Matrix.submatrix_one e (Fin.castLE_injective h)]

/- Every finite bipartite ket has orthonormal Schmidt frames with nonnegative, decreasing
coefficients. Both frames have `min m n` columns, allowing zero coefficients. -/
private theorem exists_schmidt_decomposition {m n : ℕ} (ψ : Ket (Fin m × Fin n)) :
    ∃ (U : Matrix (Fin m) (Fin (min m n)) ℂ) (V : Matrix (Fin n) (Fin (min m n)) ℂ)
      (s : Fin (min m n) → ℝ), (∀ k, 0 ≤ s k) ∧ Antitone s ∧ U.Isometry ∧ V.Isometry ∧
        ∀ i j, ψ (i, j) = coeff U V s i j := by
  classical
  let A : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i j ↦ ψ (i, j)
  obtain ⟨U, V, σ, hσ, hanti, hzero, hA⟩ :=
    Matrix.exists_unitaryGroup_rectangularDiagonal_antitone m n A
  let l := Fin.castLE (min_le_left m n)
  let t := Fin.castLE (min_le_right m n)
  refine ⟨U.val.submatrix id l, (V.val.submatrix id t).map (starRingEnd ℂ), σ ∘ t,
    fun k ↦ hσ (t k), fun _ _ h ↦ hanti h, isometry_firstColumns U _,
    conj_isometry (isometry_firstColumns V _), ?_⟩
  let D : Matrix (Fin m) (Fin n) ℂ :=
    Matrix.of fun a b ↦ if a.val = b.val then (σ b : ℂ) else 0
  intro i j
  change A i j = _
  rw [hA, Matrix.mul_apply, coeff]
  symm
  apply Fintype.sum_of_injective t (Fin.castLE_injective _) _ _
  · intro b hb
    have hm : m ≤ b.val := by
      by_contra! h
      exact hb ⟨⟨b.val, lt_min h b.isLt⟩, rfl⟩
    have hD (a : Fin m) : D a b = 0 := by simp [D, hzero b hm]
    change (U.val * D) i b * _ = 0
    simp [Matrix.mul_apply, hD]
  · intro k
    have hD : (U.val * D) i (t k) = U.val i (l k) * (σ (t k) : ℂ) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (l k)]
      · simp [D, l, t]
      · intro a _ ha
        have hne : a.val ≠ (t k).val := fun he ↦ ha (Fin.ext he)
        simp [D, hne]
      · simp
    change (σ (t k) : ℂ) * U.val i (l k) * conj (V.val j (t k)) =
      (U.val * D) i (t k) * conj (V.val j (t k))
    rw [hD, mul_comm (U.val i (l k))]

end

/-- **Trace norm and negativity of a bipartite pure state in Schmidt coordinates.**

Let $ψ$ be a unit vector in a finite complex bipartite system, with expansion
$ψ=\sum_i s_i u_i\otimes v_i$ in two orthonormal families and with $s_i\ge0$. For the pure
density matrix $ρ=|ψ\rangle\langle ψ|$, the trace norm of its first partial transpose is
$(\sum_i s_i)^2$, and its negativity equals $\sum_{i<j}s_i s_j$. The index $i<j$ counts each
unordered pair exactly once. The subsystem dimensions need not agree.

Source: G. Vidal and R. F. Werner, *A computable measure of entanglement*, Physical Review A
65 (2002), 032314, [DOI](https://doi.org/10.1103/PhysRevA.65.032314), read in
[arXiv:quant-ph/0102117v1](https://arxiv.org/pdf/quant-ph/0102117v1#page=7),
Proposition 8, (48), p. 7.
The source states $\mathcal N(ρ)=((\sum_i s_i)^2-1)/2$ and evaluates the trace norm.
The pair-sum form, allowing zero padding, is proved here. -/
public theorem pure_traceNorm_and_negativity [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (ψ : Ket (a × b)) (U : Matrix a (Fin r) ℂ) (V : Matrix b (Fin r) ℂ) (s : Fin r → ℝ)
    (hU : U.Isometry) (hV : V.Isometry) (hs : ∀ i, 0 ≤ s i)
    (hψ : ∀ i j, ψ (i, j) = ∑ k, (s k : ℂ) * U i k * V j k) :
    (partialTransposeLeft (MState.pure ψ).m).traceNorm = (∑ i, s i) ^ 2 ∧
      negativity (MState.pure ψ) = ∑ i, ∑ j with i < j, s i * s j := by
  have h := partialT_pure_factor ψ U V s hψ
  have ht := pure_partialT_trace ψ
  rw [h, frame_trace s hU hV, core_trace] at ht
  have hnorm : ∑ i, s i ^ 2 = 1 := by exact_mod_cast ht
  have htn : (partialTransposeLeft (MState.pure ψ).m).traceNorm = (∑ i, s i) ^ 2 := by
    rw [h, frame_traceNorm s hU hV, core_traceNorm s hs]
  refine ⟨htn, ?_⟩
  rw [negativity, htn, sum_square_split, hnorm]
  ring

/-- **Every finite bipartite pure state admits Schmidt coefficients giving its negativity.**

For a unit vector on $\mathbb C^m\otimes\mathbb C^n$ there are orthonormal local frames with
$\min(m,n)$ columns and a decreasing nonnegative coefficient sequence giving its Schmidt
expansion. In these coordinates the trace norm of the first partial transpose is the square
of the coefficient sum and the negativity is the sum of the pairwise products over $i<j$.

Source: G. Vidal and R. F. Werner, *A computable measure of entanglement*, Physical Review A
65 (2002), 032314, [DOI](https://doi.org/10.1103/PhysRevA.65.032314), read in
[arXiv:quant-ph/0102117v1, Proposition 8, p. 7](https://arxiv.org/pdf/quant-ph/0102117v1#page=7)
uses the Schmidt decomposition of a unit vector. The existence formulation with a sequence
of length $\min(m,n)$ and the pairwise expression are proved here. -/
public theorem exists_schmidt_negativity {m n : ℕ} (ψ : Ket (Fin m × Fin n)) :
    ∃ (U : Matrix (Fin m) (Fin (min m n)) ℂ) (V : Matrix (Fin n) (Fin (min m n)) ℂ)
      (s : Fin (min m n) → ℝ), (∀ i, 0 ≤ s i) ∧ Antitone s ∧ U.Isometry ∧ V.Isometry ∧
        (∀ i j, ψ (i, j) = ∑ k, (s k : ℂ) * U i k * V j k) ∧
        (partialTransposeLeft (MState.pure ψ).m).traceNorm = (∑ i, s i) ^ 2 ∧
        negativity (MState.pure ψ) = ∑ i, ∑ j with i < j, s i * s j := by
  obtain ⟨U, V, s, hs, ha, hU, hV, he⟩ := exists_schmidt_decomposition ψ
  exact ⟨U, V, s, hs, ha, hU, hV, he, pure_traceNorm_and_negativity ψ U V s hU hV hs he⟩

end PhyslibExt.QuantumInfo.PureStateNegativity
