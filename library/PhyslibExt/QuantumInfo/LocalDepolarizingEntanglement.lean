/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Channels.CPTP
public import QuantumInfo.States.Pure.Qubit
import MathlibExt.LinearAlgebra.Matrix.ComplexSVD
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Entanglement annihilation by two local depolarizing channels

## i. Overview

An independent depolarizing channel on each qubit sends every input to a separable state
exactly when the product of the two retentions is at most one third.

## ii. Proof

A sum of positive product matrices of total trace one gives a convex combination of product
states. A square-root Gram factorization and the complex SVD reduce the problem to rank-one
Schmidt form. Four phases produce the off-diagonal coherence; two diagonal product terms
complete the decomposition. A Bell pair above the threshold violates a separability witness.
-/

noncomputable section
open Matrix Set
open scoped Kronecker Matrix ComplexOrder NNReal

namespace PhyslibExt.QuantumInfo.LocalDepolarizing

/-- The two coordinate labels of a qubit. -/
private abbrev Q := Fin 2
/-- Square complex matrices on a finite system. -/
private abbrev M (α : Type*) := Matrix α α ℂ
/-- Computational basis of two qubits. -/
private abbrev B := Q × Q
/-- Nonnegative retention probabilities. -/
private abbrev P := Set.Icc (0 : ℝ) 1

/-- **Qubit depolarizing channel.** With retention probability $p$, keep the input with weight
$p$ and replace it with the uniformly mixed qubit with weight $1-p$.

Source: S. N. Filippov, T. Rybár and M. Ziman, *Local two-qubit entanglement-annihilating
channels*, Phys. Rev. A 85 (2012), no. 1, 012303, [DOI](https://doi.org/10.1103/PhysRevA.85.012303),
read in [arXiv:1110.3757v1, §III, p. 2, Eq. (1)](https://arxiv.org/pdf/1110.3757v1#page=2).
The nonnegative retention range is used here. -/
public def depolarize (p : Set.Icc (0 : ℝ) 1) : CPTPMap Qubit Qubit :=
  let I := (CPTPMap.id : CPTPMap Qubit Qubit)
  let R := CPTPMap.replacement (dIn := Qubit) (MState.uniform (d := Qubit))
  let a := ((p : ℝ) : ℂ)
  let b := ((1 - (p : ℝ) : ℝ) : ℂ)
  { toLinearMap := a • I.map + b • R.map
    cp := (I.cp.smul (by dsimp [a]; exact_mod_cast p.2.1 : 0 ≤ a)).add
      (R.cp.smul (by dsimp [b]; exact_mod_cast sub_nonneg.mpr p.2.2 : 0 ≤ b))
    TP := by intro X; simp only [LinearMap.add_apply, LinearMap.smul_apply, trace_add, trace_smul,
      I.TP X, R.TP X, smul_eq_mul]; dsimp [a, b]; push_cast; ring }

private lemma uniform_mat : (MState.uniform (d := Qubit)).m = (1 / 2 : ℂ) • (1 : M Q) := by
  ext i j; change (Matrix.diagonal _ : M Q) i j = _
  fin_cases i <;> fin_cases j <;> norm_num [MState.uniform, ProbDistribution.uniform,
    Matrix.diagonal_apply, Matrix.one_apply, Matrix.smul_apply, ProbDistribution.mk',
    ProbDistribution.funlike_apply, Q]

/-- **Action on arbitrary input matrices.** For every complex $2\times2$ matrix $X$, the qubit
depolarizing channel sends $X$ to $pX+(1-p)\operatorname{tr}(X)I/2$.

Source: S. N. Filippov, T. Rybár and M. Ziman, *Local two-qubit entanglement-annihilating
channels*, Phys. Rev. A 85 (2012), no. 1, 012303, [DOI](https://doi.org/10.1103/PhysRevA.85.012303),
read in [arXiv:1110.3757v1, §III, p. 2, Eq. (1)](https://arxiv.org/pdf/1110.3757v1#page=2). -/
public lemma depolarize_apply (p : Set.Icc (0 : ℝ) 1) (X : Matrix Qubit Qubit ℂ) :
    (depolarize p).map X = ((p : ℝ) : ℂ) • X + ((1-(p : ℝ) : ℂ) * X.trace / 2) • 1 := by
  change _ + (((1 - (p : ℝ) : ℝ) : ℂ) • ((X ⊗ₖ (MState.uniform (d := Qubit)).m).traceLeft)) = _
  have kron (Y : M Q) : (X ⊗ₖ Y).traceLeft = X.trace • Y := by
    ext i j; change ∑ k, X k k * Y i j = (∑ k, X k k) * Y i j; rw [Finset.sum_mul]
  rw [uniform_mat, kron, smul_smul, smul_smul]; push_cast; congr 2; ring


/-- The joint density matrix of two independently prepared states. -/
private abbrev pairMat (u : MState Q × MState Q) := u.1.m ⊗ₖ u.2.m
/-- Nonnegative span of product density matrices; the trace-one slice gives separable states. -/
private abbrev sep := Submodule.span ℝ≥0 (Set.range pairMat)
/-- The positive outer product of a vector, not necessarily of unit length. -/
private def proj {d : Type*} (u : d → ℂ) := vecMulVec u (star u)

private lemma unit_trace (u : MState Q × MState Q) : (pairMat u).trace = 1 := by
  simp [pairMat, trace_kronecker, MState.tr']

private lemma sep_iff (ρ : MState B) : ρ.IsSeparable ↔ ρ.m ∈ sep := by
  classical
  constructor
  · rintro ⟨s, w, e⟩
    have em : ρ.m = ∑ i : s, (w i : ℝ) • pairMat i.val := by
      simpa only [HermitianMat.mat_finset_sum, HermitianMat.mat_smul, HermitianMat.kronecker_mat,
        MState.mat_M] using congrArg HermitianMat.mat e
    rw [em]; apply Submodule.sum_mem; intro i _
    exact sep.smul_mem (⟨(w i : ℝ), Prob.zero_le_coe⟩ : ℝ≥0)
      (Submodule.subset_span (Set.mem_range_self i.val))
  · intro h; obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
    let s := f.support
    have hm : ∑ k : s, ((f k.val : ℝ)) • pairMat k.val = ρ.m := by
      exact (Finset.sum_coe_sort f.support (fun i ↦ (f i : ℝ) • pairMat i)).trans hf
    have htr := congrArg (fun A : M B ↦ A.trace.re) hm
    simp only [trace_sum, Complex.re_sum, trace_smul, unit_trace, Complex.real_smul, mul_one,
      Complex.ofReal_re, MState.tr', Complex.one_re] at htr
    let w := ProbDistribution.mk' (fun k : s ↦ (f k.val : ℝ)) (fun k ↦ (f k.val).2) htr
    refine ⟨s, w, ?_⟩; apply Subtype.ext
    let g (i : s) : HermitianMat B ℂ := (w i : ℝ) • i.val.1.M.kronecker i.val.2.M
    exact hm.symm.trans (HermitianMat.mat_finset_sum g Finset.univ).symm

private lemma scale_mem {A : M B} (r : ℝ) (hr : 0 ≤ r) (h : A ∈ sep) : r • A ∈ sep :=
  sep.smul_mem (⟨r, hr⟩ : ℝ≥0) h

-- A positive matrix of nonzero trace can be normalized to a state. Treat zero separately.
private lemma rescale {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] {A : M d}
    (h : A.PosSemidef) : ∃ (r : ℝ) (ρ : MState d), 0 ≤ r ∧ A = r • ρ.m := by
  let r := A.trace.re
  have hr := (Complex.nonneg_iff.mp h.trace_nonneg).1
  by_cases h0 : r = 0
  · have zero : A.trace = 0 := Complex.ext h0 (Complex.nonneg_iff.mp h.trace_nonneg).2.symm
    have a0 := h.trace_eq_zero_iff.mp zero
    exact ⟨0, MState.uniform, le_rfl, by simp [a0]⟩
  · have p := h.smul (inv_nonneg.mpr hr)
    let ρ : MState d := ⟨⟨r⁻¹ • A, p.isHermitian⟩, HermitianMat.zero_le_iff.mpr p, by
      change (r⁻¹ • A).trace.re = 1
      simpa only [trace_smul, Complex.real_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] using inv_mul_cancel₀ h0⟩
    exact ⟨r, ρ, hr, by change _ = r • r⁻¹ • A; rw [smul_smul, mul_inv_cancel₀ h0, one_smul]⟩

private lemma prod_mem {A B : M Q} (ha : A.PosSemidef) (hb : B.PosSemidef) : A ⊗ₖ B ∈ sep := by
  obtain ⟨r, ρ, hr, rfl⟩ := rescale ha; obtain ⟨s, σ, hs, rfl⟩ := rescale hb
  rw [smul_kronecker, kronecker_smul, smul_smul]
  exact scale_mem (r * s) (mul_nonneg hr hs) (Submodule.subset_span (Set.mem_range_self (ρ, σ)))

private lemma conj_proj {d e : Type*} [Fintype d] (U : Matrix e d ℂ) (u : d → ℂ) :
    MatrixMap.conj U (proj u) = proj (U *ᵥ u) := by
  change U * vecMulVec u (star u) * Uᴴ = _; rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec]; rfl

private lemma conj_sep (U V : M Q) {A : M B} (h : A ∈ sep) : MatrixMap.conj (U ⊗ₖ V) A ∈ sep := by
  induction h using Submodule.span_induction with
  | mem X h =>
    obtain ⟨⟨ρ, σ⟩, rfl⟩ := h
    change (U ⊗ₖ V) * (ρ.m ⊗ₖ σ.m) * (U ⊗ₖ V)ᴴ ∈ sep
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
    exact prod_mem (ρ.psd.mul_mul_conjTranspose_same U) (σ.psd.mul_mul_conjTranspose_same V)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact sep.add_mem hx hy
  | smul c x _ hx =>
    change MatrixMap.conj _ ((c : ℝ) • x) ∈ _
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, ← RCLike.real_smul_eq_coe_smul]
    exact scale_mem c c.2 hx

/-- The linear action of the product of the two local channels. -/
private abbrev localMap (p q : P) := (depolarize p⊗ᶜᵖdepolarize q).map

private lemma commute_local (p q : P) (U V : unitaryGroup Q ℂ) (X : M B) :
    localMap p q (MatrixMap.conj (U.val ⊗ₖ V.val) X) =
      MatrixMap.conj (U.val ⊗ₖ V.val) (localMap p q X) := by
  have comm (p : P) (U : unitaryGroup Q ℂ) :
      (depolarize p).map ∘ₗ MatrixMap.conj U.val = MatrixMap.conj U.val ∘ₗ (depolarize p).map := by
    ext A : 1
    change (depolarize p).map (U.val * A * U.valᴴ) = U.val * (depolarize p).map A * U.valᴴ
    rw [depolarize_apply, depolarize_apply, trace_mul_cycle, show U.valᴴ * U.val = 1 from U.2.1,
      one_mul, mul_add, add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      mul_one, show U.val * U.valᴴ = 1 from U.2.2]
  let F := (depolarize p).map; let G := (depolarize q).map
  let A := MatrixMap.conj U.val; let B := MatrixMap.conj V.val
  have swap := congrArg₂ (fun f g : MatrixMap Q Q ℂ ↦ f.kron g) (comm p U) (comm q V)
  have e := (MatrixMap.kron_comp_distrib A F B G).symm.trans
    (swap.trans (MatrixMap.kron_comp_distrib F A G B))
  dsimp only [A, B] at e; rw [MatrixMap.conj_kron] at e; exact DFunLike.congr_fun e X


/-- A vector with two real Schmidt amplitudes in the computational basis. -/
private def schmidt (s t : ℝ) : B → ℂ := fun i ↦ if i.1 = i.2 then ![(s : ℂ), t] i.1 else 0

private lemma schmidt_form (u : B → ℂ) : ∃ (U V : unitaryGroup Q ℂ) (s t : ℝ),
    0 ≤ s ∧ 0 ≤ t ∧ u = (U.val ⊗ₖ V.val) *ᵥ schmidt s t := by
  let C : M Q := of fun i j ↦ u (i, j)
  obtain ⟨U, V, d, hd, _, _, eq⟩ := Matrix.exists_unitaryGroup_rectangularDiagonal_antitone 2 2 C
  let W : M Q := V.val.map star
  have hw : W ∈ unitaryGroup Q ℂ := by
    apply mem_unitaryGroup_iff'.mpr
    have ht : Wᴴ = V.valᵀ := by ext i j; simp [W, conjTranspose_apply]
    change Wᴴ * W = 1; rw [ht]
    simpa only [star_eq_conjTranspose, transpose_mul, conjTranspose_transpose, transpose_one] using
      congrArg transpose (mem_unitaryGroup_iff'.mp V.2)
  refine ⟨U, ⟨W, hw⟩, d 0, d 1, hd _, hd _, ?_⟩
  funext ⟨i, j⟩; have e := congrFun₂ eq i j
  simpa [C, W, Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
    Matrix.map_apply,
    mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, schmidt, Matrix.kroneckerMap_apply,
    mul_comm, mul_left_comm, mul_assoc] using e

/-- A real two-qubit matrix with diagonal $a,b,c,d$ and coherence $w$ between 00 and 11. -/
private def shape (a b c d w : ℝ) : M B :=
  diagonal (fun i ↦ ((![![a, b], ![c, d]] i.1 i.2 : ℝ) : ℂ)) +
    single (0, 0) (1, 1) (w : ℂ) + single (1, 1) (0, 0) (w : ℂ)

/-- Probability for a computational-basis state to keep its label. -/
private abbrev hi (p : ℝ) := (1+p) / 2
/-- Probability for that state to change its label. -/
private abbrev lo (p : ℝ) := (1-p) / 2
/-- Population of 00 after both local channels act on a Schmidt vector. -/
private def coeffA (p q s t : ℝ) := hi p * hi q * s ^ 2 + lo p * lo q * t ^ 2
/-- Population of 01 after both local channels act on a Schmidt vector. -/
private def coeffB (p q s t : ℝ) := hi p * lo q * s ^ 2 + lo p * hi q * t ^ 2

private lemma local_schmidt (p q : P) (s t : ℝ) : localMap p q (proj (schmidt s t)) =
    shape (coeffA p q s t) (coeffB p q s t) (coeffB p q t s) (coeffA p q t s) (p * q * s * t) := by
  ext ⟨i, j⟩ ⟨k, l⟩; change MatrixMap.kron _ _ _ _ _ = _; rw [MatrixMap.kron_def]
  have tr (i j : Q) : (single i j (1 : ℂ)).trace = if i = j then 1 else 0 := by
    split_ifs with h
    · subst j; exact trace_single_eq_same ..
    · exact trace_single_eq_of_ne i j 1 h
  simp only [depolarize_apply, tr]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [proj, schmidt, shape, Matrix.single,
      Fin.sum_univ_two, Matrix.smul_apply, coeffA, coeffB, hi, lo, vecMulVec_apply] <;> ring

private lemma basis_mem (i j : Q) : single (i, j) (i, j) (1 : ℂ) ∈ sep := by
  have m := prod_mem ((Matrix.PosSemidef.stdBasisMatrix_iff_eq i i (zero_lt_one' ℂ)).mpr rfl)
    ((Matrix.PosSemidef.stdBasisMatrix_iff_eq j j (zero_lt_one' ℂ)).mpr rfl)
  convert m using 1; ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.single, Matrix.kroneckerMap_apply]; grind

private lemma diag_mem (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    shape a b c d 0 ∈ sep := by
  have m := sep.add_mem
    (sep.add_mem (scale_mem a ha (basis_mem 0 0)) (scale_mem b hb (basis_mem 0 1)))
    (sep.add_mem (scale_mem c hc (basis_mem 1 0)) (scale_mem d hd (basis_mem 1 1)))
  convert m using 1; ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [shape, Matrix.single, Complex.real_smul]

/-- The four fourth roots of unity. -/
private def phase : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]
/-- First local amplitude in the four-phase construction. -/
private def left (a c : ℝ) (k : Fin 4) : Q → ℂ := ![(a : ℂ), phase k * (c : ℂ)]
/-- Second local amplitude, with the opposite phase. -/
private def right (b : ℝ) (k : Fin 4) : Q → ℂ := ![1, star (phase k) * (b : ℂ)]

-- Four positive semidefinite product matrices of rank at most one keep the 00–11 coherence
-- and cancel 01–10.
private lemma phase_avg (a b c : ℝ) :
    shape (a ^ 2) (a ^ 2 * b ^ 2) (c ^ 2) (b ^ 2 * c ^ 2) (a * b * c) ∈ sep := by
  have m := scale_mem (1 / 4) (by norm_num) (sep.sum_mem (t := Finset.univ) (fun i _ ↦
    prod_mem (Matrix.PosSemidef.outer_self_conj (left a c i))
      (Matrix.PosSemidef.outer_self_conj (right b i))))
  convert m using 1; ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, vecMulVec_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, shape, phase, left, right, Fin.sum_univ_four,
      Matrix.single, Complex.real_smul] <;>
    ring_nf <;> simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, add_zero, sub_zero]; ring

private lemma shape_sep (a b c d w : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hw : 0 ≤ w) (ad : w ^ 2 ≤ a * d) (bc : w ^ 2 ≤ b * c) : shape a b c d w ∈ sep := by
  by_cases z : w = 0
  · subst w; exact diag_mem _ _ _ _ ha hb hc hd
  have ap : 0 < a := lt_of_le_of_ne ha (by rintro rfl; simp_all)
  have bp : 0 < b := lt_of_le_of_ne hb (by rintro rfl; simp_all)
  let A := √a; let B := √b
  have asq : A ^ 2 = a := Real.sq_sqrt ha; have bsq : B ^ 2 = b := Real.sq_sqrt hb
  have an : A ≠ 0 := (Real.sqrt_pos.mpr ap).ne'; have bn : B ≠ 0 := (Real.sqrt_pos.mpr bp).ne'
  have term := phase_avg A (B / A) (w / B)
  have e1 : A ^ 2 * (B / A) ^ 2 = b := by field_simp; nlinarith [asq, bsq]
  have e2 : (B / A) ^ 2 * (w / B) ^ 2 = w ^ 2 / a := by rw [← asq]; field_simp
  have e3 : A * (B / A) * (w / B) = w := by field_simp
  rw [e1, e2, e3, div_pow, bsq, asq] at term
  have rest := diag_mem 0 0 (c-w ^ 2 / b) (d-w ^ 2 / a) le_rfl le_rfl
    (sub_nonneg.mpr ((div_le_iff₀ bp).mpr (by linarith)))
    (sub_nonneg.mpr ((div_le_iff₀ ap).mpr (by linarith)))
  convert sep.add_mem term rest using 1; ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [shape, Matrix.single]

private lemma canonical_sep (p q : P) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (threshold : (p : ℝ) * q ≤ 1 / 3) : localMap p q (proj (schmidt s t)) ∈ sep := by
  rw [local_schmidt]; apply shape_sep
  all_goals have p0 := p.2.1; have p1 := p.2.2; have q0 := q.2.1; have q1 := q.2.2
  all_goals have pa : 0 ≤ lo p := by dsimp [lo]; linarith
  all_goals have qa : 0 ≤ lo q := by dsimp [lo]; linarith
  all_goals have pb : 0 ≤ hi p := by dsimp [hi]; linarith
  all_goals have qb : 0 ≤ hi q := by dsimp [hi]; linarith
  · unfold coeffA; positivity
  · unfold coeffB; positivity
  · unfold coeffB; positivity
  · unfold coeffA; positivity
  · positivity
  · have hp : (p : ℝ) ≤ hi p := by dsimp [hi]; linarith
    have hq : (q : ℝ) ≤ hi q := by dsimp [hi]; linarith
    have le (s t : ℝ) : (p : ℝ) * q * s ^ 2 ≤ coeffA p q s t := by
      unfold coeffA; have := mul_le_mul_of_nonneg_right (mul_le_mul hp hq q0 pb) (sq_nonneg s)
      linarith [mul_nonneg (mul_nonneg pa qa) (sq_nonneg t)]
    calc _ = ((p : ℝ) * q * s ^ 2) * ((p : ℝ) * q * t ^ 2) := by ring
         _ ≤ _ := mul_le_mul (le s t) (le t s) (by positivity) (by unfold coeffA; positivity)
  · have id : 16 * (coeffB p q s t * coeffB p q t s - ((p : ℝ) * q * s * t) ^ 2) =
        4 * s ^ 2 * t ^ 2 * (1 + (p : ℝ) * q) * (1 - 3 * (p : ℝ) * q) +
        (s ^ 2 - t ^ 2) ^ 2 * (1 - (p : ℝ) ^ 2) * (1 - (q : ℝ) ^ 2) := by
      unfold coeffB hi lo; ring
    have h₁ : 0 ≤ 1 - 3 * (p : ℝ) * q := by linarith
    have h₂ : 0 ≤ 1 - (p : ℝ) ^ 2 := by nlinarith [mul_nonneg p0 (sub_nonneg.mpr p1)]
    have h₃ : 0 ≤ 1 - (q : ℝ) ^ 2 := by nlinarith [mul_nonneg q0 (sub_nonneg.mpr q1)]
    have H : 0 ≤ 16 * (coeffB p q s t * coeffB p q t s - ((p : ℝ) * q * s * t) ^ 2) := by
      rw [id]; positivity
    linarith

private lemma all_psd (p q : P) (h : (p : ℝ) * q ≤ 1 / 3) {A : M B} (pos : A.PosSemidef) :
    localMap p q A ∈ sep := by
  have pure (u : B → ℂ) : localMap p q (proj u) ∈ sep := by
    obtain ⟨U, V, s, t, hs, ht, e⟩ := schmidt_form u
    rw [e, ← conj_proj, commute_local]; exact conj_sep _ _ (canonical_sep p q s t hs ht h)
  let S := HermitianMat.sqrt (⟨A, pos.isHermitian⟩ : HermitianMat B ℂ)
  have gram : S.mat * S.matᴴ = A := by
    rw [HermitianMat.conjTranspose_mat]
    exact HermitianMat.sqrt_sq (HermitianMat.zero_le_iff.mpr pos)
  have e : A = ∑ i, proj (S.mat.col i) := by
    rw [← gram]; ext i j; simp only [proj, Matrix.sum_apply, Matrix.mul_apply, vecMulVec_apply,
      conjTranspose_apply, col_apply, Pi.star_apply]
  rw [e, map_sum]; exact sep.sum_mem (fun i _ ↦ pure _)

-- The antisymmetric-vector partial-transpose witness is nonnegative on all product states.
private def witness (A : M B) : ℝ :=
  (A (0, 1) (0, 1) + A (1, 0) (1, 0) - A (0, 0) (1, 1) - A (1, 1) (0, 0)).re

private lemma witness_sep {A : M B} (h : A ∈ sep) : 0 ≤ witness A := by
  induction h using Submodule.span_induction with
  | mem X he =>
    obtain ⟨⟨ρ, σ⟩, rfl⟩ := he
    let v : B → ℂ := fun p ↦ !![0, 1;-1, 0] p.1 p.2
    have e := (Complex.nonneg_iff.mp
      ((ρ.psd.kronecker σ.psd.transpose).dotProduct_mulVec_nonneg v)).1
    simp [v, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kroneckerMap_apply, Complex.mul_re] at e
    dsimp [witness, pairMat, Matrix.kroneckerMap_apply]; simp only [Complex.mul_re]
    linarith only [e]
  | zero => simp [witness]
  | add x y _ _ hx hy => convert add_nonneg hx hy using 1; simp [witness]; ring
  | smul c x _ hx =>
    change 0 ≤ witness ((c : ℝ) • x)
    convert mul_nonneg c.2 hx using 1
    simp [witness, Matrix.smul_apply, Complex.real_smul, Complex.mul_re]; ring

private lemma bell_scale : proj (schmidt 1 1) = (2 : ℝ) • (MState.pure (Ket.MES Qubit)).m := by
  have root : (↑(Real.sqrt 2) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  ext ⟨i, j⟩ ⟨k, l⟩; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [proj, schmidt, MState.pure_apply, Ket.MES, Ket.apply, Matrix.smul_apply,
      Complex.real_smul, vecMulVec_apply, Q, Qubit] <;> field_simp <;> linear_combination root

/-- **Bell-state test for a pair of depolarizing channels.** For $p,q\in[0,1]$, the normalized
Bell state has separable output if and only if $pq\le1/3$.

Source: S. N. Filippov, T. Rybár and M. Ziman, *Local two-qubit entanglement-annihilating
channels*, Phys. Rev. A 85 (2012), no. 1, 012303, [DOI](https://doi.org/10.1103/PhysRevA.85.012303),
read in
[arXiv:1110.3757v1, §III, pp. 2–3](https://arxiv.org/pdf/1110.3757v1#page=2), Eqs. (2)–(3),
specialized to equal Schmidt weights and nonnegative retention probabilities. -/
public lemma bell_output_separable_iff (p q : Set.Icc (0 : ℝ) 1) :
    ((depolarize p⊗ᶜᵖdepolarize q) (MState.pure (Ket.MES Qubit))).IsSeparable ↔
      (p : ℝ) * q ≤ 1 / 3 := by
  constructor
  · intro h
    have hc : localMap p q (proj (schmidt 1 1)) ∈ sep := by
      rw [bell_scale, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul,
        ← RCLike.real_smul_eq_coe_smul]
      exact scale_mem 2 (by norm_num) ((sep_iff _).mp h)
    have w := witness_sep hc; rw [local_schmidt] at w
    simp [witness, shape, coeffA, coeffB, hi, lo, Matrix.single] at w
    linarith
  · intro h; apply (sep_iff _).mpr; exact all_psd p q h (MState.pure (Ket.MES Qubit)).psd

/-- **When two local qubit depolarizing channels destroy all entanglement.** For retention
probabilities $p,q$ in $[0,1]$, the output is separable for every two-qubit density state
if and only if $pq\le 1/3$. Equality is included.

Source: S. N. Filippov, T. Rybár and M. Ziman, *Local two-qubit entanglement-annihilating
channels*, Phys. Rev. A 85 (2012), no. 1, 012303, [DOI](https://doi.org/10.1103/PhysRevA.85.012303),
read in
[arXiv:1110.3757v1, §III, pp. 2–3](https://arxiv.org/pdf/1110.3757v1#page=2),
Eqs. (1)–(3) and the concluding paragraph of §III. The source allows retentions down to
$-1/3$; this is the nonnegative restriction. -/
public theorem all_outputs_separable_iff (p q : Set.Icc (0 : ℝ) 1) :
    (∀ ρ : MState (Qubit × Qubit), ((depolarize p⊗ᶜᵖdepolarize q) ρ).IsSeparable) ↔
      (p : ℝ) * q ≤ 1 / 3 := by
  constructor
  · exact fun h ↦ (bell_output_separable_iff p q).mp (h _)
  · intro h ρ; apply (sep_iff _).mpr; exact all_psd p q h ρ.psd

end PhyslibExt.QuantumInfo.LocalDepolarizing
