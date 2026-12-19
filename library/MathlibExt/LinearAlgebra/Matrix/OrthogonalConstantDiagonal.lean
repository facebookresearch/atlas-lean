/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Linarith

/-! # Orthogonal similarity to a constant diagonal

A rotation of two coordinates changes no other diagonal entry. Opposite signs allow one of
the two diagonal entries to be made zero without losing any existing zeros. Applied to the
trace-zero shift, this constructs an orthogonal basis with all diagonal entries equal.
-/

public section

open Finset

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- Columns of a rotation in coordinates i,j, with all other coordinate vectors fixed.
private def rotCol (i j : ι) (c s : ℝ) (k : ι) : ι → ℝ :=
  if k = i then Pi.single i c + Pi.single j s
  else if k = j then Pi.single i (-s) + Pi.single j c else Pi.single k 1

private lemma rotCol_dot {i j : ι} (hij : i ≠ j) (c s : ℝ) (hcs : c * c + s * s = 1)
    (k l : ι) : rotCol i j c s k ⬝ᵥ rotCol i j c s l = (1 : Matrix ι ι ℝ) k l := by
  simp only [rotCol, Matrix.one_apply]
  split_ifs <;> simp only [dotProduct_add, add_dotProduct, single_dotProduct,
    Pi.single_apply] <;> grind

private lemma rotate_pair (A : Matrix ι ι ℝ) {i j : ι} (hi : A i i < 0) (hj : 0 < A j j) :
    ∃ R : Matrix ι ι ℝ, R ∈ orthogonalGroup ι ℝ ∧ (Rᵀ * A * R) i i = 0 ∧
      ∀ k, k ≠ i → k ≠ j → (Rᵀ * A * R) k k = A k k := by
  have hij : i ≠ j := fun e ↦ by subst j; linarith
  let f (t : ℝ) := Real.cos t * (A i i * Real.cos t + A i j * Real.sin t) +
    Real.sin t * (A j i * Real.cos t + A j j * Real.sin t)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hπ : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hπ hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f 0) (f (Real.pi / 2)) by
      simpa [f] using And.intro hi.le hj.le)
  let c := Real.cos t
  let s := Real.sin t
  have hcs : c * c + s * s = 1 := by simpa only [sq] using Real.cos_sq_add_sin_sq t
  let R : Matrix ι ι ℝ := of fun l k ↦ rotCol i j c s k l
  have hR : R ∈ orthogonalGroup ι ℝ := by
    apply (mem_orthogonalGroup_iff' ι ℝ).mpr; ext k l
    change rotCol i j c s k ⬝ᵥ rotCol i j c s l = (1 : Matrix ι ι ℝ) k l
    exact rotCol_dot hij c s hcs k l
  have diag (k : ι) : (Rᵀ * A * R) k k = rotCol i j c s k ⬝ᵥ (A *ᵥ rotCol i j c s k) := by
    rw [Matrix.mul_assoc]; rfl
  refine ⟨R, hR, ?_, ?_⟩
  · rw [diag]; simp only [rotCol, ite_true, mulVec_add, add_dotProduct, single_dotProduct,
      Pi.add_apply, mulVec_apply, dotProduct_single, row_apply]
    exact ht
  · intro k hki hkj; rw [diag]; simp [rotCol, hki, hkj, single_dotProduct]

private noncomputable abbrev supportDiag (A : Matrix ι ι ℝ) := univ.filter fun i ↦ A i i ≠ 0

private lemma hollow (A : Matrix ι ι ℝ) (hA : A.trace = 0) :
    ∃ U : Matrix ι ι ℝ, U ∈ orthogonalGroup ι ℝ ∧ ∀ k, (Uᵀ * A * U) k k = 0 := by
  classical
  by_cases hall : ∀ i, A i i = 0
  · exact ⟨1, one_mem _, by simpa using hall⟩
  have ht : ∑ k, A k k = 0 := hA
  obtain ⟨i, hi⟩ : ∃ i, A i i < 0 := by
    by_contra! hn
    exact hall fun i ↦ (sum_eq_zero_iff_of_nonneg (fun k _ ↦ hn k)).mp ht i (mem_univ _)
  obtain ⟨j, hj⟩ : ∃ j, 0 < A j j := by
    by_contra! hn
    exact hall fun i ↦ (sum_eq_zero_iff_of_nonpos (fun k _ ↦ hn k)).mp ht i (mem_univ _)
  obtain ⟨R, hR, hi', hrest⟩ := rotate_pair A hi hj
  let B := Rᵀ * A * R
  have hB : B.trace = 0 := by
    dsimp [B]; rw [trace_mul_cycle, (mem_orthogonalGroup_iff ι ℝ).mp hR, Matrix.one_mul, hA]
  have hsub : supportDiag B ⊆ (supportDiag A).erase i := by
    intro k hk
    have hn : B k k ≠ 0 := (mem_filter.mp hk).2
    have hki : k ≠ i := fun e ↦ by subst k; exact hn hi'
    refine mem_erase.mpr ⟨hki, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    by_cases hkj : k = j
    · subst k; exact hj.ne'
    · simpa only [B, hrest k hki hkj] using hn
  have decrease : (supportDiag B).card < (supportDiag A).card :=
    (card_le_card hsub).trans_lt (card_erase_lt_of_mem (mem_filter.mpr ⟨mem_univ _, hi.ne⟩))
  obtain ⟨V, hV, hv⟩ := hollow B hB
  refine ⟨R * V, mul_mem hR hV, fun k ↦ ?_⟩
  simpa only [transpose_mul, Matrix.mul_assoc, B] using hv k
termination_by (supportDiag A).card

/-- **Orthogonal similarity to a constant diagonal.**
Every nonempty real square matrix $A$ of order $n$ has an orthogonal change of basis $U$ for
which every diagonal entry of $U^{\mathsf T}AU$ is $\operatorname{tr}(A)/n$. No symmetry of
$A$ is required.

Source: T. Damm and H. Faßbender, *Simultaneous Hollowization, Joint Numerical Range, and
Stabilization by Noise*, SIAM Journal on Matrix Analysis and Applications 41 (2020), 637–656
(https://doi.org/10.1137/19M1294265), read in arXiv:1910.08813v2
(https://arxiv.org/pdf/1910.08813v2), §2, Lemma 2(b) and Corollary 3, p. 3. -/
theorem exists_orthogonal_conj_const_diagonal [Nonempty ι] (A : Matrix ι ι ℝ) :
    ∃ U : Matrix ι ι ℝ, U ∈ orthogonalGroup ι ℝ ∧
      ∀ i, (Uᵀ * A * U) i i = A.trace / Fintype.card ι := by
  let d := A.trace / Fintype.card ι
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht : (A - d • 1).trace = 0 := by
    rw [trace_sub, trace_smul, trace_one]; dsimp [d]; field_simp; ring
  obtain ⟨U, hU, hu⟩ := hollow (A - d • 1) ht
  refine ⟨U, hU, fun i ↦ ?_⟩
  have h := hu i
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    (mem_orthogonalGroup_iff' ι ℝ).mp hU, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq,
    smul_eq_mul, mul_one] at h
  exact sub_eq_zero.mp h

end Matrix
