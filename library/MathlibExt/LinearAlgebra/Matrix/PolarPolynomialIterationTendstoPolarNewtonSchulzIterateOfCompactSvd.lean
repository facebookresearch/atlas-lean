/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Instances.Matrix
public import MathlibExt.LinearAlgebra.Matrix.Factorizations.Polar
public import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIteration
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Convergence of the cubic Newton–Schulz iteration

The scalar iteration converges to one from the positive basin $(0,\sqrt 3)$.
If `X = U * diagonal s * Vᵀ`, where `U` and `V` have orthonormal columns and every `s i`
lies in $(0,\sqrt 3)$, then the Newton–Schulz iterates of `X` converge to the polar factor
`X.polarFactor`, which equals `U * Vᵀ`. This includes the case where the number of columns
`r` is zero.

Outside the sufficient interval, we exhibit one scalar orbit that reaches $1$ in two steps
and another that converges to $-1$. Both examples are deduced here from the cubic.

## References

* [J. Bernstein and L. Newhouse, *Old Optimizer, New Norm: An Anthology*
  (Appendix A, equations (36)–(37))][bernstein2024oldoptimizer] for the cubic and its
  sufficient convergence interval.
* [N. Amsel, D. Persson, C. Musco and R. M. Gower, *The Polar Express: Optimal Matrix Sign
  Methods and Their Application to the Muon Algorithm* (§2)][amsel2026polarexpress] for
  the action of odd polynomials on singular values.
-/

namespace Matrix

open Filter Function Set
open scoped Topology

private lemma newtonSchulz_tendsto_of_mem_Ioc (x : ℝ) (hx : x ∈ Ioc 0 1) :
    Tendsto (fun k : ℕ => (polarNewtonSchulzScalar^[k]) x) atTop (𝓝 1) := by
  have hsqrt : (1 : ℝ) < Real.sqrt 3 := by
    exact (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr (by norm_num)
  have hmem (k : ℕ) : (polarNewtonSchulzScalar^[k]) x ∈ Ioc 0 1 := by
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [iterate_succ_apply']
      exact polarNewtonSchulzScalar_mem_Ioc ih.1 (ih.2.trans_lt hsqrt)
  have hmono : Monotone (fun k : ℕ => (polarNewtonSchulzScalar^[k]) x) := by
    apply monotone_nat_of_le_succ
    intro k
    rw [iterate_succ_apply']
    obtain hlt | heq := lt_or_eq_of_le (hmem k).2
    · exact (lt_polarNewtonSchulzScalar (hmem k).1 hlt).le
    · simp only [heq, polarNewtonSchulzScalar_one, le_refl]
  have hbdd : BddAbove (range fun k : ℕ => (polarNewtonSchulzScalar^[k]) x) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (hmem k).2
  let l : ℝ := ⨆ k : ℕ, (polarNewtonSchulzScalar^[k]) x
  have ht : Tendsto (fun k : ℕ => (polarNewtonSchulzScalar^[k]) x) atTop (𝓝 l) :=
    tendsto_atTop_ciSup hmono hbdd
  have hlpos : 0 < l := hx.1.trans_le (by simpa using hmono.ge_of_tendsto ht 0)
  have hlle : l ≤ 1 := le_of_tendsto ht (Eventually.of_forall fun k => (hmem k).2)
  have hc : Continuous polarNewtonSchulzScalar :=
    ((continuous_const.mul continuous_id).sub (continuous_id.pow 3)).div_const 2
  have hfixed : polarNewtonSchulzScalar l = l := isFixedPt_of_tendsto_iterate ht hc.continuousAt
  have hl : l = 1 := by
    by_contra hne
    have hlt := lt_of_le_of_ne hlle hne
    have hinc := lt_polarNewtonSchulzScalar hlpos hlt
    rw [hfixed] at hinc
    exact (lt_irrefl l) hinc
  simpa only [hl] using ht

private lemma newtonSchulz_tendsto_of_mem_Ioo (x : ℝ) (hx : x ∈ Ioo 0 (Real.sqrt 3)) :
    Tendsto (fun k : ℕ => (polarNewtonSchulzScalar^[k]) x) atTop (𝓝 1) := by
  have ht := newtonSchulz_tendsto_of_mem_Ioc (polarNewtonSchulzScalar x)
    (polarNewtonSchulzScalar_mem_Ioc hx.1 hx.2)
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [Nat.add_comm, iterate_succ_apply] using ht

/-- The interval $(0,\sqrt 3)$ is sufficient, not necessary, for the scalar cubic iteration
to converge to $1$. An initial $x>\sqrt 3$ with $x^3-3x-4=0$ maps to $-2$ and then to $1$.
In contrast, $9/5$ maps to $-27/125$ and converges to $-1$, by oddness and the positive basin.
Both examples follow from the scalar Newton–Schulz formula. -/
public theorem polarNewtonSchulzScalar_outside_basin :
    (∃ x : ℝ, Real.sqrt 3 < x ∧ x ^ 3 - 3 * x - 4 = 0 ∧
      polarNewtonSchulzScalar x = -2 ∧ (polarNewtonSchulzScalar^[2]) x = 1) ∧
    Tendsto (fun k : ℕ => (polarNewtonSchulzScalar^[k]) (9 / 5)) atTop (𝓝 (-1 : ℝ)) := by
  constructor
  · have hc : Continuous polarNewtonSchulzScalar :=
      ((continuous_const.mul continuous_id).sub (continuous_id.pow 3)).div_const 2
    obtain ⟨x, hx, hstep⟩ := intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 3) hc.continuousOn
      (show (-2 : ℝ) ∈ Icc (polarNewtonSchulzScalar 3) (polarNewtonSchulzScalar 2) by
        norm_num [mem_Icc, polarNewtonSchulzScalar])
    have hsqrt : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    refine ⟨x, hsqrt.trans_le hx.1, ?_, hstep, ?_⟩
    · unfold polarNewtonSchulzScalar at hstep
      linarith only [hstep]
    · change polarNewtonSchulzScalar (polarNewtonSchulzScalar x) = 1
      rw [hstep]
      norm_num [polarNewtonSchulzScalar]
  · have hpos := newtonSchulz_tendsto_of_mem_Ioc (27 / 125) (by norm_num [mem_Ioc])
    have hneg : Function.Commute polarNewtonSchulzScalar Neg.neg := polarNewtonSchulzScalar_neg
    apply (tendsto_add_atTop_iff_nat 1).mp
    change Tendsto (fun k : ℕ => (polarNewtonSchulzScalar^[k]) (polarNewtonSchulzScalar (9 / 5)))
      atTop _
    rw [show polarNewtonSchulzScalar (9 / 5) = -(27 / 125) by norm_num [polarNewtonSchulzScalar]]
    exact hpos.neg.congr fun k => (hneg.iterate_left k (27 / 125)).symm

private lemma newtonSchulz_tendsto_compact_product {m n r : ℕ}
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (s : Fin r → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hs : ∀ i, s i ∈ Ioo 0 (Real.sqrt 3)) :
    Tendsto (fun k : ℕ => (polarNewtonSchulz^[k]) (U * diagonal s * Vᵀ))
      atTop (𝓝 (U * Vᵀ)) := by
  have ht : Tendsto (fun k : ℕ => fun i => (polarNewtonSchulzScalar^[k]) (s i))
      atTop (𝓝 (fun _ : Fin r => (1 : ℝ))) :=
    tendsto_pi_nhds.mpr fun i => newtonSchulz_tendsto_of_mem_Ioo (s i) (hs i)
  have hc : Continuous (fun d : Fin r → ℝ => U * diagonal d * Vᵀ) :=
    (continuous_const.matrix_mul continuous_id.matrix_diagonal).matrix_mul continuous_const
  simpa only [Function.comp_def, diagonal_one, Matrix.mul_one,
    polarNewtonSchulz_iterate_factorization U V s hU hV] using hc.tendsto _ |>.comp ht

/-- For real rectangular matrices `U` and `V` with orthonormal columns and strictly positive
singular values `s`, the canonical polar factor of the compact factorization
`U * diagonal s * Vᵀ` is `U * Vᵀ`. The rank-zero case is included by allowing `r = 0`.

Source: derived here. -/
public lemma polarFactor_compact_svd {m n r : ℕ}
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (s : Fin r → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hs : ∀ i, 0 < s i) : (U * diagonal s * Vᵀ).polarFactor = U * Vᵀ := by
  let X := U * diagonal s * Vᵀ
  have hX : X = U * diagonal s * Vᵀ := rfl
  let h := MathlibExt.LinearAlgebra.Matrix.RealSVDWanted.real_singular_value_decomposition m n X
  let A := h.choose
  let B := h.choose_spec.choose
  let σ := h.choose_spec.choose_spec.choose
  let D : Matrix (Fin m) (Fin n) ℝ := of fun i j => if i.val = j.val then σ j else 0
  have hspec : (∀ j, 0 ≤ σ j) ∧ (∀ j, m ≤ j.val → σ j = 0) ∧
      A ∈ orthogonalGroup (Fin m) ℝ ∧ B ∈ orthogonalGroup (Fin n) ℝ ∧
      X = A * D * Bᵀ := h.choose_spec.choose_spec.choose_spec
  obtain ⟨hσ, hzero, hA, hB, hdecomp⟩ := hspec
  have hAtA := (mem_orthogonalGroup_iff' (Fin m) ℝ).mp hA
  have hBtB := (mem_orthogonalGroup_iff' (Fin n) ℝ).mp hB
  have hBBt := (mem_orthogonalGroup_iff (Fin n) ℝ).mp hB
  have hD : Dᵀ * D = diagonal (fun j => σ j ^ 2) := by
    ext i j
    simp only [D, Matrix.mul_apply, transpose_apply, of_apply, diagonal_apply]
    by_cases hij : i = j
    · subst j
      by_cases hi : i.val < m
      · rw [Finset.sum_eq_single (⟨i.val, hi⟩ : Fin m)]
        · simp [pow_two]
        · intro k _ hk
          have hki : k.val ≠ i.val := fun he => hk (Fin.ext he)
          simp [hki]
        · simp
      · have hki (k : Fin m) : k.val ≠ i.val := fun he => hi (he ▸ k.isLt)
        simp [hki, hzero i (Nat.le_of_not_gt hi)]
    · have hv : i.val ≠ j.val := fun he => hij (Fin.ext he)
      rw [ite_eq_right hij]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hki : k.val = i.val
      · simp [hki, hv]
      · simp [hki]
  have hgram : Xᵀ * X = B * diagonal (fun j => σ j ^ 2) * Bᵀ := by
    rw [hdecomp, transpose_mul, transpose_mul, transpose_transpose]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ A, hAtA, Matrix.one_mul]
    rw [← Matrix.mul_assoc Dᵀ D, hD]
  have hcompact : Xᵀ * X = V * diagonal (fun i => s i ^ 2) * Vᵀ := by
    rw [hX, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]
    rw [← Matrix.mul_assoc (diagonal s) (diagonal s), diagonal_mul_diagonal]
    simp only [pow_two]
  have hsquares : diagonal (fun i => s i ^ 2) * (Vᵀ * B) =
      (Vᵀ * B) * diagonal (fun j => σ j ^ 2) := by
    calc
      _ = Vᵀ * (Xᵀ * X) * B := by
        rw [hcompact]
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul]
      _ = _ := by
        rw [hgram]
        simp only [Matrix.mul_assoc, hBtB, Matrix.mul_one]
  have hcancel : diagonal s * (Vᵀ * B) * diagonal (fun j => (σ j)⁻¹) = Vᵀ * B := by
    ext i j
    have hij := congr(($hsquares) i j)
    simp only [diagonal_mul, mul_diagonal] at hij ⊢
    by_cases hz : (Vᵀ * B) i j = 0
    · simp [hz]
    have heq : s i = σ j :=
      (sq_eq_sq₀ (hs i).le (hσ j)).mp
        (mul_right_cancel₀ hz (hij.trans (mul_comm _ _)))
    rw [← heq]
    calc
      s i * (Vᵀ * B) i j * (s i)⁻¹ = (s i * (s i)⁻¹) * (Vᵀ * B) i j := by ring
      _ = (Vᵀ * B) i j := by rw [mul_inv_cancel₀ (hs i).ne', one_mul]
  have hmask : D * diagonal (fun j => (σ j)⁻¹) =
      (of fun (i : Fin m) (j : Fin n) =>
        if i.val = j.val then (if 0 < σ j then 1 else 0) else 0) := by
    ext i j
    rw [mul_diagonal]
    by_cases hij : i.val = j.val
    · by_cases hj : 0 < σ j
      · simp [D, hij, hj, hj.ne']
      · have hz : σ j = 0 := le_antisymm (le_of_not_gt hj) (hσ j)
        simp [D, hij, hz]
    · simp [D, hij]
  change A * (of fun (i : Fin m) (j : Fin n) =>
        if i.val = j.val then (if 0 < σ j then 1 else 0) else 0) * Bᵀ = _
  calc
    _ = X * B * diagonal (fun j => (σ j)⁻¹) * Bᵀ := by
      rw [hdecomp, ← hmask]
      simp only [Matrix.mul_assoc, hBtB, Matrix.one_mul]
    _ = U * (diagonal s * (Vᵀ * B) * diagonal (fun j => (σ j)⁻¹)) * Bᵀ := by
      rw [hX]
      simp only [Matrix.mul_assoc]
    _ = U * (Vᵀ * B) * Bᵀ := by rw [hcancel]
    _ = U * Vᵀ := by simp only [Matrix.mul_assoc, hBBt, Matrix.mul_one]

/-- Convergence of the cubic Newton–Schulz iteration from a compact SVD with every positive
singular value in $(0,\sqrt 3)$. This is a sufficient basin, not a claim of third-order convergence.
The rank-zero case is included by allowing `r = 0`.
See Bernstein–Newhouse, arXiv:2409.20325v2, Appendix A, equations (36)–(37), for the cubic
iteration and its convergence interval. Here the positive basin is applied to a compact SVD. -/
public theorem tendsto_polarNewtonSchulz_iterate_of_compact_svd {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (s : Fin r → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hX : X = U * diagonal s * Vᵀ) (hs : ∀ i, s i ∈ Ioo 0 (Real.sqrt 3)) :
    Tendsto (fun k : ℕ => (polarNewtonSchulz^[k]) X) atTop (𝓝 X.polarFactor)
    := by
  rw [hX, polarFactor_compact_svd U V s hU hV (fun i => (hs i).1)]
  exact newtonSchulz_tendsto_compact_product U V s hU hV hs

end Matrix
