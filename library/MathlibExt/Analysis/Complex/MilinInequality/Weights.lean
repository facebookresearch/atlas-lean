/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonnegative decreasing weights for Milin's inequality

For a natural number `N` we construct functions `τ 1, …, τ N` of the time `t > 0`, decreasing,
nonnegative and with limits `N, N - 1, …, 1` at `t = 0`, which solve the linear system
`τ k - τ (k + 1) = -(τ k)' / k - (τ (k + 1))' / (k + 1)` with `τ (N + 1) = 0`. They are the weights
that make a quadratic functional of the logarithmic coefficients monotone along the steps of
`MathlibExt.Analysis.Complex.MilinInequality.Bounded`.

## Main definitions and results

* `MathlibExt.Analysis.Complex.MilinInequality.IsMilinWeights`: the properties of the weights `τ`
  and of the functions `a k = -(τ k)' / k`.
* `MathlibExt.Analysis.Complex.MilinInequality.exists_isMilinWeights`: they exist for every `N`.

## Implementation notes

The only delicate point is the sign of `a k`. Let `J` be the antisymmetric tridiagonal matrix of
size `N + 1` whose entry in position `(j + 1, j)` is `√((j + 1) (N - j))`, and let `R φ` be the
orthogonal matrix `exp (φ J)`. We take `a k = ∑ i, (R φ) i (i + k) ^ 2`, a sum of squares, at the
angle `φ` with `sin φ = exp (-t / 2)`, and `τ k = ∑ m ≥ k, (a m + a (m + 1))`. The differential
equation follows from the commutation relations of `J` with the diagonal matrix of the weights
`2 j - N`, and the values at `t = 0` from `R (π / 2)`, whose only nonzero entries are `±1` on the
antidiagonal.

Weights of this kind are classical in this subject and usually named after L. de Branges. No source
was read for this file: the formulation, the construction and the proofs are derived here.
-/

@[expose] public section

open Filter Topology Finset Matrix

namespace MathlibExt.Analysis.Complex.MilinInequality

/-- **Milin weights.** Let $N$ be a natural number and let $\tau_k$ and $a_k$, for each natural
number $k$, be real functions of a real variable $t$. They are Milin weights for $N$ when all of the
following hold.

* For every $k$, $\tau_k$ is twice continuously differentiable on $t > 0$, and $\tau_k(t) \ge 0$
  and $a_k(t) \ge 0$ for every $t > 0$.
* For $1 \le k \le N$ and $t > 0$, $\tau_k'(t) = -k\,a_k(t)$ and
  $\tau_k(t) - \tau_{k+1}(t) = a_k(t) + a_{k+1}(t)$.
* $\tau_{N+1}(t) = a_{N+1}(t) = 0$ for every real $t$.
* For $1 \le k \le N$, $\tau_k(t) \to N + 1 - k$ as $t$ decreases to $0$.

Source: weights of this kind are classical and usually named after L. de Branges; no source was
read, and this formulation is derived here. -/
structure IsMilinWeights (N : ℕ) (τ a : ℕ → ℝ → ℝ) : Prop where
  /-- Each weight is twice continuously differentiable on `t > 0`. -/
  contDiffOn : ∀ k, ContDiffOn ℝ 2 (τ k) (Set.Ioi 0)
  /-- The decay rates are nonnegative. -/
  rate_nonneg : ∀ k, ∀ t : ℝ, 0 < t → 0 ≤ a k t
  /-- The weights are nonnegative. -/
  weight_nonneg : ∀ k, ∀ t : ℝ, 0 < t → 0 ≤ τ k t
  /-- The weight `τ k` decreases at the rate `k * a k`. -/
  hasDerivAt : ∀ k ∈ Icc 1 N, ∀ t : ℝ, 0 < t → HasDerivAt (τ k) (-(k * a k t)) t
  /-- Consecutive weights differ by the sum of their rates. -/
  sub_eq : ∀ k ∈ Icc 1 N, ∀ t : ℝ, 0 < t → τ k t - τ (k + 1) t = a k t + a (k + 1) t
  /-- The weight after the last one vanishes. -/
  weight_top : ∀ t, τ (N + 1) t = 0
  /-- The rate after the last one vanishes. -/
  rate_top : ∀ t, a (N + 1) t = 0
  /-- The initial values are `N, N - 1, …, 1`. -/
  tendsto : ∀ k ∈ Icc 1 N, Tendsto (τ k) (𝓝[>] 0) (𝓝 ((N : ℝ) + 1 - k))

section Rotation

variable (n : ℕ)

/-- The matrix that raises the index by one, with the entries of the ladder operator of the
representation of `SU(2)` of dimension `n + 1`. -/
private noncomputable def raise : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => if (i : ℕ) = j + 1 then √(((j : ℝ) + 1) * (n - j)) else 0

/-- The weight of the index `j`. -/
private noncomputable def wt (j : Fin (n + 1)) : ℝ := 2 * (j : ℝ) - n

/-- The antisymmetric generator of the rotations. -/
private noncomputable def gen : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := raise n - (raise n)ᵀ

/-- The symmetric companion of `gen`. -/
private noncomputable def symm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := raise n + (raise n)ᵀ

/-- The rotation matrix `exp (φ J)`, with `J` the generator `gen n`. -/
private noncomputable def rot (φ : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  NormedSpace.exp (φ • gen n)

private theorem wt_comm_raise :
    diagonal (wt n) * raise n - raise n * diagonal (wt n) = 2 • raise n := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, raise,
    Matrix.of_apply, wt]
  split_ifs with h
  · rw [h]; push_cast; simp only [nsmul_eq_mul]; push_cast; ring
  · simp

private theorem wt_comm_raise_transpose :
    diagonal (wt n) * (raise n)ᵀ - (raise n)ᵀ * diagonal (wt n) = -(2 • (raise n)ᵀ) := by
  have h := congrArg Matrix.transpose (wt_comm_raise n)
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.transpose_smul] at h
  rw [← h]; abel

private theorem raise_comm : raise n * (raise n)ᵀ - (raise n)ᵀ * raise n = diagonal (wt n) := by
  ext i j
  have hsq : ∀ l : Fin (n + 1), √(((l : ℝ) + 1) * (n - l)) * √(((l : ℝ) + 1) * (n - l)) =
      ((l : ℝ) + 1) * (n - l) := by
    intro l
    have hl : (l : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp l.2
    exact Real.mul_self_sqrt (mul_nonneg (by positivity) (by linarith))
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, raise, Matrix.of_apply,
    Matrix.diagonal_apply, wt]
  by_cases hij : i = j
  · subst hij
    have e1 : (∑ l : Fin (n + 1), (if (i : ℕ) = l + 1 then √(((l : ℝ) + 1) * (n - l)) else 0) *
        (if (i : ℕ) = l + 1 then √(((l : ℝ) + 1) * (n - l)) else 0)) = (i : ℝ) * (n - i + 1) := by
      rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
      · rw [Finset.sum_eq_zero]
        · rw [h0]; simp
        · intro l _
          rw [ite_eq_right (by omega)]; simp
      · have hi := i.2
        rw [Finset.sum_eq_single (⟨(i : ℕ) - 1, by omega⟩ : Fin (n + 1))]
        · have h1 : (i : ℕ) = (i : ℕ) - 1 + 1 := by omega
          simp only [ite_eq_left h1]
          have hq := hsq ⟨(i : ℕ) - 1, by omega⟩
          simp only at hq
          rw [hq]
          have h2 : (((i : ℕ) - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
            rw [Nat.cast_sub h0]; simp
          rw [h2]; ring
        · intro l _ hl
          rw [ite_eq_right]; · simp
          intro h; apply hl; ext; simp; omega
        · intro h; exact absurd (Finset.mem_univ _) h
    have e2 : (∑ l : Fin (n + 1), (if (l : ℕ) = i + 1 then √(((i : ℝ) + 1) * (n - i)) else 0) *
        (if (l : ℕ) = i + 1 then √(((i : ℝ) + 1) * (n - i)) else 0)) = ((i : ℝ) + 1) * (n - i) := by
      by_cases hn : (i : ℕ) = n
      · rw [Finset.sum_eq_zero]
        · rw [hn]; simp
        · intro l _
          have := l.2
          rw [ite_eq_right (by omega)]; simp
      · have hi := i.2
        rw [Finset.sum_eq_single (⟨(i : ℕ) + 1, by omega⟩ : Fin (n + 1))]
        · simp [hsq]
        · intro l _ hl
          rw [ite_eq_right]; · simp
          intro h; apply hl; ext; simp; omega
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [e1, e2, ite_eq_left rfl]; ring
  · have e1 : (∑ l : Fin (n + 1), (if (i : ℕ) = l + 1 then √(((l : ℝ) + 1) * (n - l)) else 0) *
        (if (j : ℕ) = l + 1 then √(((l : ℝ) + 1) * (n - l)) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      split_ifs with h1 h2
      · exact absurd (Fin.ext (h1.trans h2.symm)) hij
      all_goals simp
    have e2 : (∑ l : Fin (n + 1), (if (l : ℕ) = i + 1 then √(((i : ℝ) + 1) * (n - i)) else 0) *
        (if (l : ℕ) = j + 1 then √(((j : ℝ) + 1) * (n - j)) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      split_ifs with h1 h2
      · exact absurd (Fin.ext (by omega)) hij
      all_goals simp
    rw [e1, e2, ite_eq_right hij]; simp

private theorem gen_transpose : (gen n)ᵀ = -gen n := by
  simp [gen, Matrix.transpose_sub]

private theorem gen_comm_wt :
    gen n * diagonal (wt n) - diagonal (wt n) * gen n = -(2 • symm n) := by
  have h1 := wt_comm_raise n
  have h2 := wt_comm_raise_transpose n
  have : gen n * diagonal (wt n) - diagonal (wt n) * gen n =
      -(diagonal (wt n) * raise n - raise n * diagonal (wt n)) +
      (diagonal (wt n) * (raise n)ᵀ - (raise n)ᵀ * diagonal (wt n)) := by
    simp only [gen]; noncomm_ring
  rw [this, h1, h2, symm]; module

private theorem gen_comm_symm : gen n * symm n - symm n * gen n = 2 • diagonal (wt n) := by
  rw [← raise_comm n]
  simp only [gen, symm]; noncomm_ring

private theorem rot_transpose (φ : ℝ) : (rot n φ)ᵀ = rot n (-φ) := by
  rw [rot, ← Matrix.exp_transpose, Matrix.transpose_smul, gen_transpose, rot]; simp

private theorem rot_mul_transpose (φ : ℝ) : rot n φ * (rot n φ)ᵀ = 1 := by
  rw [rot_transpose, rot, rot, ← Matrix.exp_add_of_commute]
  · simp
  · exact (Commute.refl (gen n)).smul_left _ |>.smul_right _

private theorem rot_transpose_mul (φ : ℝ) : (rot n φ)ᵀ * rot n φ = 1 := by
  rw [rot_transpose, rot, rot, ← Matrix.exp_add_of_commute]
  · simp
  · exact (Commute.refl (gen n)).smul_left _ |>.smul_right _

private theorem rot_zero : rot n 0 = 1 := by simp [rot]

section
open scoped Matrix.Norms.Operator

private theorem hasDerivAt_rot (φ : ℝ) : HasDerivAt (rot n) (rot n φ * gen n) φ :=
  hasDerivAt_exp_smul_const (gen n) φ

private theorem contDiff_rot_apply (i j : Fin (n + 1)) (m : ℕ) :
    ContDiff ℝ m (fun φ => rot n φ i j) := by
  have h : ContDiff ℝ m (rot n) := by
    rw [contDiff_iff_contDiffAt]
    intro φ
    have h1 : AnalyticAt ℝ (NormedSpace.exp : Matrix (Fin (n+1)) (Fin (n+1)) ℝ → _) (φ • gen n) :=
      NormedSpace.exp_analytic _
    have h2 : ContDiffAt ℝ m (fun φ : ℝ => φ • gen n) φ := by fun_prop
    exact h1.contDiffAt.comp φ h2
  exact ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff).comp h

private theorem hasDerivAt_rot_apply (i j : Fin (n + 1)) (φ : ℝ) :
    HasDerivAt (fun φ => rot n φ i j) ((rot n φ * gen n) i j) φ :=
  ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt φ
    (hasDerivAt_rot n φ))

/-- The rotation turns the diagonal weight matrix into a combination of itself and `symm n`. -/
private theorem wt_mul_rot (φ : ℝ) : diagonal (wt n) * rot n φ =
    rot n φ * (Real.cos (2 * φ) • diagonal (wt n) + Real.sin (2 * φ) • symm n) := by
  set V : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun φ =>
    Real.cos (2 * φ) • diagonal (wt n) + Real.sin (2 * φ) • symm n with hV
  have hV' : ∀ φ, HasDerivAt V
      ((-Real.sin (2 * φ) * 2) • diagonal (wt n) + (Real.cos (2 * φ) * 2) • symm n) φ := by
    intro φ
    have h2 : HasDerivAt (fun φ : ℝ => 2 * φ) 2 φ := by
      simpa using (hasDerivAt_id φ).const_mul 2
    exact ((h2.cos.smul_const _).add (h2.sin.smul_const _))
  have hT : ∀ φ, HasDerivAt (fun φ => rot n (-φ)) (-(gen n * rot n (-φ))) φ := by
    intro φ
    have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (gen n) (-φ)
    have h2 := h1.scomp φ (hasDerivAt_neg φ)
    rw [neg_one_smul] at h2
    exact h2
  have hW : ∀ φ, HasDerivAt (fun φ => rot n φ * V φ * rot n (-φ)) 0 φ := by
    intro φ
    have h := ((hasDerivAt_rot n φ).mul (hV' φ)).mul (hT φ)
    have e1 := gen_comm_wt n
    have e2 := gen_comm_symm n
    have : (rot n φ * gen n * V φ + rot n φ *
        ((-Real.sin (2 * φ) * 2) • diagonal (wt n) + (Real.cos (2 * φ) * 2) • symm n)) *
        rot n (-φ) + (rot n * V) φ * -(gen n * rot n (-φ)) =
        rot n φ * (Real.cos (2 * φ) • (gen n * diagonal (wt n) - diagonal (wt n) * gen n) +
          Real.sin (2 * φ) • (gen n * symm n - symm n * gen n) +
          ((-Real.sin (2 * φ) * 2) • diagonal (wt n) + (Real.cos (2 * φ) * 2) • symm n)) *
          rot n (-φ) := by
      simp only [hV, Pi.mul_apply, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc,
        mul_smul_comm, smul_sub, mul_neg, mul_assoc]
      abel
    rw [this, e1, e2] at h
    have h0 : Real.cos (2 * φ) • -(2 • symm n) + Real.sin (2 * φ) • (2 • diagonal (wt n)) +
        ((-Real.sin (2 * φ) * 2) • diagonal (wt n) + (Real.cos (2 * φ) * 2) • symm n) = 0 := by
      module
    rw [h0, mul_zero, zero_mul] at h
    exact h
  have hconst : ∀ φ, rot n φ * V φ * rot n (-φ) = diagonal (wt n) := by
    intro φ
    have h := is_const_of_deriv_eq_zero (f := fun φ => rot n φ * V φ * rot n (-φ))
      (fun φ => (hW φ).differentiableAt) (fun φ => (hW φ).deriv) φ 0
    simpa [hV, rot_zero] using h
  calc diagonal (wt n) * rot n φ = rot n φ * V φ * rot n (-φ) * rot n φ := by rw [hconst φ]
    _ = rot n φ * V φ := by
      rw [mul_assoc _ (rot n (-φ)), ← rot_transpose, rot_transpose_mul, mul_one]

end

private theorem gen_rev (i j : Fin (n + 1)) : gen n (Fin.rev i) (Fin.rev j) = gen n j i := by
  have key : ∀ i j : Fin (n + 1), raise n (Fin.rev i) (Fin.rev j) = raise n j i := by
    intro i j
    have hi := i.2
    have hj := j.2
    simp only [raise, Matrix.of_apply, Fin.val_rev]
    by_cases h : (j : ℕ) = i + 1
    · rw [ite_eq_left (by omega), ite_eq_left h]
      have h1 : ((n + 1 - ((j : ℕ) + 1) : ℕ) : ℝ) = n - (i + 1) := by
        rw [Nat.cast_sub (by omega), h]; push_cast; ring
      rw [h1]; congr 1; ring
    · rw [ite_eq_right (by omega), ite_eq_right h]
  simp only [gen, Matrix.sub_apply, Matrix.transpose_apply, key]

open scoped Matrix.Norms.Operator in
private theorem rot_rev (φ : ℝ) (i j : Fin (n + 1)) :
    rot n φ (Fin.rev i) (Fin.rev j) = rot n φ j i := by
  have hc : Continuous (Matrix.reindexAlgEquiv ℝ ℝ (Fin.revPerm (n := n + 1))) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact continuous_id.matrix_elem (Fin.revPerm.symm i) (Fin.revPerm.symm j)
  have h := NormedSpace.map_exp (Matrix.reindexAlgEquiv ℝ ℝ (Fin.revPerm (n := n + 1))) hc
    (φ • gen n)
  have h2 : Matrix.reindexAlgEquiv ℝ ℝ (Fin.revPerm (n := n + 1)) (φ • gen n) =
      (φ • gen n)ᵀ := by
    ext i j
    simp [gen_rev]
  rw [h2] at h
  exact congrFun (congrFun (h.trans (Matrix.exp_transpose (φ • gen n))) i) j

/-- The sum of the entries `F i j` with `j = i + k`. -/
private def diagSum (k : ℕ) (F : Fin (n + 1) → Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if (j : ℕ) = (i : ℕ) + k then F i j else 0

variable {n}

private theorem diagSum_congr {k : ℕ} {F G : Fin (n + 1) → Fin (n + 1) → ℝ}
    (h : ∀ i j : Fin (n + 1), (j : ℕ) = i + k → F i j = G i j) : diagSum n k F = diagSum n k G := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · exact h i j hij
  · rfl

private theorem diagSum_add (k : ℕ) (F G : Fin (n + 1) → Fin (n + 1) → ℝ) :
    diagSum n k (fun i j => F i j + G i j) = diagSum n k F + diagSum n k G := by
  simp only [diagSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

private theorem diagSum_mul (k : ℕ) (c : ℝ) (F : Fin (n + 1) → Fin (n + 1) → ℝ) :
    diagSum n k (fun i j => c * F i j) = c * diagSum n k F := by
  simp only [diagSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

variable (n)

/-- The sum of the squares of the entries `(i, i + k)` of the rotation matrix. -/
private noncomputable def sqSum (φ : ℝ) (k : ℕ) : ℝ := diagSum n k fun i j => rot n φ i j ^ 2

private theorem sqSum_nonneg (φ : ℝ) (k : ℕ) : 0 ≤ sqSum n φ k := by
  unfold sqSum diagSum
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · positivity
  · exact le_rfl

private theorem sqSum_top (φ : ℝ) : sqSum n φ (n + 1) = 0 := by
  unfold sqSum diagSum
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [ite_eq_right]
  have := j.2; omega

private theorem diagSum_moment (φ : ℝ) (k : ℕ) :
    diagSum n k (fun i j => (wt n i + wt n j) * rot n φ i j ^ 2) = 0 := by
  have h : diagSum n k (fun i j => (wt n i + wt n j) * rot n φ i j ^ 2) =
      -diagSum n k (fun i j => (wt n i + wt n j) * rot n φ i j ^ 2) := by
    conv_lhs => rw [diagSum, Finset.sum_comm]
    rw [← Equiv.sum_comp Fin.revPerm]
    simp only [diagSum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi := i.2
    have hj := j.2
    simp only [Fin.revPerm_apply, rot_rev, Fin.val_rev]
    by_cases hij : (j : ℕ) = i + k
    · rw [ite_eq_left (by omega), ite_eq_left hij]
      have h1 : ∀ l : Fin (n + 1), wt n (Fin.rev l) = -wt n l := by
        intro l
        have hl := l.2
        simp only [wt, Fin.val_rev]
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [h1, h1]; ring
    · rw [ite_eq_right (by omega), ite_eq_right hij]; simp
  linarith

private theorem diagSum_wt_left (φ : ℝ) (k : ℕ) :
    diagSum n k (fun i j => wt n i * rot n φ i j ^ 2) = -k * sqSum n φ k := by
  have h := diagSum_moment n φ k
  have h1 : diagSum n k (fun i j => (wt n i + wt n j) * rot n φ i j ^ 2) =
      2 * diagSum n k (fun i j => wt n i * rot n φ i j ^ 2) + 2 * k * sqSum n φ k := by
    rw [sqSum, ← diagSum_mul, ← diagSum_mul, ← diagSum_add]
    refine diagSum_congr fun i j hij => ?_
    have : (j : ℝ) = i + k := by exact_mod_cast hij
    simp only [wt, this]; ring
  linarith

private theorem diagSum_wt_right (φ : ℝ) (k : ℕ) :
    diagSum n k (fun i j => wt n j * rot n φ i j ^ 2) = k * sqSum n φ k := by
  have h := diagSum_moment n φ k
  have h2 := diagSum_wt_left n φ k
  have h1 : diagSum n k (fun i j => (wt n i + wt n j) * rot n φ i j ^ 2) =
      diagSum n k (fun i j => wt n i * rot n φ i j ^ 2) +
        diagSum n k (fun i j => wt n j * rot n φ i j ^ 2) := by
    rw [← diagSum_add]
    refine diagSum_congr fun i j _ => ?_
    ring
  linarith

private theorem diagSum_cross (φ : ℝ) (k : ℕ) :
    diagSum n k (fun i j => rot n φ i j * (rot n φ * raise n) i j) =
      diagSum n (k + 1) (fun i j => rot n φ i j * (rot n φ * (raise n)ᵀ) i j) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : ∀ j : Fin (n + 1), (if (j : ℕ) = i + k then
      rot n φ i j * (rot n φ * raise n) i j else 0) =
      ∑ l, if (j : ℕ) = i + k then rot n φ i j * (rot n φ i l * raise n l j) else 0 := by
    intro j
    split_ifs
    · rw [Matrix.mul_apply, Finset.mul_sum]
    · simp
  have e2 : ∀ j : Fin (n + 1), (if (j : ℕ) = i + (k + 1) then
      rot n φ i j * (rot n φ * (raise n)ᵀ) i j else 0) =
      ∑ l, if (j : ℕ) = i + (k + 1) then rot n φ i j * (rot n φ i l * raise n j l) else 0 := by
    intro j
    split_ifs
    · rw [Matrix.mul_apply, Finset.mul_sum]; rfl
    · simp
  simp only [e1, e2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hlj : (l : ℕ) = j + 1
  · by_cases hj : (j : ℕ) = i + k
    · rw [ite_eq_left hj, ite_eq_left (by omega)]; ring
    · rw [ite_eq_right hj, ite_eq_right (by omega)]
  · have : raise n l j = 0 := by simp [raise, hlj]
    rw [this]; simp

private theorem hasDerivAt_sqSum (φ : ℝ) (k : ℕ) :
    HasDerivAt (fun φ => sqSum n φ k)
      (diagSum n k fun i j => 2 * rot n φ i j * (rot n φ * gen n) i j) φ := by
  simp only [sqSum, diagSum]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  split_ifs
  · simpa using (hasDerivAt_rot_apply n i j φ).fun_pow 2
  · exact hasDerivAt_const _ _

private theorem hasDerivAt_sqSum_add {φ : ℝ} (hs : Real.sin φ ≠ 0) (hc : Real.cos φ ≠ 0) (k : ℕ) :
    HasDerivAt (fun φ => sqSum n φ k + sqSum n φ (k + 1))
      (2 * (Real.cos φ / Real.sin φ) * (k * sqSum n φ k - (k + 1) * sqSum n φ (k + 1))) φ := by
  convert (hasDerivAt_sqSum n φ k).add (hasDerivAt_sqSum n φ (k + 1)) using 1
  set R := rot n φ with hR
  have hent : ∀ i j, wt n i * R i j = Real.cos (2 * φ) * (R i j * wt n j) +
      Real.sin (2 * φ) * ((R * raise n) i j + (R * (raise n)ᵀ) i j) := by
    intro i j
    have h := congrFun (congrFun (wt_mul_rot n φ) i) j
    rw [Matrix.diagonal_mul, Matrix.mul_add, Matrix.add_apply, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_diagonal, symm, Matrix.mul_add,
      Matrix.add_apply] at h
    simpa using h
  have hgen : ∀ i j, (R * gen n) i j = (R * raise n) i j - (R * (raise n)ᵀ) i j := by
    intro i j; rw [gen, Matrix.mul_sub, Matrix.sub_apply]
  have hcross := diagSum_cross n φ k
  rw [← hR] at hcross
  -- the two sums of `2 R (U + L)`
  have hUL : ∀ m : ℕ, Real.sin (2 * φ) *
      diagSum n m (fun i j => 2 * R i j * ((R * raise n) i j + (R * (raise n)ᵀ) i j)) =
      -2 * m * (1 + Real.cos (2 * φ)) * sqSum n φ m := by
    intro m
    have h1 := diagSum_wt_left n φ m
    have h2 := diagSum_wt_right n φ m
    rw [← hR] at h1 h2
    have : Real.sin (2 * φ) *
        diagSum n m (fun i j => 2 * R i j * ((R * raise n) i j + (R * (raise n)ᵀ) i j)) =
        2 * diagSum n m (fun i j => wt n i * R i j ^ 2) +
          (-2 * Real.cos (2 * φ)) * diagSum n m (fun i j => wt n j * R i j ^ 2) := by
      rw [← diagSum_mul, ← diagSum_mul, ← diagSum_mul, ← diagSum_add]
      refine diagSum_congr fun i j _ => ?_
      linear_combination (-2 * R i j) * hent i j
    rw [this, h1, h2]; ring
  have hA : diagSum n k (fun i j => 2 * R i j * (R * gen n) i j) =
      4 * diagSum n k (fun i j => R i j * (R * raise n) i j) +
        (-1) * diagSum n k (fun i j => 2 * R i j * ((R * raise n) i j + (R * (raise n)ᵀ) i j)) := by
    rw [← diagSum_mul, ← diagSum_mul, ← diagSum_add]
    refine diagSum_congr fun i j _ => ?_
    rw [hgen]; ring
  have hB : diagSum n (k + 1) (fun i j => 2 * R i j * (R * gen n) i j) =
      (-4) * diagSum n (k + 1) (fun i j => R i j * (R * (raise n)ᵀ) i j) +
        1 * diagSum n (k + 1)
          (fun i j => 2 * R i j * ((R * raise n) i j + (R * (raise n)ᵀ) i j)) := by
    rw [← diagSum_mul, ← diagSum_mul, ← diagSum_add]
    refine diagSum_congr fun i j _ => ?_
    rw [hgen]; ring
  have hs2 : Real.sin (2 * φ) ≠ 0 := by
    rw [Real.sin_two_mul]; positivity
  have h1 := hUL k
  have h2 := hUL (k + 1)
  apply mul_left_cancel₀ hs2
  rw [hA, hB, hcross]
  have e : Real.sin (2 * φ) * (2 * (Real.cos φ / Real.sin φ) *
      (k * sqSum n φ k - (k + 1) * sqSum n φ (k + 1))) =
      2 * (1 + Real.cos (2 * φ)) * (k * sqSum n φ k - (k + 1) * sqSum n φ (k + 1)) := by
    rw [Real.sin_two_mul, Real.cos_two_mul]; field_simp; ring
  rw [e]
  push_cast at h2
  linear_combination h1 - h2

private theorem rot_half_pi_eq_zero {i j : Fin (n + 1)} (h : (i : ℕ) + j ≠ n) :
    rot n (Real.pi / 2) i j = 0 := by
  have h1 := congrFun (congrFun (wt_mul_rot n (Real.pi / 2)) i) j
  have e : 2 * (Real.pi / 2) = Real.pi := by ring
  rw [e, Real.cos_pi, Real.sin_pi, Matrix.diagonal_mul] at h1
  simp only [neg_smul, one_smul, zero_smul, add_zero, Matrix.mul_neg, Matrix.neg_apply,
    Matrix.mul_diagonal] at h1
  have h2 : (wt n i + wt n j) * rot n (Real.pi / 2) i j = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exfalso
    apply h
    simp only [wt] at h3
    have : ((i : ℕ) : ℝ) + j = n := by linarith
    exact_mod_cast this
  · exact h3

private theorem rot_half_pi_sq {i j : Fin (n + 1)} (h : (i : ℕ) + j = n) :
    rot n (Real.pi / 2) i j ^ 2 = 1 := by
  have h1 := congrFun (congrFun (rot_mul_transpose n (Real.pi / 2)) i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single j] at h1
  · rw [pow_two]; exact h1
  · intro l _ hl
    rw [rot_half_pi_eq_zero n, zero_mul]
    intro h2; apply hl; ext; omega
  · intro h2; exact absurd (Finset.mem_univ _) h2

private theorem sqSum_half_pi (k : ℕ) :
    sqSum n (Real.pi / 2) k = ∑ i : Fin (n + 1), if 2 * (i : ℕ) + k = n then (1 : ℝ) else 0 := by
  unfold sqSum diagSum
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨(i : ℕ) + k, by omega⟩ : Fin (n + 1))]
    · rw [ite_eq_left rfl]
      exact rot_half_pi_sq n (by simp; omega)
    · intro l _ hl
      rw [ite_eq_right]
      intro h2; apply hl; ext; simpa using h2
    · intro h2; exact absurd (Finset.mem_univ _) h2
  · refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h2
    · have h3 : rot n (Real.pi / 2) i j = 0 := rot_half_pi_eq_zero n (by omega)
      simp [h3]
    · rfl

private theorem sqSum_half_pi_add {k : ℕ} (hk : k ≤ n) :
    sqSum n (Real.pi / 2) k + sqSum n (Real.pi / 2) (k + 1) = 1 := by
  rw [sqSum_half_pi, sqSum_half_pi, ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single (⟨(n - k) / 2, by omega⟩ : Fin (n + 1))]
  · simp only
    rcases Nat.even_or_odd (n - k) with h | h
    · obtain ⟨m, hm⟩ := h
      rw [ite_eq_left (by omega), ite_eq_right (by omega)]; simp
    · obtain ⟨m, hm⟩ := h
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]; simp
  · intro l _ hl
    rw [ite_eq_right, ite_eq_right, add_zero]
    · intro h; apply hl; ext; simp; omega
    · intro h; apply hl; ext; simp; omega
  · intro h2; exact absurd (Finset.mem_univ _) h2

end Rotation

/-- The rotation angle at time `t`: `sin (ang t) = exp (-t / 2)` for `t > 0`. -/
private noncomputable def ang (t : ℝ) : ℝ := Real.arcsin (Real.exp (-t / 2))

private theorem exp_neg_half_lt_one {t : ℝ} (ht : 0 < t) : Real.exp (-t / 2) < 1 := by
  rw [Real.exp_lt_one_iff]; linarith

private theorem sin_ang {t : ℝ} (ht : 0 < t) : Real.sin (ang t) = Real.exp (-t / 2) :=
  Real.sin_arcsin (by linarith [Real.exp_pos (-t / 2)]) (exp_neg_half_lt_one ht).le

private theorem cos_ang_pos {t : ℝ} (ht : 0 < t) : 0 < Real.cos (ang t) := by
  rw [ang, Real.cos_arcsin]
  apply Real.sqrt_pos.mpr
  have h1 := exp_neg_half_lt_one ht
  have h2 := Real.exp_pos (-t / 2)
  nlinarith

private theorem hasDerivAt_ang {t : ℝ} (ht : 0 < t) :
    HasDerivAt ang (-(1 / 2) * (Real.sin (ang t) / Real.cos (ang t))) t := by
  have h1 := exp_neg_half_lt_one ht
  have h2 := Real.exp_pos (-t / 2)
  have h3 : HasDerivAt (fun t : ℝ => -t / 2) (-1 / 2) t := by
    simpa using (hasDerivAt_neg t).div_const 2
  have h4 := (Real.hasDerivAt_arcsin (x := Real.exp (-t / 2)) (by linarith) (by linarith)).comp t
    h3.exp
  refine h4.congr_deriv ?_
  rw [sin_ang ht, ang, Real.cos_arcsin]; ring

/-- **Milin weights exist.** For every natural number $N$ there are functions $\tau_k$ and $a_k$,
for $k = 0, 1, 2, \dots$, that are Milin weights for $N$: on $t > 0$ all of them are nonnegative and
the $\tau_k$ are twice continuously differentiable, with $\tau_k' = -k\,a_k$ and
$\tau_k - \tau_{k+1} = a_k + a_{k+1}$ for $1 \le k \le N$; $\tau_{N+1} = a_{N+1} = 0$; and
$\tau_k(t) \to N + 1 - k$ as $t$ decreases to $0$, for $1 \le k \le N$.

Source: derived here. -/
theorem exists_isMilinWeights (N : ℕ) : ∃ τ a : ℕ → ℝ → ℝ, IsMilinWeights N τ a := by
  have hsq : ∀ k, ContDiff ℝ 2 (fun φ => sqSum N φ k) := by
    intro k
    unfold sqSum diagSum
    refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
    split_ifs
    · exact (contDiff_rot_apply N i j 2).pow 2
    · exact contDiff_const
  have hang : ContDiffOn ℝ 2 ang (Set.Ioi 0) := by
    intro t ht
    have h1 := exp_neg_half_lt_one ht
    have h2 := Real.exp_pos (-t / 2)
    have h3 : ContDiffAt ℝ 2 (fun t : ℝ => Real.exp (-t / 2)) t := by fun_prop
    exact ((Real.contDiffAt_arcsin (by linarith) (by linarith)).comp t h3).contDiffWithinAt
  have hd : ∀ k, ∀ t : ℝ, 0 < t → HasDerivAt (fun t => sqSum N (ang t) k + sqSum N (ang t) (k + 1))
      (-(k * sqSum N (ang t) k - ((k + 1 : ℕ) : ℝ) * sqSum N (ang t) (k + 1))) t := by
    intro k t ht
    have hs : Real.sin (ang t) ≠ 0 := by rw [sin_ang ht]; positivity
    have hc := (cos_ang_pos ht).ne'
    have h := (hasDerivAt_sqSum_add N hs hc k).comp t (hasDerivAt_ang ht)
    refine h.congr_deriv ?_
    have e : Real.cos (ang t) / Real.sin (ang t) * (Real.sin (ang t) / Real.cos (ang t)) = 1 := by
      field_simp
    push_cast
    linear_combination (-(k * sqSum N (ang t) k - (k + 1) * sqSum N (ang t) (k + 1))) * e
  refine ⟨fun k t => ∑ m ∈ Ico k (N + 1), (sqSum N (ang t) m + sqSum N (ang t) (m + 1)),
    fun k t => sqSum N (ang t) k, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    refine ContDiffOn.sum fun m _ => ?_
    exact ((hsq m).comp_contDiffOn hang).add ((hsq (m + 1)).comp_contDiffOn hang)
  · intro k t _; exact sqSum_nonneg N _ _
  · intro k t _
    exact Finset.sum_nonneg fun m _ => add_nonneg (sqSum_nonneg N _ _) (sqSum_nonneg N _ _)
  · intro k hk t ht
    have h1 := HasDerivAt.fun_sum (u := Ico k (N + 1)) fun m _ => hd m t ht
    convert h1 using 1
    have hk' := Finset.mem_Icc.mp hk
    have h2 := Finset.sum_Ico_sub (fun m : ℕ => (m : ℝ) * sqSum N (ang t) m) (by omega : k ≤ N + 1)
    simp only [neg_sub]
    rw [h2, sqSum_top]; ring
  · intro k hk t _
    have hk' := Finset.mem_Icc.mp hk
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : k < N + 1)]; ring
  · intro t; simp
  · intro t; exact sqSum_top N _
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hcont : Continuous fun t : ℝ =>
        ∑ m ∈ Ico k (N + 1), (sqSum N (ang t) m + sqSum N (ang t) (m + 1)) := by
      have : Continuous ang := by unfold ang; fun_prop
      refine continuous_finsetSum _ fun m _ => ?_
      exact ((hsq m).continuous.comp this).add ((hsq (m + 1)).continuous.comp this)
    have h0 : ∑ m ∈ Ico k (N + 1), (sqSum N (ang 0) m + sqSum N (ang 0) (m + 1)) =
        (N : ℝ) + 1 - k := by
      have ha : ang 0 = Real.pi / 2 := by simp [ang]
      rw [ha, Finset.sum_congr rfl fun m hm => sqSum_half_pi_add N
        (by have := Finset.mem_Ico.mp hm; omega)]
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← h0]
    exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

end MathlibExt.Analysis.Complex.MilinInequality
