/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Jacobi inequality for the sigma-2 equation in dimension four: pointwise algebra

Let $\lambda_1, \dots, \lambda_4$ be real numbers with $T = \sum_i \lambda_i > 0$ and
$T^2 - \sum_i \lambda_i^2 = 2$, that is, with second elementary symmetric function equal to $1$.
This file collects the inequalities satisfied by these numbers, and the Jacobi inequality for
$\log T$ in terms of the third and fourth derivatives of a solution at one point, written in an
orthonormal basis of eigenvectors of its Hessian.
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.SigmaTwo.Internal

-- Weighted Cauchy-Schwarz inequality in four variables.
private lemma cs4 (v1 v2 v3 v4 p q r s : ℝ) :
    (v1 * p + v2 * q + v3 * r + v4 * s) ^ 2 ≤
      (v1 ^ 2 + (v2 ^ 2 + v3 ^ 2 + v4 ^ 2) / 3) * (p ^ 2 + 3 * (q ^ 2 + r ^ 2 + s ^ 2)) := by
  nlinarith [sq_nonneg (v1 * q * 3 - v2 * p), sq_nonneg (v1 * r * 3 - v3 * p),
    sq_nonneg (v1 * s * 3 - v4 * p), sq_nonneg (v2 * r - v3 * q), sq_nonneg (v2 * s - v4 * q),
    sq_nonneg (v3 * s - v4 * r)]

-- The Jacobi inequality for one direction, with eigenvalue `a`.
private lemma jac_one (T a b c d p q r s ε : ℝ) (hT : T = a + b + c + d) (hpos : 0 < T)
    (heq : T ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = 2)
    (hlin : (T - a) * p + (T - b) * q + (T - c) * r + (T - d) * s = 0)
    (hε : 0 ≤ ε) (hfa : 0 < T - a)
    (hm : ε * (9 * T ^ 2 - 12 * T * (T - a) + 8 * (T - a) ^ 2) ≤
      (3 * T - 2 * (T - a)) * (4 * (T - a) + T)) :
    (p + q + r + s) ^ 2 * (T + (1 + ε) * (T - a)) ≤
      T * (p ^ 2 + 3 * (q ^ 2 + r ^ 2 + s ^ 2)) := by
  have hs : (T - b) + (T - c) + (T - d) = 3 * T - (T - a) := by linear_combination hT
  have hs2 : (T - b) ^ 2 + (T - c) ^ 2 + (T - d) ^ 2 = 3 * T ^ 2 - 2 - (T - a) ^ 2 := by
    linear_combination (2 * T) * hT - heq
  obtain ⟨f, hf⟩ : ∃ f, f = T - a := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ f, f = T - b := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ f, f = T - c := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ f, f = T - d := ⟨_, rfl⟩
  rw [← hf] at hlin hfa hm hs hs2 ⊢
  rw [← hg, ← hh, ← hk] at hlin hs hs2
  clear hT heq hf hg hh hk
  obtain ⟨D, hD⟩ : ∃ D, D = 3 * T ^ 2 + 2 * f ^ 2 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = 3 * T + 2 * f := ⟨_, rfl⟩
  have hDpos : 0 < D := by rw [hD]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = p ^ 2 + 3 * (q ^ 2 + r ^ 2 + s ^ 2) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have h1 := cs4 (D - E * f) (D - E * g) (D - E * h) (D - E * k) p q r s
  have h2 : (D - E * f) * p + (D - E * g) * q + (D - E * h) * r + (D - E * k) * s
    = D * (p + q + r + s) := by
    linear_combination (-E) * hlin
  rw [h2, ← hQ] at h1
  have h3 : 3 * ((D - E * f) ^ 2 + ((D - E * g) ^ 2 + (D - E * h) ^ 2 + (D - E * k) ^ 2) / 3)
      = 6 * D ^ 2 - 2 * D * E ^ 2 + E ^ 2 * (D - 2) := by
    have e1 : 3 * T + 2 * f = E := hE.symm
    have e2 : 3 * T ^ 2 + 2 * f ^ 2 = D := hD.symm
    linear_combination (-2 * D * E) * hs + E ^ 2 * hs2 - 2 * D * E * e1 + E ^ 2 * e2
  have h4 : 6 * D - E ^ 2 = 9 * T ^ 2 - 12 * T * f + 8 * f ^ 2 := by rw [hD, hE]; ring
  have h5 : 3 * D * (p + q + r + s) ^ 2 ≤ (6 * D - E ^ 2) * Q := by
    have h6 : D * (3 * D * (p + q + r + s) ^ 2) ≤ D * ((6 * D - E ^ 2) * Q) := by
      have : 3 * (D * (p + q + r + s)) ^ 2 ≤
          (6 * D ^ 2 - 2 * D * E ^ 2 + E ^ 2 * (D - 2)) * Q := by
        rw [← h3]; linarith
      nlinarith [mul_nonneg (sq_nonneg E) hQ0]
    exact le_of_mul_le_mul_left h6 hDpos
  have h7 : (6 * D - E ^ 2) * (T + (1 + ε) * f) ≤ 3 * D * T := by
    have h := mul_le_mul_of_nonneg_right hm hfa.le
    have id : 3 * (3 * T ^ 2 + 2 * f ^ 2) * T
        - (9 * T ^ 2 - 12 * T * f + 8 * f ^ 2) * (T + (1 + ε) * f)
        = (3 * T - 2 * f) * (4 * f + T) * f
          - ε * (9 * T ^ 2 - 12 * T * f + 8 * f ^ 2) * f := by ring
    rw [h4, hD]
    linarith
  have h8 : 0 < T + (1 + ε) * f := by positivity
  have h9 : 3 * D * ((p + q + r + s) ^ 2 * (T + (1 + ε) * f)) ≤ 3 * D * (T * Q) := by
    calc 3 * D * ((p + q + r + s) ^ 2 * (T + (1 + ε) * f))
        = (3 * D * (p + q + r + s) ^ 2) * (T + (1 + ε) * f) := by ring
      _ ≤ ((6 * D - E ^ 2) * Q) * (T + (1 + ε) * f) := by gcongr
      _ = ((6 * D - E ^ 2) * (T + (1 + ε) * f)) * Q := by ring
      _ ≤ (3 * D * T) * Q := by gcongr
      _ = 3 * D * (T * Q) := by ring
  rw [← hQ]
  exact le_of_mul_le_mul_left h9 (by positivity)

-- The four eigenvalues `l i` of the Hessian of a solution at a point, with trace `T`.
/-- Four real numbers `l i` with sum `T > 0` such that `T ^ 2 - ∑ i, l i ^ 2 = 2`. -/
structure HessianEigenvalues (l : Fin 4 → ℝ) (T : ℝ) : Prop where
  tr : T = ∑ i, l i
  pos : 0 < T
  eqn : T ^ 2 - ∑ i, l i ^ 2 = 2

namespace HessianEigenvalues

variable {l : Fin 4 → ℝ} {T : ℝ}

/-- If `HessianEigenvalues l T`, each `l i` is at most `T` in absolute value. -/
lemma abs_le (h : HessianEigenvalues l T) (i : Fin 4) : |l i| ≤ T := by
  have h1 : l i ^ 2 ≤ ∑ i, l i ^ 2 :=
    Finset.single_le_sum (f := fun i => l i ^ 2) (fun j _ => sq_nonneg (l j)) (Finset.mem_univ i)
  have h2 := h.eqn
  exact abs_le_of_sq_le_sq (by linarith) h.pos.le

/-- If `HessianEigenvalues l T`, each `l i` is smaller than `T`. -/
lemma f_pos (h : HessianEigenvalues l T) (i : Fin 4) : 0 < T - l i := by
  have h1 : l i ^ 2 ≤ ∑ i, l i ^ 2 :=
    Finset.single_le_sum (f := fun i => l i ^ 2) (fun j _ => sq_nonneg (l j)) (Finset.mem_univ i)
  have h2 := h.eqn
  have h3 := h.pos
  nlinarith

private lemma low_aux (T a b c d : ℝ) (h1 : T = a + b + c + d)
    (h2 : T ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = 2) : 3 ≤ (T + 2 * a) * (T - a) := by
  have e1 : (b + c + d) ^ 2 = (T - a) ^ 2 := by rw [h1]; ring
  have e2 : 3 * (b ^ 2 + c ^ 2 + d ^ 2) - (b + c + d) ^ 2
      = (b - c) ^ 2 + (b - d) ^ 2 + (c - d) ^ 2 := by ring
  have e3 := sq_nonneg (b - c)
  have e4 := sq_nonneg (b - d)
  have e5 := sq_nonneg (c - d)
  linarith

private lemma low_mul (h : HessianEigenvalues l T) (i : Fin 4) :
    3 ≤ (T + 2 * l i) * (T - l i) := by
  have h1 := h.tr
  have h2 := h.eqn
  rw [Fin.sum_univ_four] at h1 h2
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact low_aux T (l 0) (l 1) (l 2) (l 3) (by linarith) (by linarith)
  · exact low_aux T (l 1) (l 0) (l 2) (l 3) (by linarith) (by linarith)
  · exact low_aux T (l 2) (l 0) (l 1) (l 3) (by linarith) (by linarith)
  · exact low_aux T (l 3) (l 0) (l 1) (l 2) (by linarith) (by linarith)

-- In dimension four every eigenvalue is larger than `-T / 2`.
private lemma low (h : HessianEigenvalues l T) (i : Fin 4) : 0 < T + 2 * l i := by
  have h3 := h.f_pos i
  have h4 := h.pos
  have key := h.low_mul i
  by_contra hc
  push Not at hc
  nlinarith

/-- If `HessianEigenvalues l T`, the four numbers `T - l i` add up to `3 * T`. -/
lemma sum_f (h : HessianEigenvalues l T) : ∑ i, (T - l i) = 3 * T := by
  have h1 := h.tr
  rw [Fin.sum_univ_four] at h1 ⊢
  linarith

/-- If `HessianEigenvalues l T`, some `m` satisfies `T / 4 ≤ l m` and `1 / 2 ≤ (T - l m) * l m`, and
`T / 4 ≤ T - l i` for all `i ≠ m`. -/
lemma exists_top (h : HessianEigenvalues l T) :
    ∃ m, T ≤ 4 * l m ∧ (1 : ℝ) / 2 ≤ (T - l m) * l m ∧ ∀ i, i ≠ m → T ≤ 4 * (T - l i) := by
  obtain ⟨m, hm⟩ := Finite.exists_max l
  have h1 := h.tr
  have h2 := h.eqn
  have hT := h.pos
  have hf := h.f_pos m
  have hle := h.abs_le m
  have h4 : T ≤ 4 * l m := by
    rw [Fin.sum_univ_four] at h1
    linarith [hm 0, hm 1, hm 2, hm 3]
  have h5 := h.low_mul m
  refine ⟨m, h4, by nlinarith, fun i hi => ?_⟩
  have h6 : l i ^ 2 + l m ^ 2 ≤ ∑ j, l j ^ 2 := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => l j ^ 2)
      (Finset.subset_univ {i, m}) (fun j _ _ => sq_nonneg (l j))
    rwa [Finset.sum_pair hi] at this
  have h7 := hm i
  nlinarith [_root_.abs_le.mp (h.abs_le i)]

/-- If `HessianEigenvalues l T`, the numbers `(T - l i) * l i ^ 2` add up to at least `T / 8`. -/
lemma sum_f_l_sq (h : HessianEigenvalues l T) : T / 8 ≤ ∑ i, (T - l i) * l i ^ 2 := by
  obtain ⟨m, h1, h2, -⟩ := h.exists_top
  have h3 : (T - l m) * l m ^ 2 ≤ ∑ i, (T - l i) * l i ^ 2 :=
    Finset.single_le_sum (f := fun i => (T - l i) * l i ^ 2)
      (fun j _ => mul_nonneg (h.f_pos j).le (sq_nonneg (l j))) (Finset.mem_univ m)
  have hT := h.pos
  nlinarith

/-- If `HessianEigenvalues l T` and `l k ≤ -T / 4` for some `k`, the numbers `(T - l i) * l i ^ 2`
add up to at least `5 * T ^ 3 / 64`. -/
lemma sum_f_l_sq_of_neg (h : HessianEigenvalues l T) {k : Fin 4} (hk : 4 * l k ≤ -T) :
    5 * T ^ 3 / 64 ≤ ∑ i, (T - l i) * l i ^ 2 := by
  have h3 : (T - l k) * l k ^ 2 ≤ ∑ i, (T - l i) * l i ^ 2 :=
    Finset.single_le_sum (f := fun i => (T - l i) * l i ^ 2)
      (fun j _ => mul_nonneg (h.f_pos j).le (sq_nonneg (l j))) (Finset.mem_univ k)
  have hT := h.pos
  have h4 : (T / 4) ^ 2 ≤ l k ^ 2 := by nlinarith
  have h5 : 5 * T / 4 ≤ T - l k := by linarith
  have h7 := (h.f_pos k).le
  have h6 : 5 * T / 4 * (T / 4) ^ 2 ≤ (T - l k) * l k ^ 2 := by gcongr
  nlinarith

/-- If `HessianEigenvalues l T`, the numbers `(T - l i) * l i` add up to `2`. -/
lemma sum_f_l (h : HessianEigenvalues l T) : ∑ i, (T - l i) * l i = 2 := by
  have h1 := h.tr
  have h2 := h.eqn
  rw [Fin.sum_univ_four] at h1 h2 ⊢
  linear_combination h2 - T * h1

/-- If `HessianEigenvalues l T`, then `T` is at least `1`. -/
lemma one_le (h : HessianEigenvalues l T) : 1 ≤ T := by
  have h1 : 0 ≤ ∑ i, l i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h2 := h.eqn
  have h3 := h.pos
  nlinarith

end HessianEigenvalues

-- The data of a solution at a point, in an orthonormal basis of eigenvectors of its Hessian: the
-- eigenvalues `l`, their sum `T`, the third derivatives `t` and the second derivatives `S i` of
-- the Laplacian. The fields `lin` and `quad` are the once and twice differentiated equation.
/-- Numbers as in `HessianEigenvalues`, a symmetric array `t`, and `S`, related by `lin`, `quad`. -/
structure HessianJet (l : Fin 4 → ℝ) (T : ℝ) (t : Fin 4 → Fin 4 → Fin 4 → ℝ) (S : Fin 4 → ℝ) :
    Prop extends HessianEigenvalues l T where
  s12 : ∀ i j k, t i j k = t j i k
  s23 : ∀ i j k, t i j k = t i k j
  lin : ∀ k, ∑ i, (T - l i) * t i i k = 0
  quad : ∑ i, (T - l i) * S i = ∑ i, ∑ j, ∑ k, t i j k ^ 2 - ∑ k, (∑ i, t i i k) ^ 2

-- The terms of a symmetric array with two equal indices, counted with multiplicity.
private lemma sum_cube_ge (t : Fin 4 → Fin 4 → Fin 4 → ℝ) (s12 : ∀ i j k, t i j k = t j i k)
    (s23 : ∀ i j k, t i j k = t i k j) :
    ∑ k, (3 * ∑ i, t i i k ^ 2 - 2 * t k k k ^ 2) ≤ ∑ i, ∑ j, ∑ k, t i j k ^ 2 := by
  have h1 : ∀ i j k, (if i = j then t i j k ^ 2 else 0) + (if j = k then t i j k ^ 2 else 0)
      + (if i = k then t i j k ^ 2 else 0) - 2 * (if i = j then if j = k then t i j k ^ 2 else 0
        else 0) ≤ t i j k ^ 2 := by
    intro i j k
    have h0 := sq_nonneg (t i j k)
    by_cases h1 : i = j <;> by_cases h2 : j = k <;> by_cases h3 : i = k <;> simp_all
    linarith
  have h2 : ∑ i, ∑ j, ∑ k, ((if i = j then t i j k ^ 2 else 0)
      + (if j = k then t i j k ^ 2 else 0)
      + (if i = k then t i j k ^ 2 else 0) - 2 * (if i = j then if j = k then t i j k ^ 2 else 0
        else 0)) ≤ ∑ i, ∑ j, ∑ k, t i j k ^ 2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
      h1 i j k
  refine le_trans (le_of_eq ?_) h2
  have a1 : ∑ i, ∑ j, ∑ k, (if i = j then t i j k ^ 2 else 0) = ∑ k, ∑ i, t i i k ^ 2 := by
    rw [Finset.sum_comm (f := fun k i => t i i k ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp
  have a2 : ∑ i, ∑ j, ∑ k, (if j = k then t i j k ^ 2 else 0) = ∑ k, ∑ i, t i i k ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [s23 j j i, s12 j i j]
  have a3 : ∑ i, ∑ j, ∑ k, (if i = k then t i j k ^ 2 else 0) = ∑ k, ∑ i, t i i k ^ 2 := by
    rw [Finset.sum_comm (f := fun k i => t i i k ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [s23 i j i]
  have a4 : ∑ i, ∑ j, ∑ k, (if i = j then if j = k then t i j k ^ 2 else 0 else 0)
      = ∑ k, t k k k ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [a1, a2, a3, a4]
  ring

namespace HessianJet

variable {l : Fin 4 → ℝ} {T : ℝ} {t : Fin 4 → Fin 4 → Fin 4 → ℝ} {S : Fin 4 → ℝ}

private lemma jac_idx (h : HessianJet l T t S) {ε : ℝ} (hε : 0 ≤ ε) (k : Fin 4)
    (hm : ε * (9 * T ^ 2 - 12 * T * (T - l k) + 8 * (T - l k) ^ 2) ≤
      (3 * T - 2 * (T - l k)) * (4 * (T - l k) + T)) :
    (∑ i, t i i k) ^ 2 * (T + (1 + ε) * (T - l k)) ≤
      T * (3 * ∑ i, t i i k ^ 2 - 2 * t k k k ^ 2) := by
  have h1 := h.tr
  have h2 := h.eqn
  have h3 := h.lin k
  have h4 := h.f_pos k
  rw [Fin.sum_univ_four] at h1 h2 h3
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hm h3 h4 ⊢
  · have := jac_one T (l 0) (l 1) (l 2) (l 3) (t 0 0 0) (t 1 1 0) (t 2 2 0) (t 3 3 0) ε
      (by linarith) h.pos (by linarith) (by linarith) hε h4 hm
    convert this using 1
    ring
  · have := jac_one T (l 1) (l 0) (l 2) (l 3) (t 1 1 1) (t 0 0 1) (t 2 2 1) (t 3 3 1) ε
      (by linarith) h.pos (by linarith) (by linarith) hε h4 hm
    convert this using 1 <;> ring
  · have := jac_one T (l 2) (l 0) (l 1) (l 3) (t 2 2 2) (t 0 0 2) (t 1 1 2) (t 3 3 2) ε
      (by linarith) h.pos (by linarith) (by linarith) hε h4 hm
    convert this using 1 <;> ring
  · have := jac_one T (l 3) (l 0) (l 1) (l 2) (t 3 3 3) (t 0 0 3) (t 1 1 3) (t 2 2 3) ε
      (by linarith) h.pos (by linarith) (by linarith) hε h4 hm
    convert this using 1 <;> ring

-- The Jacobi inequality for `log T`, summed over the eigendirections.
private lemma jac (h : HessianJet l T t S) {ε : ℝ} (hε : 0 ≤ ε)
    (hm : ∀ k, ε * (9 * T ^ 2 - 12 * T * (T - l k) + 8 * (T - l k) ^ 2) ≤
      (3 * T - 2 * (T - l k)) * (4 * (T - l k) + T)) :
    ε * ∑ i, (T - l i) * ((∑ j, t j j i) / T) ^ 2 ≤
      ∑ i, (T - l i) * (S i / T - ((∑ j, t j j i) / T) ^ 2) := by
  have hT := h.pos
  have h1 : ∑ k, (∑ i, t i i k) ^ 2 * (T + (1 + ε) * (T - l k)) ≤
      ∑ k, T * (3 * ∑ i, t i i k ^ 2 - 2 * t k k k ^ 2) :=
    Finset.sum_le_sum fun k _ => h.jac_idx hε k (hm k)
  rw [← Finset.mul_sum] at h1
  have h2 := mul_le_mul_of_nonneg_left (sum_cube_ge t h.s12 h.s23) hT.le
  have h3 := h.quad
  have h4 : ∑ k, (∑ i, t i i k) ^ 2 * (T + (1 + ε) * (T - l k)) =
      T * ∑ k, (∑ i, t i i k) ^ 2 + (1 + ε) * ∑ k, (T - l k) * (∑ i, t i i k) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h5 : ∑ i, (T - l i) * ((∑ j, t j j i) / T) ^ 2
      = (∑ k, (T - l k) * (∑ i, t i i k) ^ 2) / T ^ 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h6 : ∑ i, (T - l i) * (S i / T - ((∑ j, t j j i) / T) ^ 2)
      = (∑ i, (T - l i) * S i) / T - ∑ i, (T - l i) * ((∑ j, t j j i) / T) ^ 2 := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h6, h5, h3]
  rw [← sub_nonneg]
  have h7 : 0 ≤ (T * (∑ i, ∑ j, ∑ k, t i j k ^ 2 - ∑ k, (∑ i, t i i k) ^ 2)
      - (1 + ε) * ∑ k, (T - l k) * (∑ i, t i i k) ^ 2) / T ^ 2 := by
    apply div_nonneg _ (by positivity)
    linarith
  refine le_of_le_of_eq h7 ?_
  field_simp
  ring

/-- If `HessianJet l T t S`, the numbers `(T - l i) * (S i / T - q i ^ 2)` have a nonnegative sum,
where `q i = (∑ j, t j j i) / T`. -/
lemma jac_zero (h : HessianJet l T t S) :
    0 ≤ ∑ i, (T - l i) * (S i / T - ((∑ j, t j j i) / T) ^ 2) := by
  have := h.jac (ε := 0) le_rfl (fun k => by
    have h1 := h.low k
    have h2 := h.f_pos k
    have h3 := h.pos
    rw [zero_mul]
    apply mul_nonneg <;> linarith)
  linarith

/-- If `HessianJet l T t S` and `-T / 4 ≤ l k` for all `k`, the sum in `jac_zero` is at least
`1 / 3` of the sum of the numbers `(T - l i) * q i ^ 2`, where `q i = (∑ j, t j j i) / T`. -/
lemma jac_third (h : HessianJet l T t S) (hl : ∀ k, -T ≤ 4 * l k) :
    (1 / 3 : ℝ) * ∑ i, (T - l i) * ((∑ j, t j j i) / T) ^ 2 ≤
      ∑ i, (T - l i) * (S i / T - ((∑ j, t j j i) / T) ^ 2) := by
  refine h.jac (by norm_num) (fun k => ?_)
  have h1 := hl k
  have h2 := h.f_pos k
  have h3 := h.pos
  nlinarith

end HessianJet

end MathlibExt.Analysis.PDE.SigmaTwo.Internal
