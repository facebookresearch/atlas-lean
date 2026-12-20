/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.LinearFeasibility.BasicSolutionBound
import MathlibExt.Analysis.Convex.LinearProgrammingDuality
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Bounded solutions and robust feasibility of integer linear inequality systems

Let $A$ be an integer $m \times n$ matrix and $b$ an integer vector whose entries all have absolute
value at most $K \ge 1$. This file proves three facts about the system $A x \le b$ that the
ellipsoid method for linear programming needs.

* `exists_rat_le_bounded`: if $A x \le b$ has a real solution, then it has a rational solution with
  $|x_j| \le ((2n + m)(m K^2 + 1))^{2n + m}$ for every $j$. The proof writes the system in
  standard form $A x^+ - A x^- + s = b$ with nonnegative unknowns $x^+, x^-, s$ and applies the
  bound on basic solutions, `exists_rat_nonneg_eq_bounded'`.
* `exists_farkas_certificate`: if a real system $A x \le b$ has no solution, then there is
  $y \ge 0$ with $y^\top A = 0$ and $y^\top b < 0$ (Farkas' lemma). It follows from Mathlib's
  `Matrix.exists_nonneg_mulVec_le_iff` applied to the matrix $(A \mid -A)$.
* `exists_le_of_exists_le_add`: if $A x \le b + \varepsilon$ has a real solution for some
  $\varepsilon \ge 0$ with $\varepsilon \, m \, (m ((n + 1) K^2 + 1))^m < 1$, then $A x \le b$
  has a real solution. Otherwise a Farkas certificate normalized to $y^\top b = -1$ can be chosen
  with $y_i \le (m ((n + 1) K^2 + 1))^m$, again by `exists_rat_nonneg_eq_bounded'`, and then
  $0 = y^\top A x \le -1 + \varepsilon \sum_i y_i < 0$.

The first and third facts and their proofs are derived here, from the bound on basic solutions
and Farkas' lemma.

## References

* [M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*
  (§0.1, Theorem (0.1.42), p. 13)][grotschel1988geometric]
-/

@[expose] public section

namespace MathlibExt.Analysis.Convex.LinearFeasibility

open scoped Matrix
open Matrix

/-- **Bounded rational solution of an inequality system.** Let $A \in \mathbb{Z}^{m \times n}$ and
$b \in \mathbb{Z}^m$ have all entries of absolute value at most $K$, where $K \ge 1$. If the system
$\sum_j A_{ij} x_j \le b_i$ for $i = 1, \dots, m$ has a real solution, then it has a rational
solution with $|x_j| \le ((2n + m)(m K^2 + 1))^{2n + m}$ for every $j$. The proof writes the system
in standard form $A x^+ - A x^- + s = b$ with $x^+, x^-, s \ge 0$ and applies the bound on basic
solutions.

Source: derived here. -/
theorem exists_rat_le_bounded {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (K : ℕ)
    (hK : 1 ≤ K) (hA : ∀ i j, |A i j| ≤ K) (hb : ∀ i, |b i| ≤ K)
    (h : ∃ x : Fin n → ℝ, ∀ i, ∑ j, (A i j : ℝ) * x j ≤ b i) :
    ∃ x : Fin n → ℚ, (∀ i, ∑ j, (A i j : ℚ) * x j ≤ b i) ∧
      ∀ j, |x j| ≤ ((((2 * n + m) * (m * K ^ 2 + 1)) ^ (2 * n + m) : ℕ) : ℚ) := by
  classical
  obtain ⟨x, hx⟩ := h
  -- the standard form `[A | -A | I] (x⁺, x⁻, s) = b`
  let M : Matrix (Fin m) ((Fin n ⊕ Fin n) ⊕ Fin m) ℤ := fun i ↦
    Sum.elim (Sum.elim (fun j ↦ A i j) (fun j ↦ -A i j)) (fun k ↦ if i = k then 1 else 0)
  have hM : ∀ i t, |M i t| ≤ K := by
    rintro i ((j | j) | k)
    · exact hA i j
    · simpa [M] using hA i j
    · simp only [M, Sum.elim_inr]
      split_ifs
      · simpa using hK
      · simp
  have hI : ∀ {R : Type} [CommRing R] (i : Fin m) (v : Fin m → R),
      ∑ k, ((if i = k then 1 else 0 : ℤ) : R) * v k = v i := by
    intro R _ i v
    simp
  let w : (Fin n ⊕ Fin n) ⊕ Fin m → ℝ :=
    Sum.elim (Sum.elim (fun j ↦ max (x j) 0) (fun j ↦ max (-x j) 0))
      (fun k ↦ b k - ∑ j, (A k j : ℝ) * x j)
  have hw0 : ∀ t, 0 ≤ w t := by
    rintro ((j | j) | k)
    · exact le_max_right _ _
    · exact le_max_right _ _
    · exact sub_nonneg.mpr (hx k)
  have hMw : ∀ i, ∑ t, (M i t : ℝ) * w t = b i := by
    intro i
    simp only [Fintype.sum_sum_type, M, w, Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ j, (A i j : ℝ) * max (x j) 0 + ∑ j, ((-A i j : ℤ) : ℝ) * max (-x j) 0 =
        ∑ j, (A i j : ℝ) * x j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have := max_zero_sub_eq_self (x j)
      push_cast
      linear_combination (A i j : ℝ) * this
    rw [h1, hI i (fun k ↦ (b k : ℝ) - ∑ j, (A k j : ℝ) * x j)]
    ring
  obtain ⟨z, hz0, hMz, hzle⟩ := exists_rat_nonneg_eq_bounded' M b K hM hb hw0 hMw
  have hcard : Fintype.card ((Fin n ⊕ Fin n) ⊕ Fin m) = 2 * n + m := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    ring
  rw [hcard, Fintype.card_fin] at hzle
  refine ⟨fun j ↦ z (.inl (.inl j)) - z (.inl (.inr j)), fun i ↦ ?_, fun j ↦
    abs_sub_le_of_nonneg_of_le (hz0 _) (hzle _) (hz0 _) (hzle _)⟩
  have hi := hMz i
  simp only [Fintype.sum_sum_type, M, Sum.elim_inl, Sum.elim_inr] at hi
  rw [hI i (fun k ↦ z (.inr k))] at hi
  have h1 : ∑ j, (A i j : ℚ) * (z (.inl (.inl j)) - z (.inl (.inr j))) =
      ∑ j, (A i j : ℚ) * z (.inl (.inl j)) + ∑ j, ((-A i j : ℤ) : ℚ) * z (.inl (.inr j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  rw [h1]
  linarith [hz0 (.inr i)]

/-- **Farkas' lemma for inequality systems.** Let $A \in \mathbb{R}^{m \times n}$ and
$b \in \mathbb{R}^m$. If the system $\sum_j A_{ij} x_j \le b_i$ for $i = 1, \dots, m$ has no real
solution, then there is $y \in \mathbb{R}^m$ with $y \ge 0$, $\sum_i y_i A_{ij} = 0$ for every $j$,
and $\sum_i y_i b_i < 0$.

Source: [M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial
Optimization* (§0.1, Theorem (0.1.42), p. 13)][grotschel1988geometric]. -/
theorem exists_farkas_certificate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (h : ¬ ∃ x : Fin n → ℝ, ∀ i, ∑ j, A i j * x j ≤ b i) :
    ∃ y : Fin m → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ j, ∑ i, y i * A i j = 0) ∧ ∑ i, y i * b i < 0 := by
  -- the matrix `[A | -A]`, whose nonnegative solutions are the free solutions of `A x ≤ b`
  let A' : Matrix (Fin m) (Fin (n + n)) ℝ := fun i ↦ Fin.append (A i) (-A i)
  have hA' : ∀ i (u : Fin (n + n) → ℝ),
      (A'.mulVec u) i = ∑ j, A i j * (u (Fin.castAdd n j) - u (Fin.natAdd n j)) := by
    intro i u
    simp only [mulVec, dotProduct, Fin.sum_univ_add, A', Fin.append_left, Fin.append_right,
      Pi.neg_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hnot : ¬ ∃ u : Fin (n + n) → ℝ, (∀ k, 0 ≤ u k) ∧ ∀ i, (A'.mulVec u) i ≤ b i := by
    rintro ⟨u, -, hu⟩
    exact h ⟨fun j ↦ u (Fin.castAdd n j) - u (Fin.natAdd n j), fun i ↦ hA' i u ▸ hu i⟩
  rw [Matrix.exists_nonneg_mulVec_le_iff] at hnot
  push Not at hnot
  obtain ⟨y, hy0, hAy, hby⟩ := hnot
  refine ⟨y, hy0, fun j ↦ ?_, ?_⟩
  · have h1 := hAy (Fin.castAdd n j)
    have h2 := hAy (Fin.natAdd n j)
    rw [Matrix.mulVec_transpose] at h1 h2
    simp only [vecMul, dotProduct, A', Fin.append_left, Fin.append_right, Pi.neg_apply, mul_neg,
      Finset.sum_neg_distrib] at h1 h2
    linarith
  · have e : ∑ i, y i * b i = b ⬝ᵥ y := Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [e]
    exact hby

/-- **Feasibility survives a small relaxation of integer inequality systems.** Let
$A \in \mathbb{Z}^{m \times n}$ and $b \in \mathbb{Z}^m$ have all entries of absolute value at most
$K$, where $K \ge 1$, and let $\varepsilon \ge 0$ satisfy
$\varepsilon \, m \, (m ((n + 1) K^2 + 1))^m < 1$. If the relaxed system
$\sum_j A_{ij} x_j \le b_i + \varepsilon$ for $i = 1, \dots, m$ has a real solution, then so does
$\sum_j A_{ij} x_j \le b_i$. Otherwise Farkas' lemma gives $y \ge 0$ with $y^\top A = 0$ and
$y^\top b = -1$, which by the bound on basic solutions can be chosen with
$y_i \le (m ((n + 1) K^2 + 1))^m$; then a solution $x$ of the relaxed system would give
$0 = y^\top A x \le -1 + \varepsilon \sum_i y_i < 0$.

Source: derived here, from Farkas' lemma in the form of [M. Grötschel, L. Lovász, A. Schrijver,
*Geometric Algorithms and Combinatorial Optimization* (§0.1, Theorem (0.1.42),
p. 13)][grotschel1988geometric]. -/
theorem exists_le_of_exists_le_add {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (K : ℕ) (hK : 1 ≤ K) (hA : ∀ i j, |A i j| ≤ K) (hb : ∀ i, |b i| ≤ K) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ε * m * (((m * ((n + 1) * K ^ 2 + 1)) ^ m : ℕ) : ℝ) < 1)
    (h : ∃ x : Fin n → ℝ, ∀ i, ∑ j, (A i j : ℝ) * x j ≤ b i + ε) :
    ∃ x : Fin n → ℝ, ∀ i, ∑ j, (A i j : ℝ) * x j ≤ b i := by
  classical
  by_contra hno
  have hno' : ¬ ∃ x : Fin n → ℝ, ∀ i, ∑ j, (A.map (Int.cast : ℤ → ℝ)) i j * x j ≤ (b i : ℝ) := by
    simpa only [Matrix.map_apply] using hno
  obtain ⟨y, hy0, hyA, hyb⟩ := exists_farkas_certificate _ _ hno'
  simp only [Matrix.map_apply] at hyA
  -- the system `Aᵀ y = 0`, `bᵀ y = -1`, `y ≥ 0`, solved by the normalized certificate
  set s : ℝ := -∑ i, y i * b i with hs
  have hs0 : 0 < s := by linarith
  let M : Matrix (Fin n ⊕ Unit) (Fin m) ℤ := Sum.elim (fun j i ↦ A i j) (fun _ i ↦ b i)
  let d : Fin n ⊕ Unit → ℤ := Sum.elim 0 (fun _ ↦ -1)
  have hM : ∀ k i, |M k i| ≤ K := by
    rintro (j | _) i
    · exact hA i j
    · exact hb i
  have hd : ∀ k, |d k| ≤ K := by
    rintro (j | _)
    · simp [d]
    · simpa [d] using hK
  have hw0 : ∀ i, 0 ≤ y i / s := fun i ↦ div_nonneg (hy0 i) hs0.le
  have hMw : ∀ k, ∑ i, (M k i : ℝ) * (y i / s) = d k := by
    rintro (j | _)
    · have e : ∑ i, (A i j : ℝ) * (y i / s) = (∑ i, y i * A i j) / s := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      simp only [M, d, Sum.elim_inl, Pi.zero_apply, Int.cast_zero]
      rw [e, hyA j, zero_div]
    · have e : ∑ i, (b i : ℝ) * (y i / s) = (∑ i, y i * b i) / s := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      simp only [M, d, Sum.elim_inr]
      rw [e, show ∑ i, y i * (b i : ℝ) = -s by rw [hs, neg_neg], neg_div, div_self hs0.ne']
      push_cast
      rfl
  obtain ⟨z, hz0, hMz, hzle⟩ := exists_rat_nonneg_eq_bounded' M d K hM hd hw0 hMw
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hzle
  set D : ℝ := (((m * ((n + 1) * K ^ 2 + 1)) ^ m : ℕ) : ℝ) with hD
  have hzA : ∀ j, ∑ i, (A i j : ℝ) * (z i : ℝ) = 0 := by
    intro j
    have := hMz (.inl j)
    simp only [M, d, Sum.elim_inl, Pi.zero_apply, Int.cast_zero] at this
    exact_mod_cast this
  have hzb : ∑ i, (b i : ℝ) * (z i : ℝ) = -1 := by
    have := hMz (.inr ())
    simp only [M, d, Sum.elim_inr] at this
    exact_mod_cast this
  have hzD : ∀ i, (z i : ℝ) ≤ D := fun i ↦ by
    rw [hD]
    exact_mod_cast hzle i
  obtain ⟨x, hx⟩ := h
  -- `0 = zᵀ A x ≤ zᵀ (b + ε) = -1 + ε ∑ z < 0`
  have h0 : ∑ i, (z i : ℝ) * ∑ j, (A i j : ℝ) * x j = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    calc ∑ i, (z i : ℝ) * ((A i j : ℝ) * x j) = (∑ i, (A i j : ℝ) * (z i : ℝ)) * x j := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = 0 := by rw [hzA j, zero_mul]
  have h1 : ∑ i, (z i : ℝ) * ∑ j, (A i j : ℝ) * x j ≤ ∑ i, (z i : ℝ) * (b i + ε) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx i) (by exact_mod_cast hz0 i)
  have h2 : ∑ i, (z i : ℝ) * (b i + ε) = -1 + ε * ∑ i, (z i : ℝ) := by
    rw [← hzb, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h3 : ∑ i, (z i : ℝ) ≤ m * D := by
    calc ∑ i, (z i : ℝ) ≤ ∑ _i : Fin m, D := Finset.sum_le_sum fun i _ ↦ hzD i
      _ = m * D := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h4 : ε * ∑ i, (z i : ℝ) ≤ ε * (m * D) := mul_le_mul_of_nonneg_left h3 hε0
  have h5 : ε * (m * D) < 1 := by
    rw [← mul_assoc]
    exact hε
  linarith

end MathlibExt.Analysis.Convex.LinearFeasibility
