/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ZeroSumLP

/-! # Optimal strategies for diagonal zero-sum games -/

public section

open Convexity Finset Matrix
open MathlibExt.GameTheory.ZeroSumLP MathlibExt.GameTheory.ZeroSumOptimal

namespace MathlibExt.GameTheory.DiagonalGame

variable {n : ℕ}

/-- **Zero value and the two optimal support sets.**
Consider a finite square zero-sum game with real diagonal entries $d_i$ and all other entries
zero. Row maximizes and column minimizes the expected row payoff. Suppose at least one entry
of the diagonal is nonnegative and at least one is nonpositive; these may be the same zero
entry, and in particular the action set is nonempty. The maximin value is zero. Among mixed
strategies (nonnegative vectors summing to one), a row strategy $p$ is optimal exactly when
$p_i=0$ wherever $d_i<0$. A column strategy $q$ is optimal exactly when $q_i=0$ wherever
$d_i>0$. Neither player faces a support restriction at a zero diagonal entry.

Source: Haolin Liu, open preprint [arXiv:2012.01269v1](https://arxiv.org/pdf/2012.01269v1),
2 December 2020, §4, pp. 2–3: Lemmas 2–3 and Theorem 1, value clause (1), for the value zero;
Lemma 2 and its proof for the row player's characterization when some $d_i<0$ (the statement
gives $p_i=0$ wherever $d_i<0$, and the proof's first sentence shows that every such $p$
guarantees zero); and the first sentence of the proof of Lemma 3 for the case with no negative
entry (a zero diagonal entry gives every row strategy's payoff vector a zero entry, and all its
entries are then nonnegative). The column-player characterization and the remark on zero entries
are derived here. Theorem 1, strategy clause (1), puts the column player's zero entries at the
negative diagonal entries as well; the correct condition, proved here, is at the positive
entries. -/
theorem zero_value_and_supports (d : Fin n → ℝ) (hpos : ∃ i, 0 ≤ d i) (hneg : ∃ j, d j ≤ 0) :
    matrixGameValue (diagonal d) = 0 ∧
    (∀ p : StdSimplex ℝ (Fin n), IsMaximinStrategy (diagonal d) p ↔
      ∀ i, d i < 0 → p.weights i = 0) ∧
    (∀ q : StdSimplex ℝ (Fin n), IsMinimaxStrategy (diagonal d) q ↔
      ∀ i, 0 < d i → q.weights i = 0) := by
  obtain ⟨a, ha⟩ := hpos
  obtain ⟨b, hb⟩ := hneg
  have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
  have hv := (matrixGameValue_eq_of_certificate (A := diagonal d)
    (StdSimplex.single a) (StdSimplex.single b) (t := 0) (fun j => by
      rw [vecMul_diagonal]
      by_cases h : j = a <;> simp [h, ha]) (fun i => by
      rw [mulVec_diagonal]
      by_cases h : i = b <;> simp [h, hb])).1
  refine ⟨hv, ?_, ?_⟩
  · intro p
    rw [isMaximinStrategy_iff hn hn, hv]
    simp only [vecMul_diagonal]
    constructor
    · intro h i hi
      exact le_antisymm (nonpos_of_mul_nonneg_left (h i) hi) (p.weights_nonneg i)
    · intro h i
      rcases lt_or_ge (d i) 0 with hi | hi
      · simp [h i hi]
      · exact mul_nonneg (p.weights_nonneg i) hi
  · intro q
    rw [isMinimaxStrategy_iff hn hn, hv]
    simp only [mulVec_diagonal]
    constructor
    · intro h i hi
      exact le_antisymm (nonpos_of_mul_nonpos_right (h i) hi) (q.weights_nonneg i)
    · intro h i
      rcases le_or_gt (d i) 0 with hi | hi
      · exact mul_nonpos_of_nonpos_of_nonneg hi (q.weights_nonneg i)
      · simp [h i hi]

private theorem eq_of_le {p q : StdSimplex ℝ (Fin n)} (h : ∀ i, p.weights i ≤ q.weights i) :
    p = q := by
  apply StdSimplex.ext
  apply Finsupp.ext
  exact fun i => (sum_eq_sum_iff_of_le (fun j _ => h j)).1
    (p.total_of_fintype.trans q.total_of_fintype.symm) i (mem_univ _)

/-- **Reciprocal value and unique strategies for a strictly one-sign diagonal.**
Let $n>0$ and consider a real $n\times n$ zero-sum matrix game with payoff $d_i$ when both
players choose $i$, and zero otherwise. Row maximizes the expected payoff and column minimizes
it. Suppose either every $d_i$ is strictly positive or every $d_i$ is strictly negative. Set
$D=\sum_j d_j^{-1}$. Then $D\ne0$ and the maximin value is $v=1/D$. There is a strictly
positive probability vector $s$ with entries $s_i=v/d_i$. For either player a mixed strategy
(nonnegative entries summing to one) is optimal if and only if it equals $s$.

Source: Haolin Liu, open preprint [arXiv:2012.01269v1](https://arxiv.org/pdf/2012.01269v1),
2 December 2020,
§4, Theorem 1, p. 3, part (2) of the value and strategy statements (strict same-sign case). -/
theorem same_sign_value_and_strategies (hn : 0 < n) (d : Fin n → ℝ)
    (hd : (∀ i, 0 < d i) ∨ (∀ i, d i < 0)) :
    let D := ∑ i, (d i)⁻¹
    D ≠ 0 ∧ matrixGameValue (diagonal d) = D⁻¹ ∧ ∃ s : StdSimplex ℝ (Fin n),
      (∀ i, s.weights i = D⁻¹ / d i ∧ 0 < s.weights i) ∧
      (∀ p, IsMaximinStrategy (diagonal d) p ↔ p = s) ∧
      (∀ q, IsMinimaxStrategy (diagonal d) q ↔ q = s) := by
  let D := ∑ i, (d i)⁻¹
  let v := D⁻¹
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have sign : D ≠ 0 ∧ ∀ i, 0 < v / d i := by
    rcases hd with pos | neg
    · have h : 0 < D := sum_pos (fun i _ => inv_pos.mpr (pos i)) univ_nonempty
      exact ⟨h.ne', fun i => div_pos (inv_pos.mpr h) (pos i)⟩
    · have h : D < 0 := sum_neg (fun i _ => inv_neg''.mpr (neg i)) univ_nonempty
      exact ⟨h.ne, fun i => div_pos_of_neg_of_neg (inv_neg''.mpr h) (neg i)⟩
  have hnz (i) : d i ≠ 0 := hd.elim (fun h => (h i).ne') (fun h => (h i).ne)
  have hsum : ∑ i, v / d i = 1 := by
    simp only [div_eq_mul_inv, ← mul_sum]
    exact inv_mul_cancel₀ sign.1
  let s : StdSimplex ℝ (Fin n) := ⟨Finsupp.equivFunOnFinite.symm (fun i => v / d i),
    fun i => (sign.2 i).le, by simpa [Finsupp.sum_fintype] using hsum⟩
  have hs (i) : s.weights i = v / d i := rfl
  have cert := matrixGameValue_eq_of_certificate (A := diagonal d) s s (t := v)
    (fun j => by rw [vecMul_diagonal, hs, div_mul_cancel₀ _ (hnz j)])
    (fun i => by rw [mulVec_diagonal, mul_comm, hs, div_mul_cancel₀ _ (hnz i)])
  refine ⟨sign.1, cert.1, s, fun i => ⟨hs i, sign.2 i⟩, ?_, ?_⟩
  · intro p
    refine ⟨fun hp => ?_, fun e => e ▸ cert.2.1⟩
    have h := (isMaximinStrategy_iff hn hn _ p).mp hp
    simp only [cert.1, vecMul_diagonal] at h
    rcases hd with pos | neg
    · exact (eq_of_le (p := s) fun i => (div_le_iff₀ (pos i)).2 (h i)).symm
    · exact eq_of_le (q := s) fun i => (le_div_iff_of_neg (neg i)).2 (h i)
  · intro q
    refine ⟨fun hq => ?_, fun e => e ▸ cert.2.2⟩
    have h := (isMinimaxStrategy_iff hn hn _ q).mp hq
    simp only [cert.1, mulVec_diagonal] at h
    rcases hd with pos | neg
    · exact eq_of_le (q := s) fun i => (le_div_iff₀ (pos i)).2 ((mul_comm _ _).trans_le (h i))
    · exact (eq_of_le (p := s) fun i =>
        (div_le_iff_of_neg (neg i)).2 ((mul_comm _ _).trans_le (h i))).symm

/-- **Value formula for every finite nonempty diagonal game.**
Let $n$ be a positive integer and $d$ an arbitrary real vector of length $n$. In the two-player
zero-sum game the row player receives $d_i$ for matching indices $i$ and zero for a mismatch.
Row maximizes and column minimizes expected payoff over probability vectors. If all $d_i>0$ or
all $d_i<0$, the maximin value is the inverse of $\sum_i 1/d_i$. In every other case, including
any diagonal containing zero, the value is zero.

Source: Haolin Liu, open preprint [arXiv:2012.01269v1](https://arxiv.org/pdf/2012.01269v1),
2 December 2020, §4, Theorem 1, pp. 2–3 (value clauses). -/
theorem value_eq (hn : 0 < n) (d : Fin n → ℝ) :
    matrixGameValue (diagonal d) =
      if (∀ i, 0 < d i) ∨ (∀ i, d i < 0) then (∑ i, (d i)⁻¹)⁻¹ else 0 := by
  split_ifs with h
  · exact (same_sign_value_and_strategies hn d h).2.1
  · push Not at h
    exact (zero_value_and_supports d h.2 h.1).1

end MathlibExt.GameTheory.DiagonalGame
