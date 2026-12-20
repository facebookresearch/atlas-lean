/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MultipleZeta.OOZDuality
import Mathlib.Data.Nat.Choose.Sum


/-!
# Coefficients of block-index OOZ-qMZVs

Zero slots in each open gap contribute binomial coefficients. The finite block sum
then gives each coefficient of the Ohno–Okuda–Zudilin q-multiple zeta value.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Proposition 11 (`integers-2024-A6-prop-11`).
-/

open PowerSeries Finset

namespace MetaMathlibExt

private lemma ooz_zero_run_nil (t M : ℕ) :
    oozQMZVPartial (List.replicate t 0) M = ((M - 1).choose t : ℚ⟦X⟧) := by
  induction t generalizing M with
  | zero => simp [oozQMZVPartial]
  | succ t ih =>
    simp only [List.replicate_succ, oozQMZVPartial, pow_zero, one_mul, ih,
      ← Nat.cast_sum]
    rw [← Ico_add_one_left_eq_Ioo, sum_Ico_eq_sum_range]
    simp only [zero_add, Nat.add_sub_cancel_left]
    cases M with
    | zero => simp
    | succ M =>
      simp only [Nat.succ_sub_one]
      cases M with
      | zero => simp
      | succ M =>
        rw [← Nat.sum_Icc_choose M t]
        congr 1
        symm
        apply sum_subset
        · intro i hi
          have := (mem_Icc.mp hi).2
          exact mem_range.mpr (by omega)
        · intro i hi hn
          exact Nat.choose_eq_zero_of_lt (by
            simp only [mem_Icc, not_and_or, mem_range] at hi hn
            omega)
private lemma ooz_zero_run_cons (t k : ℕ) (ks : List ℕ) (M : ℕ) :
    oozQMZVPartial (List.replicate t 0 ++ k :: ks) M =
      ∑ a ∈ Ioo 0 M, ((M - a - 1).choose t : ℚ⟦X⟧) *
        (((1 - X ^ a)⁻¹) ^ k * oozQMZVPartial ks a) := by
  induction t generalizing M with
  | zero => simp [oozQMZVPartial]
  | succ t ih =>
    simp only [List.replicate_succ, List.cons_append, oozQMZVPartial, pow_zero, one_mul, ih]
    simp only [← Ico_add_one_left_eq_Ioo, zero_add]
    rw [← sum_Ico_Ico_comm']
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_mul, ← Nat.cast_sum, sum_Ico_eq_sum_range]
    simp only [show ∀ i : ℕ, a + 1 + i - a - 1 = i by omega]
    congr 2
    have he : M - (a + 1) = M - a - 1 := by omega
    rw [he]
    cases h : M - a - 1 with
    | zero => simp
    | succ b =>
      rw [← Nat.sum_Icc_choose b t]
      symm
      apply sum_subset
      · intro i hi
        exact mem_range.mpr (by have := (mem_Icc.mp hi).2; omega)
      · intro i hi hn
        exact Nat.choose_eq_zero_of_lt (by
          simp only [mem_Icc, not_and_or, mem_range] at hi hn
          omega)
private lemma ooz_blocks_weighted (r : ℕ) (k d : Fin r → ℕ) (f : ℕ → ℚ⟦X⟧) (t M : ℕ) :
    (match List.ofFn (fun j => (k j, d j)) with
    | [] => f 0 * oozQMZVPartial (List.replicate t 0) M
    | p :: ps => ∑ a ∈ Ioo 0 M, ((M - a - 1).choose t : ℚ⟦X⟧) * f a *
        ((1 - X ^ a)⁻¹) ^ p.1 * oozQMZVPartial
          (List.replicate p.2 0 ++ szBlockIndex (ps.map fun q => (q.1, q.2 + 1))) a) =
      ∑ m ∈ (Fintype.piFinset fun _ : Fin r => range M) with
        StrictAnti m ∧ ∀ j, 0 < m j,
        f (if h : 0 < r then m ⟨0, h⟩ else 0) *
        ((M - (if h : 0 < r then m ⟨0, h⟩ else 0) - 1).choose t : ℚ⟦X⟧) *
          ∏ j : Fin r, ((m j - (if h : j.val + 1 < r then m ⟨j.val + 1, h⟩ else 0) - 1).choose
            (d j) : ℚ⟦X⟧) * ((1 - X ^ m j)⁻¹) ^ k j := by
  classical
  induction r generalizing f t M with
  | zero =>
    simpa [szBlockIndex, Fintype.piFinset_of_isEmpty,
      show ∀ m : Fin 0 → ℕ, StrictAnti m from fun m i => Fin.elim0 i] using
      congrArg (fun q : ℚ⟦X⟧ => f 0 * q) (ooz_zero_run_nil t M)
  | succ r ih =>
    rw [List.ofFn_succ]
    simp only [List.map_ofFn, Function.comp_def]
    have ht (u B : ℕ) : oozQMZVPartial (List.replicate u 0 ++ szBlockIndex
        (List.ofFn fun j : Fin r => (k j.succ, d j.succ + 1))) B =
        (match List.ofFn (fun j : Fin r => (k j.succ, d j.succ)) with
        | [] => (1 : ℚ⟦X⟧) * oozQMZVPartial (List.replicate u 0) B
        | p :: ps => ∑ a ∈ Ioo 0 B, ((B - a - 1).choose u : ℚ⟦X⟧) * 1 *
            ((1 - X ^ a)⁻¹) ^ p.1 * oozQMZVPartial
              (List.replicate p.2 0 ++ szBlockIndex (ps.map fun q => (q.1, q.2 + 1))) a) := by
      cases r with
      | zero => simp [szBlockIndex]
      | succ r =>
        simp only [List.ofFn_succ, List.map_ofFn, Function.comp_def]
        simp only [szBlockIndex, List.map_cons, List.flatten_cons, Nat.add_sub_cancel,
          List.cons_append, mul_one]
        simpa only [mul_assoc] using ooz_zero_run_cons u (k (Fin.succ 0)) _ B
    simp_rw [ht, ih (fun j => k j.succ) (fun j => d j.succ) (fun _ => 1), one_mul, mul_sum]
    rw [sum_sigma']
    refine sum_nbij' (fun p : Σ _ : ℕ, Fin r → ℕ => Fin.cons p.1 p.2)
      (fun m : Fin (r + 1) → ℕ => ⟨m 0, Fin.tail m⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨ha, hm⟩ := mem_sigma.mp hp
      obtain ⟨hb, hs, hpos⟩ := mem_filter.mp hm
      refine mem_filter.mpr ⟨?_, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        refine Fin.cases (mem_range.mpr (mem_Ioo.mp ha).2) fun j => ?_
        exact mem_range.mpr ((mem_range.mp (Fintype.mem_piFinset.mp hb j)).trans
          (mem_Ioo.mp ha).2)
      · intro i j hij
        revert i
        refine Fin.cases ?_ (fun j' => ?_) j
        · intro i hij
          exact (Nat.not_lt_zero i.val hij).elim
        · intro i
          refine Fin.cases (fun _ => ?_) (fun i' hij => ?_) i
          · exact mem_range.mp (Fintype.mem_piFinset.mp hb j')
          · exact hs (Fin.succ_lt_succ_iff.mp hij)
      · exact Fin.cases (mem_Ioo.mp ha).1 hpos
    · intro m hm
      obtain ⟨hb, hs, hpos⟩ := mem_filter.mp hm
      refine mem_sigma.mpr ⟨mem_Ioo.mpr ⟨hpos 0,
        mem_range.mp (Fintype.mem_piFinset.mp hb 0)⟩, mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
      · exact Fintype.mem_piFinset.mpr fun j => mem_range.mpr (hs (Fin.succ_pos j))
      · exact fun i j hij => hs (Fin.succ_lt_succ_iff.mpr hij)
      · exact fun j => hpos j.succ
    · intro p _
      simp
    · intro m _
      exact Fin.cons_self_tail m
    · intro p _
      rw [Fin.prod_univ_succ]
      have hzero : (if h : (0 : Fin (r + 1)).val + 1 < r + 1 then
          (Fin.cons p.1 p.2 : Fin (r + 1) → ℕ) ⟨(0 : Fin (r + 1)).val + 1, h⟩ else 0) =
          (if h : 0 < r then p.2 ⟨0, h⟩ else 0) := by
        by_cases h : 0 < r
        · simpa only [Fin.succ_mk, Fin.val_zero, zero_add, dite_eq_left h,
            dite_eq_left (show 1 < r + 1 by omega)] using
            (@Fin.cons_succ r (fun _ => ℕ) p.1 p.2 ⟨0, h⟩)
        · simp [h, show ¬ 1 < r + 1 by omega]
      have hsucc (j : Fin r) : (if h : j.succ.val + 1 < r + 1 then
          (Fin.cons p.1 p.2 : Fin (r + 1) → ℕ) ⟨j.succ.val + 1, h⟩ else 0) =
          (if h : j.val + 1 < r then p.2 ⟨j.val + 1, h⟩ else 0) := by
        by_cases h : j.val + 1 < r
        · simpa only [Fin.succ_mk, Fin.val_succ, dite_eq_left h,
            dite_eq_left (show j.val + 1 + 1 < r + 1 by omega)] using
            (@Fin.cons_succ r (fun _ => ℕ) p.1 p.2 ⟨j.val + 1, h⟩)
        · simp only [Fin.val_succ, dite_eq_right h,
            dite_eq_right (show ¬ j.val + 1 + 1 < r + 1 by omega)]
      simp only [Nat.zero_lt_succ, dite_true, Fin.cons_zero, Fin.cons_succ, hzero, hsucc]
      ac_rfl

/-- **Generating series of OOZ-qMZVs, coefficientwise.** Let $r$ and $N$ be natural numbers and
let $k_1, \dots, k_r \ge 1$ and $d_1, \dots, d_r \ge 0$ be integers. Writing $\{0\}^d$ for $d$
consecutive zeros, the coefficient of $q^N$ in the Ohno–Okuda–Zudilin qMZV
$\zeta_q^{\mathrm{OOZ}}(k_1, \{0\}^{d_1}, \dots, k_r, \{0\}^{d_r})$ equals the coefficient of
$q^N$ in
$$\sum q^{m_1} \prod_{j=1}^r \binom{m_j - m_{j+1} - 1}{d_j} \frac{1}{(1 - q^{m_j})^{k_j}},$$
the sum running over integers $N \ge m_1 > m_2 > \dots > m_r > 0$, where $m_{r+1} := 0$ and the
factor $q^{m_1}$ is read as $1$ when $r = 0$.

In the untruncated sum, the summands with $m_1 > N$ have $q$-adic order greater than $N$. Let
$\mathfrak{oz}(X; Y)$ be the paper's generating series of OOZ-qMZVs of depth $r$ in the variables
$X_1, \dots, X_r$ and $Y_1, \dots, Y_r$ over $\mathbb{Q}[[q]]$. The statement compares the
coefficients of $\prod_j X_j^{k_j}/k_j! \, Y_j^{d_j}$ on both sides of the paper's identity
$\mathfrak{oz}(X; Y) = \sum q^{m_1} \prod_j (1 + Y_j)^{m_j - m_{j+1} - 1}
(e^{X_j/(1 - q^{m_j})} - 1)$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Proposition 11 (`integers-2024-A6-prop-11`). -/
public theorem coeff_oozQMZV_szBlockIndex_eq_sum_choose (r : ℕ) (k d : Fin r → ℕ)
    (hk : ∀ j, 1 ≤ k j) (N : ℕ) :
    coeff N (oozQMZV (szBlockIndex (List.ofFn fun j => (k j, d j + 1)))) =
      coeff N (∑ m ∈ (Fintype.piFinset fun _ : Fin r => Finset.range (N + 1)) with
          StrictAnti m ∧ ∀ j, 0 < m j,
        X ^ (if h : 0 < r then m ⟨0, h⟩ else 0) *
          ∏ j : Fin r, ((((m j - (if h : j.val + 1 < r then m ⟨j.val + 1, h⟩ else 0) - 1).choose
            (d j) : ℕ) : ℚ⟦X⟧) * ((1 - X ^ m j)⁻¹) ^ k j))
    := by
  classical
  have h := ooz_blocks_weighted r k d (fun a => X ^ a) 0 (N + 1)
  cases r with
  | zero =>
    simpa [szBlockIndex, oozQMZV, oozQMZVPartial] using congrArg (coeff N) h
  | succ r =>
    rw [List.ofFn_succ] at h
    simpa only [List.ofFn_succ, szBlockIndex, List.map_cons, List.flatten_cons,
      List.map_ofFn, Function.comp_def, Nat.add_sub_cancel, List.cons_append,
      oozQMZV, coeff_mk, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul,
      mul_assoc] using congrArg (coeff N) h

end MetaMathlibExt
