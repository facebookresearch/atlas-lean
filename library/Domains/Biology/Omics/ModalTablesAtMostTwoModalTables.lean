/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Probability.Distributions.Hypergeometric
public import Domains.Biology.Omics.QuaternaryScore
public import Domains.Biology.Omics.ModalTables

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp

/-!
# At most two modal tables in a fixed-score class

`WantedExt.Biology.ModalTablesWanted.fixedScoreClass` fixes the margins, correctness score
and two diagonal entries of a table.

## Main results

* `WantedExt.Biology.ModalTablesWanted.atMostTwo_modal_tables`: class connectivity,
  uniqueness of the index, adjacency of modes and unimodality.

Source: C. T. Fakhry, P. Choudhary, A. Gutteridge, B. Sidders, P. Chen, D. Ziemek,
and K. Zarringhalam, "Interpreting transcriptional changes using causal graphs: new methods
and their practical utility on public networks", BMC Bioinformatics (2016), Methods,
"Model", Definitions 1-2, Theorem 1 and Eqs. (9)-(10),
https://doi.org/10.1186/s12859-016-1181-8.
-/

@[expose] public section

namespace WantedExt.Biology.ModalTablesWanted

open Finset WantedExt.Biology.QuaternaryScoreWanted Domains.Biology.Omics.ModalTables

def fixedScoreClass (q n : Fin 3 → ℕ) (S : ℤ) (cPP cMM : ℕ) :
    Set (Matrix (Fin 3) (Fin 3) ℕ) :=
  {t | HasMargins 3 3 t q n ∧ correctnessScore3 t = S ∧ t 0 0 = cPP ∧ t 1 1 = cMM}

private lemma coordinates (q n : Fin 3 → ℕ) (S : ℤ) (cPP cMM : ℕ)
    (a b : Matrix (Fin 3) (Fin 3) ℕ)
    (ha : a ∈ fixedScoreClass q n S cPP cMM)
    (hb : b ∈ fixedScoreClass q n S cPP cMM) :
    a 0 0 = b 0 0 ∧ a 1 1 = b 1 1 ∧
    a 0 1 + a 1 0 = b 0 1 + b 1 0 ∧
    a 0 2 + b 1 0 = b 0 2 + a 1 0 ∧
    a 1 2 + a 1 0 = b 1 2 + b 1 0 ∧
    a 2 0 + a 1 0 = b 2 0 + b 1 0 ∧
    a 2 1 + b 1 0 = b 2 1 + a 1 0 ∧ a 2 2 = b 2 2 := by
  rcases ha with ⟨⟨har, hac⟩, has, ha0, ha1⟩
  rcases hb with ⟨⟨hbr, hbc⟩, hbs, hb0, hb1⟩
  have r0 := (har 0).trans (hbr 0).symm
  have r1 := (har 1).trans (hbr 1).symm
  have r2 := (har 2).trans (hbr 2).symm
  have c0 := (hac 0).trans (hbc 0).symm
  have c1 := (hac 1).trans (hbc 1).symm
  simp only [Fin.sum_univ_three] at r0 r1 r2 c0 c1
  simp only [correctnessScore3] at has hbs
  omega

private lemma index_unique (q n : Fin 3 → ℕ) (S : ℤ) (cPP cMM : ℕ)
    (a b : Matrix (Fin 3) (Fin 3) ℕ)
    (ha : a ∈ fixedScoreClass q n S cPP cMM)
    (hb : b ∈ fixedScoreClass q n S cPP cMM) (h : a 1 0 = b 1 0) : a = b := by
  rcases coordinates q n S cPP cMM a b ha hb with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num at * <;> omega

private lemma move_class (q n : Fin 3 → ℕ) (S : ℤ) (cPP cMM : ℕ)
    (t : Matrix (Fin 3) (Fin 3) ℕ) (ht : t ∈ fixedScoreClass q n S cPP cMM)
    (h10 : 1 ≤ t 1 0) (h02 : 1 ≤ t 0 2) (h21 : 1 ≤ t 2 1) :
    sigma1 t ∈ fixedScoreClass q n S cPP cMM ∧ (sigma1 t) 1 0 + 1 = t 1 0 := by
  rcases ht with ⟨⟨hr, hc⟩, hs, h0, h1⟩
  have rows (i : Fin 3) := hr i
  have cols (j : Fin 3) := hc j
  simp only [Fin.sum_univ_three] at rows cols
  simp only [correctnessScore3] at hs
  constructor
  · refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro i
      have hi := rows i
      fin_cases i <;> simp [Fin.sum_univ_three, sigma1] <;> norm_num at * <;> omega
    · intro j
      have hj := cols j
      fin_cases j <;> simp [Fin.sum_univ_three, sigma1] <;> norm_num at * <;> omega
    · simp only [correctnessScore3]
      simp [sigma1]
      omega
    · simpa [sigma1] using h0
    · simpa [sigma1] using h1
  · simp [sigma1]
    omega

private lemma move_positive (q n : Fin 3 → ℕ) (S : ℤ) (cPP cMM : ℕ)
    (a b : Matrix (Fin 3) (Fin 3) ℕ)
    (ha : a ∈ fixedScoreClass q n S cPP cMM)
    (hb : b ∈ fixedScoreClass q n S cPP cMM) (h : a 1 0 < b 1 0) :
    1 ≤ b 1 0 ∧ 1 ≤ b 0 2 ∧ 1 ≤ b 2 1 := by
  rcases coordinates q n S cPP cMM a b ha hb with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  omega

private lemma adjacent (q n : Fin 3 → ℕ) (S : ℤ) (cPP cMM : ℕ)
    (a b : Matrix (Fin 3) (Fin 3) ℕ)
    (ha : a ∈ fixedScoreClass q n S cPP cMM)
    (hb : b ∈ fixedScoreClass q n S cPP cMM) (h : a 1 0 = b 1 0 + 1) :
    sigma1 a = b := by
  obtain ⟨h10, h02, h21⟩ := move_positive q n S cPP cMM b a hb ha (by omega)
  obtain ⟨hm, hi⟩ := move_class q n S cPP cMM a ha h10 h02 h21
  exact index_unique q n S cPP cMM (sigma1 a) b hm hb (by omega)

private lemma reach (q n : Fin 3 → ℕ) (S : ℤ) (cPP cMM d : ℕ)
    (a b : Matrix (Fin 3) (Fin 3) ℕ)
    (ha : a ∈ fixedScoreClass q n S cPP cMM)
    (hb : b ∈ fixedScoreClass q n S cPP cMM)
    (k : ℕ) (hak : a 1 0 ≤ k) (hbk : b 1 0 = k + d) :
    ∃ c ∈ fixedScoreClass q n S cPP cMM, c 1 0 = k := by
  induction d generalizing b with
  | zero => exact ⟨b, hb, by omega⟩
  | succ d ih =>
    obtain ⟨h10, h02, h21⟩ := move_positive q n S cPP cMM a b ha hb (by omega)
    obtain ⟨hm, hi⟩ := move_class q n S cPP cMM b hb h10 h02 h21
    exact ih (sigma1 b) hm (by omega)

private lemma interval (q n : Fin 3 → ℕ) (S : ℤ) (cPP cMM : ℕ)
    (a b : Matrix (Fin 3) (Fin 3) ℕ)
    (ha : a ∈ fixedScoreClass q n S cPP cMM)
    (hb : b ∈ fixedScoreClass q n S cPP cMM)
    (k : ℕ) (hak : a 1 0 ≤ k) (hkb : k ≤ b 1 0) :
    ∃ c ∈ fixedScoreClass q n S cPP cMM, c 1 0 = k := by
  exact reach q n S cPP cMM (b 1 0 - k) a b ha hb k hak (by omega)

private noncomputable def down (t : Matrix (Fin 3) (Fin 3) ℕ) : ℝ :=
  (t 1 0 : ℝ) * t 0 2 * t 2 1

private noncomputable def up (t : Matrix (Fin 3) (Fin 3) ℕ) : ℝ :=
  ((t 0 1 : ℝ) + 1) * ((t 1 2 : ℝ) + 1) * ((t 2 0 : ℝ) + 1)

private lemma weight_pos (t : Matrix (Fin 3) (Fin 3) ℕ) : 0 < tableProb3 t := by
  unfold tableProb3
  positivity

private lemma up_pos (t : Matrix (Fin 3) (Fin 3) ℕ) : 0 < up t := by
  unfold up
  positivity

private lemma recurrence (t : Matrix (Fin 3) (Fin 3) ℕ)
    (h10 : 1 ≤ t 1 0) (h02 : 1 ≤ t 0 2) (h21 : 1 ≤ t 2 1) :
    tableProb3 (sigma1 t) * up t = tableProb3 t * down t := by
  have f10 : (Nat.factorial (t 1 0) : ℝ) = (t 1 0 : ℝ) * Nat.factorial (t 1 0 - 1) := by
    exact_mod_cast (Nat.mul_factorial_pred (show t 1 0 ≠ 0 by omega)).symm
  have f02 : (Nat.factorial (t 0 2) : ℝ) = (t 0 2 : ℝ) * Nat.factorial (t 0 2 - 1) := by
    exact_mod_cast (Nat.mul_factorial_pred (show t 0 2 ≠ 0 by omega)).symm
  have f21 : (Nat.factorial (t 2 1) : ℝ) = (t 2 1 : ℝ) * Nat.factorial (t 2 1 - 1) := by
    exact_mod_cast (Nat.mul_factorial_pred (show t 2 1 ≠ 0 by omega)).symm
  simp only [tableProb3, Fin.prod_univ_three, up, down]
  simp only [sigma1, Fin.isValue, zero_ne_one, and_false, ↓reduceIte, and_true, Fin.reduceEq,
    and_self, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, one_ne_zero, one_div,
    mul_inv_rev]
  rw [f10, f02, f21]
  field_simp

private lemma ratios (q n : Fin 3 → ℕ) (S : ℤ) (cPP cMM : ℕ)
    (a b : Matrix (Fin 3) (Fin 3) ℕ)
    (ha : a ∈ fixedScoreClass q n S cPP cMM)
    (hb : b ∈ fixedScoreClass q n S cPP cMM) (h : a 1 0 < b 1 0)
    (h02 : 1 ≤ a 0 2) (h21 : 1 ≤ a 2 1) :
    down a < down b ∧ up b ≤ up a := by
  rcases coordinates q n S cPP cMM a b ha hb with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have h10 : (a 1 0 : ℝ) < b 1 0 := by exact_mod_cast h
  have h02' : (a 0 2 : ℝ) ≤ b 0 2 := by exact_mod_cast (show a 0 2 ≤ b 0 2 by omega)
  have h21' : (a 2 1 : ℝ) ≤ b 2 1 := by exact_mod_cast (show a 2 1 ≤ b 2 1 by omega)
  have h01 : (b 0 1 : ℝ) + 1 ≤ (a 0 1 : ℝ) + 1 := by
    exact_mod_cast (show b 0 1 + 1 ≤ a 0 1 + 1 by omega)
  have h12 : (b 1 2 : ℝ) + 1 ≤ (a 1 2 : ℝ) + 1 := by
    exact_mod_cast (show b 1 2 + 1 ≤ a 1 2 + 1 by omega)
  have h20 : (b 2 0 : ℝ) + 1 ≤ (a 2 0 : ℝ) + 1 := by
    exact_mod_cast (show b 2 0 + 1 ≤ a 2 0 + 1 by omega)
  have p02 : 0 < (a 0 2 : ℝ) := by exact_mod_cast h02
  have p21 : 0 < (a 2 1 : ℝ) := by exact_mod_cast h21
  constructor
  · unfold down
    calc
      (a 1 0 : ℝ) * a 0 2 * a 2 1 < (b 1 0 : ℝ) * a 0 2 * a 2 1 :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h10 p02) p21
      _ ≤ (b 1 0 : ℝ) * b 0 2 * b 2 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h02' (by positivity)) h21'
          (by positivity) (by positivity)
  · unfold up
    exact mul_le_mul (mul_le_mul h01 h12 (by positivity) (by positivity)) h20
      (by positivity) (by positivity)

private lemma chain (f : Matrix (Fin 3) (Fin 3) ℕ → ℝ)
    (q n : Fin 3 → ℕ) (S : ℤ) (cPP cMM d : ℕ)
    (a b : Matrix (Fin 3) (Fin 3) ℕ)
    (ha : a ∈ fixedScoreClass q n S cPP cMM)
    (hb : b ∈ fixedScoreClass q n S cPP cMM) (h : b 1 0 = a 1 0 + d)
    (hstep : ∀ t ∈ fixedScoreClass q n S cPP cMM,
      a 1 0 < t 1 0 → t 1 0 ≤ b 1 0 → f (sigma1 t) ≤ f t) : f a ≤ f b := by
  induction d generalizing b with
  | zero =>
    have he := index_unique q n S cPP cMM a b ha hb (by omega)
    simp [he]
  | succ d ih =>
    obtain ⟨h10, h02, h21⟩ := move_positive q n S cPP cMM a b ha hb (by omega)
    obtain ⟨hm, hi⟩ := move_class q n S cPP cMM b hb h10 h02 h21
    have hrec := ih (sigma1 b) hm (by omega) (by
      intro t ht hat htb
      exact hstep t ht hat (by omega))
    exact hrec.trans (hstep b hb (by omega) le_rfl)

private lemma index_bound (q n : Fin 3 → ℕ) (S : ℤ) (cPP cMM : ℕ)
    (t : Matrix (Fin 3) (Fin 3) ℕ) (ht : t ∈ fixedScoreClass q n S cPP cMM) :
    t 1 0 ≤ q 1 := by
  have h := ht.1.1 1
  simp only [Fin.sum_univ_three] at h
  omega

private lemma step_order (t : Matrix (Fin 3) (Fin 3) ℕ)
    (h10 : 1 ≤ t 1 0) (h02 : 1 ≤ t 0 2) (h21 : 1 ≤ t 2 1) :
    (down t ≤ up t → tableProb3 (sigma1 t) ≤ tableProb3 t) ∧
    (down t < up t → tableProb3 (sigma1 t) < tableProb3 t) ∧
    (up t ≤ down t → tableProb3 t ≤ tableProb3 (sigma1 t)) ∧
    (up t < down t → tableProb3 t < tableProb3 (sigma1 t)) := by
  have hr := recurrence t h10 h02 h21
  have hp := weight_pos t
  have hu := up_pos t
  constructor
  · intro h
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h)]
  constructor
  · intro h
    nlinarith [mul_pos hp (sub_pos.mpr h)]
  constructor
  · intro h
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h)]
  · intro h
    nlinarith [mul_pos hp (sub_pos.mpr h)]

private lemma turning_point (q n : Fin 3 → ℕ) (S : ℤ) (cPP cMM : ℕ) :
    ∃ m : ℕ,
      (∀ t ∈ fixedScoreClass q n S cPP cMM, t 1 0 ≤ m → down t < up t) ∧
      (∀ t ∈ fixedScoreClass q n S cPP cMM, m < t 1 0 → up t ≤ down t) ∧
      (∀ t ∈ fixedScoreClass q n S cPP cMM, m + 1 < t 1 0 → up t < down t) := by
  classical
  let bad : ℕ → Prop := fun j => q 1 < j ∨
    ∃ t ∈ fixedScoreClass q n S cPP cMM, t 1 0 = j ∧ up t ≤ down t
  have hex : ∃ j, bad j := ⟨q 1 + 1, Or.inl (by omega)⟩
  let j := Nat.find hex
  have hj : bad j := Nat.find_spec hex
  have hjpos : 0 < j := by
    rcases hj with h | ⟨t, ht, hi, hd⟩
    · omega
    · have hu := up_pos t
      by_contra hn
      have hi0 : t 1 0 = 0 := by omega
      simp [down, hi0] at hd
      linarith
  refine ⟨j - 1, ?_, ?_, ?_⟩
  · intro t ht hi
    have hn : ¬ bad (t 1 0) := Nat.find_min hex (by omega)
    exact lt_of_not_ge (fun hd => hn (Or.inr ⟨t, ht, rfl, hd⟩))
  · intro t ht hi
    rcases hj with h | ⟨a, ha, haj, hd⟩
    · have hb := index_bound q n S cPP cMM t ht
      omega
    · have hle : a 1 0 ≤ t 1 0 := by omega
      rcases hle.eq_or_lt with he | he
      · have ht' := index_unique q n S cPP cMM a t ha ht he
        simpa [ht'] using hd
      · have hu := up_pos a
        have hdpos : 0 < down a := hu.trans_le hd
        have h02 : 1 ≤ a 0 2 := by
          by_contra hn
          have hz : a 0 2 = 0 := by omega
          simp [down, hz] at hdpos
        have h21 : 1 ≤ a 2 1 := by
          by_contra hn
          have hz : a 2 1 = 0 := by omega
          simp [down, hz] at hdpos
        obtain ⟨hD, hU⟩ := ratios q n S cPP cMM a t ha ht he h02 h21
        exact hU.trans (hd.trans hD.le)
  · intro t ht hi
    rcases hj with h | ⟨a, ha, haj, hd⟩
    · have hb := index_bound q n S cPP cMM t ht
      omega
    · have hu := up_pos a
      have hdpos : 0 < down a := hu.trans_le hd
      have h02 : 1 ≤ a 0 2 := by
        by_contra hn
        have hz : a 0 2 = 0 := by omega
        simp [down, hz] at hdpos
      have h21 : 1 ≤ a 2 1 := by
        by_contra hn
        have hz : a 2 1 = 0 := by omega
        simp [down, hz] at hdpos
      obtain ⟨hD, hU⟩ := ratios q n S cPP cMM a t ha ht (by omega) h02 h21
      exact hU.trans_lt (hd.trans_lt hD)

private lemma shape (q n : Fin 3 → ℕ) (S : ℤ) (cPP cMM : ℕ) :
    ∃ m : ℕ,
      (∀ a ∈ fixedScoreClass q n S cPP cMM, ∀ b ∈ fixedScoreClass q n S cPP cMM,
        a 1 0 ≤ b 1 0 → b 1 0 ≤ m → tableProb3 a ≤ tableProb3 b) ∧
      (∀ a ∈ fixedScoreClass q n S cPP cMM, ∀ b ∈ fixedScoreClass q n S cPP cMM,
        m ≤ a 1 0 → a 1 0 ≤ b 1 0 → tableProb3 b ≤ tableProb3 a) ∧
      (∀ a ∈ fixedScoreClass q n S cPP cMM, ∀ b ∈ fixedScoreClass q n S cPP cMM,
        a 1 0 < b 1 0 → b 1 0 ≤ m → tableProb3 a < tableProb3 b) ∧
      (∀ a ∈ fixedScoreClass q n S cPP cMM, ∀ b ∈ fixedScoreClass q n S cPP cMM,
        m + 1 ≤ a 1 0 → a 1 0 < b 1 0 → tableProb3 b < tableProb3 a) := by
  obtain ⟨m, hi, hd, hs⟩ := turning_point q n S cPP cMM
  have inc (a b : Matrix (Fin 3) (Fin 3) ℕ)
      (ha : a ∈ fixedScoreClass q n S cPP cMM)
      (hb : b ∈ fixedScoreClass q n S cPP cMM)
      (hab : a 1 0 ≤ b 1 0) (hbm : b 1 0 ≤ m) : tableProb3 a ≤ tableProb3 b := by
    apply chain tableProb3 q n S cPP cMM (b 1 0 - a 1 0) a b ha hb (by omega)
    intro t ht hat htb
    obtain ⟨h10, h02, h21⟩ := move_positive q n S cPP cMM a t ha ht hat
    exact (step_order t h10 h02 h21).1 (hi t ht (by omega)).le
  have dec (a b : Matrix (Fin 3) (Fin 3) ℕ)
      (ha : a ∈ fixedScoreClass q n S cPP cMM)
      (hb : b ∈ fixedScoreClass q n S cPP cMM)
      (hma : m ≤ a 1 0) (hab : a 1 0 ≤ b 1 0) : tableProb3 b ≤ tableProb3 a := by
    have hc := chain (fun t => -tableProb3 t) q n S cPP cMM (b 1 0 - a 1 0) a b ha hb
      (by omega) (by
        intro t ht hat htb
        obtain ⟨h10, h02, h21⟩ := move_positive q n S cPP cMM a t ha ht hat
        have hst := (step_order t h10 h02 h21).2.2.1 (hd t ht (by omega))
        exact neg_le_neg hst)
    exact neg_le_neg_iff.mp hc
  refine ⟨m, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab hbm
    exact inc a b ha hb hab hbm
  · intro a ha b hb hma hab
    exact dec a b ha hb hma hab
  · intro a ha b hb hab hbm
    obtain ⟨h10, h02, h21⟩ := move_positive q n S cPP cMM a b ha hb hab
    obtain ⟨hm, hj⟩ := move_class q n S cPP cMM b hb h10 h02 h21
    have hc := inc a (sigma1 b) ha hm (by omega) (by omega)
    exact hc.trans_lt ((step_order b h10 h02 h21).2.1 (hi b hb hbm))
  · intro a ha b hb hma hab
    obtain ⟨h10, h02, h21⟩ := move_positive q n S cPP cMM a b ha hb hab
    obtain ⟨hm, hj⟩ := move_class q n S cPP cMM b hb h10 h02 h21
    have hc := dec a (sigma1 b) ha hm (by omega) (by omega)
    exact ((step_order b h10 h02 h21).2.2.2 (hs b hb (by omega))).trans_le hc

private lemma mode_gap (q n : Fin 3 → ℕ) (S : ℤ) (cPP cMM m : ℕ)
    (hinc : ∀ a ∈ fixedScoreClass q n S cPP cMM, ∀ b ∈ fixedScoreClass q n S cPP cMM,
      a 1 0 < b 1 0 → b 1 0 ≤ m → tableProb3 a < tableProb3 b)
    (hdec : ∀ a ∈ fixedScoreClass q n S cPP cMM, ∀ b ∈ fixedScoreClass q n S cPP cMM,
      m + 1 ≤ a 1 0 → a 1 0 < b 1 0 → tableProb3 b < tableProb3 a)
    (a b : Matrix (Fin 3) (Fin 3) ℕ)
    (ha : a ∈ fixedScoreClass q n S cPP cMM)
    (hb : b ∈ fixedScoreClass q n S cPP cMM)
    (hpa : ∀ t ∈ fixedScoreClass q n S cPP cMM, tableProb3 t ≤ tableProb3 a)
    (hpb : ∀ t ∈ fixedScoreClass q n S cPP cMM, tableProb3 t ≤ tableProb3 b)
    (hab : a 1 0 < b 1 0) : b 1 0 = a 1 0 + 1 := by
  have ham : a 1 0 ≤ m := by
    by_contra hn
    exact (not_lt_of_ge (hpb a ha)) (hdec a ha b hb (by omega) hab)
  have hmb : m + 1 ≤ b 1 0 := by
    by_contra hn
    exact (not_lt_of_ge (hpa b hb)) (hinc a ha b hb hab (by omega))
  have ham' : a 1 0 = m := by
    by_contra hn
    obtain ⟨c, hc, hci⟩ := interval q n S cPP cMM a b ha hb m ham (by omega)
    exact (not_lt_of_ge (hpa c hc)) (hinc a ha c hc (by omega) (by omega))
  have hmb' : b 1 0 = m + 1 := by
    by_contra hn
    obtain ⟨c, hc, hci⟩ := interval q n S cPP cMM a b ha hb (m + 1) (by omega) hmb
    exact (not_lt_of_ge (hpb c hc)) (hdec c hc b hb (by omega) (by omega))
  omega

/-- **At most two modal tables in a fixed-score class.** For `3 x 3` prediction-observation
tables with rows `q+`, `q-`, `q0` (predicted up, down, unregulated), columns `n+`, `n-`, `n0`
(observed up, down, unchanged), fixed margins, and null probability `P(T)` proportional to
`1 / ∏_{a,b} n_{ab}! `, let `S(T) = n_{++} + n_{--} - n_{+-} - n_{-+}` be the correctness score
and `M[S, n_{++}, n_{--}]` the tables with given score `S` and given cells `n_{++}`, `n_{--}`.
The move `sigma1` preserves the margins, `S`, `n_{++}` and `n_{--}`, steps `n_{-+}` down by
one, and consecutive tables differ by `sigma1`, so each class is a one-parameter family indexed
by `n_{-+}`. In every class there are at most two tables of maximal probability; two maxima are
adjacent (differ by one application of `sigma1`); the probability is unimodal along the family.

The statement formalizes the unnormalized weight `1 / ∏ cell! `, whose maximizers coincide with
the null's modes at fixed margins. The preservation claim carries the explicit side condition
that the decremented cells are positive, left implicit by the page's move formula.

Source: C. T. Fakhry, P. Choudhary, A. Gutteridge, B. Sidders, P. Chen, D. Ziemek,
and K. Zarringhalam, "Interpreting transcriptional changes using causal graphs: new methods
and their practical utility on public networks", BMC Bioinformatics (2016), Methods,
"Model", Definitions 1-2, Theorem 1 and Eqs. (9)-(10),
https://doi.org/10.1186/s12859-016-1181-8. -/
public theorem atMostTwo_modal_tables (q n : Fin 3 → ℕ) (S : ℤ) (cPP cMM : ℕ) :
  (∀ t ∈ fixedScoreClass q n S cPP cMM,
    1 ≤ t 1 0 → 1 ≤ t 0 2 → 1 ≤ t 2 1 →
      sigma1 t ∈ fixedScoreClass q n S cPP cMM ∧ (sigma1 t) 1 0 + 1 = t 1 0) ∧
  (∀ a ∈ fixedScoreClass q n S cPP cMM, ∀ b ∈ fixedScoreClass q n S cPP cMM,
    a 1 0 = b 1 0 → a = b) ∧
  (∀ a ∈ fixedScoreClass q n S cPP cMM, ∀ b ∈ fixedScoreClass q n S cPP cMM,
    ∀ k : ℕ, a 1 0 ≤ k → k ≤ b 1 0 →
      ∃ c ∈ fixedScoreClass q n S cPP cMM, c 1 0 = k) ∧
  (∀ a ∈ fixedScoreClass q n S cPP cMM, ∀ b ∈ fixedScoreClass q n S cPP cMM,
    a 1 0 = b 1 0 + 1 → sigma1 a = b) ∧
  (∀ a ∈ fixedScoreClass q n S cPP cMM, ∀ b ∈ fixedScoreClass q n S cPP cMM,
    ∀ c ∈ fixedScoreClass q n S cPP cMM,
      (∀ t ∈ fixedScoreClass q n S cPP cMM, tableProb3 t ≤ tableProb3 a) →
      (∀ t ∈ fixedScoreClass q n S cPP cMM, tableProb3 t ≤ tableProb3 b) →
      (∀ t ∈ fixedScoreClass q n S cPP cMM, tableProb3 t ≤ tableProb3 c) →
        a = b ∨ b = c ∨ a = c) ∧
  (∀ a ∈ fixedScoreClass q n S cPP cMM, ∀ b ∈ fixedScoreClass q n S cPP cMM,
    (∀ t ∈ fixedScoreClass q n S cPP cMM, tableProb3 t ≤ tableProb3 a) →
    (∀ t ∈ fixedScoreClass q n S cPP cMM, tableProb3 t ≤ tableProb3 b) →
      a ≠ b → sigma1 a = b ∨ sigma1 b = a) ∧
  ∃ m : ℕ,
    (∀ a ∈ fixedScoreClass q n S cPP cMM, ∀ b ∈ fixedScoreClass q n S cPP cMM,
      a 1 0 ≤ b 1 0 → b 1 0 ≤ m → tableProb3 a ≤ tableProb3 b) ∧
    (∀ a ∈ fixedScoreClass q n S cPP cMM, ∀ b ∈ fixedScoreClass q n S cPP cMM,
      m ≤ a 1 0 → a 1 0 ≤ b 1 0 → tableProb3 b ≤ tableProb3 a)
    := by
  obtain ⟨m, hinc, hdec, hsi, hsd⟩ := shape q n S cPP cMM
  have gaps (a b : Matrix (Fin 3) (Fin 3) ℕ)
      (ha : a ∈ fixedScoreClass q n S cPP cMM)
      (hb : b ∈ fixedScoreClass q n S cPP cMM)
      (hpa : ∀ t ∈ fixedScoreClass q n S cPP cMM, tableProb3 t ≤ tableProb3 a)
      (hpb : ∀ t ∈ fixedScoreClass q n S cPP cMM, tableProb3 t ≤ tableProb3 b)
      (hne : a ≠ b) : b 1 0 = a 1 0 + 1 ∨ a 1 0 = b 1 0 + 1 := by
    have hi : a 1 0 ≠ b 1 0 := fun he => hne (index_unique q n S cPP cMM a b ha hb he)
    rcases lt_or_gt_of_ne hi with hab | hab
    · exact Or.inl (mode_gap q n S cPP cMM m hsi hsd a b ha hb hpa hpb hab)
    · exact Or.inr (mode_gap q n S cPP cMM m hsi hsd b a hb ha hpb hpa hab)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, m, hinc, hdec⟩
  · intro t ht h10 h02 h21
    exact move_class q n S cPP cMM t ht h10 h02 h21
  · intro a ha b hb hi
    exact index_unique q n S cPP cMM a b ha hb hi
  · intro a ha b hb k hak hkb
    exact interval q n S cPP cMM a b ha hb k hak hkb
  · intro a ha b hb hi
    exact adjacent q n S cPP cMM a b ha hb hi
  · intro a ha b hb c hc hpa hpb hpc
    by_cases hab : a = b
    · exact Or.inl hab
    by_cases hbc : b = c
    · exact Or.inr (Or.inl hbc)
    by_cases hac : a = c
    · exact Or.inr (Or.inr hac)
    have h1 := gaps a b ha hb hpa hpb hab
    have h2 := gaps b c hb hc hpb hpc hbc
    have h3 := gaps a c ha hc hpa hpc hac
    omega
  · intro a ha b hb hpa hpb hne
    rcases gaps a b ha hb hpa hpb hne with h | h
    · exact Or.inr (adjacent q n S cPP cMM b a hb ha h)
    · exact Or.inl (adjacent q n S cPP cMM a b ha hb h)

end WantedExt.Biology.ModalTablesWanted
