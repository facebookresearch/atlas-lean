/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Slots
public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The initial degrees under independent sampling

Inserting a new signed occurrence changes just one summand in a sum of functions of the
two degrees of each variable. Taking a conditional average preserves this form of statistic.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Occupancy

noncomputable section

open Finset
open scoped BigOperators

/-- A variable together with its sign. -/
abbrev Letter (n : ℕ) := Fin n × Bool

/-- A finite sequence of signed variables. -/
abbrev Word (n k : ℕ) := Fin k → Letter n

/-- Real observable of the two multiplicities of a variable. -/
abbrev TestFn := ℕ → ℕ → ℝ

variable {n k : ℕ} {ι : Type} [Fintype ι]

/-- Number of appearances of a particular signed variable. -/
def count (F : ι → Letter n) (x : Letter n) : ℕ := ∑ a, if F a = x then 1 else 0

/-- Sum a degree observable over the variables of a word. -/
def stat (F : ι → Letter n) (f : TestFn) : ℝ :=
  ∑ v : Fin n, f (count F (v,true)) (count F (v,false))

/-- One-step average update of a degree observable for `n > 0`. -/
def act (n : ℕ) (f : TestFn) : TestFn := fun i j =>
  (1 - 1 / (n : ℝ)) * f i j + (f (i+1) j + f i (j+1)) / (2*n)

private def prepend (a : Letter n) (w : Word n k) : Word n (k+1) := Fin.cons a w

private theorem count_prepend (a b : Letter n) (w : Word n k) :
    count (prepend a w) b = (if a = b then 1 else 0) + count w b := by
  simp only [count, prepend, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

private def changeAt (w : Word n k) (f : TestFn) (a : Letter n) : ℝ :=
  let i := count w (a.1,true)
  let j := count w (a.1,false)
  (if a.2 then f (i+1) j else f i (j+1)) - f i j

private theorem stat_prepend (a : Letter n) (w : Word n k) (f : TestFn) :
    stat (prepend a w) f = stat w f + changeAt w f a := by
  rw [← sub_eq_iff_eq_add', stat, stat, ← sum_sub_distrib]
  rw [sum_eq_single a.1]
  · rcases a with ⟨v, b⟩
    cases b <;> simp [changeAt, count_prepend, add_comm 1]
  · intro v _ hv
    have he (b : Bool) : a ≠ (v,b) := fun h => hv (congrArg Prod.fst h).symm
    simp [count_prepend, he]
  · simp

private theorem product_expect {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    (𝔼 x, f x) = 𝔼 b : β, 𝔼 a : α, f (a,b) := by
  simp only [expect_eq_sum_div_card, card_univ, Fintype.card_prod, Nat.cast_mul,
    Fintype.sum_prod_type]
  rw [sum_comm]
  simp only [div_eq_mul_inv, mul_inv, sum_mul, mul_assoc]

private theorem word_expect (f : Word n (k + 1) → ℝ) :
    (𝔼 w, f w) = 𝔼 w : Word n k, 𝔼 a : Letter n, f (prepend a w) := by
  let e : Letter n × Word n k ≃ Word n (k+1) := Fin.consEquiv (fun _ => Letter n)
  rw [← Fintype.expect_equiv e (fun x => f (e x)) f (fun _ => rfl)]
  exact product_expect _

private theorem expect_prepend [NeZero n] (w : Word n k) (f : TestFn) :
    (𝔼 a : Letter n, stat (prepend a w) f) = stat w (act n f) := by
  simp only [stat_prepend, expect_add_distrib, expect_const univ_nonempty]
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_mul, Nat.cast_ofNat, Fintype.sum_prod_type]
  rw [div_eq_mul_inv, sum_mul, stat, stat, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  simp only [Fintype.sum_bool, changeAt, act, ↓reduceIte, Bool.false_eq_true]
  field_simp
  ring

-- On the empty word, the mean statistic is `n` times its value at zero multiplicities.
theorem expect_word_zero (f : TestFn) (n : ℕ) :
    (𝔼 w : Word n 0, stat w f) = n * f 0 0 := by
  simp [stat, count]

-- With `n ≠ 0`, adding one random letter acts on the test by a single update.
theorem expect_word_succ [NeZero n] (f : TestFn) (k : ℕ) :
    (𝔼 w : Word n (k+1), stat w f) = 𝔼 w : Word n k, stat w (act n f) := by
  rw [word_expect]
  simp only [expect_prepend]

private theorem act_mem [NeZero n] {f : TestFn}
    (hf : ∀ i j, f i j ∈ Set.Icc (0 : ℝ) 1) (i j : ℕ) : act n f i j ∈ Set.Icc (0 : ℝ) 1 := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hpos : (0 : ℝ) < n := by linarith
  have ha : 0 ≤ 1 - 1 / (n : ℝ) := sub_nonneg.mpr ((div_le_one hpos).2 hn)
  constructor
  · exact add_nonneg (mul_nonneg ha (hf _ _).1)
      (div_nonneg (add_nonneg (hf _ _).1 (hf _ _).1) (by positivity))
  · unfold act
    calc
      _ ≤ (1 - 1 / (n : ℝ)) * 1 + (1+1)/(2*n) := by
        gcongr
        · exact (hf _ _).2
        · exact (hf _ _).2
        · exact (hf _ _).2
      _ = 1 := by field_simp; ring

private theorem cond_var [NeZero n] (w : Word n k) {f : TestFn}
    (hf : ∀ i j, f i j ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) :
    (𝔼 a : Letter n, (stat (prepend a w) f - c)^2) ≤ (stat w (act n f) - c)^2 + 1 := by
  let S := stat w f
  let M := stat w (act n f)
  have hc (a : Letter n) : (stat (prepend a w) f - c)^2 ≤
      1 + 2 * (S - c) * (stat (prepend a w) f - S) + (S - c)^2 := by
    have hsq : (changeAt w f a)^2 ≤ 1 := by
      let i := count w (a.1,true)
      let j := count w (a.1,false)
      have ht : (if a.2 then f (i+1) j else f i (j+1)) ∈ Set.Icc (0 : ℝ) 1 := by
        split <;> apply hf
      have h₀ : -1 ≤ changeAt w f a := sub_le_iff_le_add.mp (by
        change -1 - -(f i j) ≤ (if a.2 then f (i+1) j else f i (j+1))
        linarith [ht.1, (hf i j).2])
      have h₁ : changeAt w f a ≤ 1 := by
        exact sub_le_self _ (hf i j).1 |>.trans ht.2
      nlinarith
    rw [stat_prepend]
    unfold S
    nlinarith only [hsq]
  refine le_trans (expect_le_expect (fun a _ => hc a)) ?_
  rw [expect_add_distrib, expect_add_distrib, ← mul_expect, expect_sub_distrib,
    expect_prepend]
  simp only [expect_const univ_nonempty]
  exact sub_nonneg.mp (by nlinarith only [sq_nonneg (stat w (act n f) - S)])

-- With `n ≠ 0` and test values in `[0,1]`, the variance of the sum is at most the word length.
theorem stat_variance [NeZero n] (k : ℕ) (f : TestFn)
    (hf : ∀ i j, f i j ∈ Set.Icc (0 : ℝ) 1) :
    (𝔼 w : Word n k, (stat w f - (𝔼 v : Word n k, stat v f))^2) ≤ k := by
  induction k generalizing f with
  | zero => simp [stat, count]
  | succ k ih =>
    rw [expect_word_succ, word_expect]
    refine le_trans (expect_le_expect (fun w _ => cond_var w hf _)) ?_
    rw [expect_add_distrib, expect_const univ_nonempty, Nat.cast_succ]
    exact add_le_add_left (ih _ (act_mem hf)) _

/-- Exponential weight of the total degree. -/
def expWeight (b : ℝ) : TestFn := fun i j => b^(i+j)

-- Exact mean of the exponential statistic for a uniform word on `n ≠ 0` variables.
theorem expect_expWeight [NeZero n] (k : ℕ) (b : ℝ) :
    (𝔼 w : Word n k, stat w (expWeight b)) = n * (1 + (b-1) / (n : ℝ)) ^ k := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  induction k with
  | zero => rw [expect_word_zero]; simp [expWeight]
  | succ k ih =>
    have hact (i j : ℕ) : act n (expWeight b) i j =
        expWeight b i j * (1 + (b-1) / (n : ℝ)) := by
      unfold act expWeight
      rw [Nat.add_right_comm i 1 j, ← Nat.add_assoc i j 1, pow_succ]
      field_simp
      ring
    rw [expect_word_succ, pow_succ, ← mul_assoc, ← ih, expect_mul]
    exact expect_congr rfl fun w _ => by simp only [stat, hact, sum_mul]

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Occupancy
