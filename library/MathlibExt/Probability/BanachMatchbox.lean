/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Banach's matchbox problem: the matches left when a box is first found empty

A smoker carries two boxes of $N$ matches. Each time he needs a match he picks one of the two boxes,
each with probability $1/2$, independently of the past, and takes a match from it. At some point he
picks a box and finds it empty. How many matches are left in the other box? The number $r$ of
matches left takes the value $r \in \{0, \dots, N\}$ with probability
$\binom{2N - r}{N}/2^{2N - r}$. The picks are modelled by $2N + 1$ independent fair choices between
the two boxes, which are enough: by then one box has been picked $N + 1$ times, so a box has been
found empty.

* `matchesLeft`: for boxes of $x$ and $y$ matches and a list of picks, the number of matches in the
  other box when a box is first found empty, and $0$ if this does not happen.
* `card_matchesLeft_eq`: for every $N \ge 0$ and independent fair picks between two boxes of $N$
  matches, $r$ matches are left in the other box when a box is first found empty with probability
  $\binom{2N - r}{N}/2^{2N - r}$ for $r \le N$, and $0$ for $r > N$.

**Reading.** For $N = 1$ the other box holds $0$ or $1$ match, each with probability $1/2$; for
$N = 2$ it holds $0$, $1$ or $2$ matches with probabilities $3/8$, $3/8$ and $1/4$; for $N = 0$ it
holds $0$ (tests).

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, Volume I, third edition,
  Wiley, 1968, Chapter VI, Section 8.
-/

@[expose] public section

namespace MathlibExt.Probability.BanachMatchbox

open Finset

/-- **The matches left in the other box when a box is first found empty.** Let two boxes hold $x$
and $y$ matches, and let a list of picks say at each step which box is chosen, true for the first
box and false for the second. At each pick the chosen box gives a match, unless it is empty, in
which case the result is the number of matches in the other box. If the picks run out before a box
is found empty, the result is $0$; with at least $x + y + 1$ picks this does not happen.

Source: introduced here, as notation. -/
def matchesLeft : ℕ → ℕ → List Bool → ℕ
  | _, _, [] => 0
  | x, y, true :: l => if x = 0 then y else matchesLeft (x - 1) y l
  | x, y, false :: l => if y = 0 then x else matchesLeft x (y - 1) l

-- The weight of the picks of length `n` that leave `r` matches.
private noncomputable def S (x y n r : ℕ) : ℝ :=
  (∑ l : Fin n → Bool, if matchesLeft x y (List.ofFn l) = r then (1 : ℝ) else 0) / 2 ^ n

-- The probability that the first box is found empty with `r` matches in the other.
private noncomputable def q (x y r : ℕ) : ℝ :=
  if r ≤ y then ((x + y - r).choose x : ℝ) / 2 ^ (x + y - r + 1) else 0

-- Splitting on the first pick.
private lemma S_succ (x y n r : ℕ) :
    S x y (n + 1) r =
      ((if x = 0 then (if y = r then (1 : ℝ) else 0) else S (x - 1) y n r) +
        (if y = 0 then (if x = r then (1 : ℝ) else 0) else S x (y - 1) n r)) / 2 := by
  have hsplit : ∀ f : List Bool → ℝ, ∑ l : Fin (n + 1) → Bool, f (List.ofFn l) =
      ∑ l : Fin n → Bool, f (true :: List.ofFn l) +
        ∑ l : Fin n → Bool, f (false :: List.ofFn l) := by
    intro f
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp [Fin.consEquiv, List.ofFn_succ]
  have hconst : ∀ (c : Prop) [Decidable c],
      (∑ _l : Fin n → Bool, if c then (1 : ℝ) else 0) / 2 ^ n = if c then 1 else 0 := by
    intro c _
    rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    split_ifs <;> field_simp
  have hT : (∑ l : Fin n → Bool,
      if matchesLeft x y (true :: List.ofFn l) = r then (1 : ℝ) else 0) / 2 ^ n =
      if x = 0 then (if y = r then (1 : ℝ) else 0) else S (x - 1) y n r := by
    by_cases hx : x = 0
    · simp only [matchesLeft, hx, ite_true]
      exact hconst _
    · simp only [matchesLeft, hx, ite_false, S]
  have hF : (∑ l : Fin n → Bool,
      if matchesLeft x y (false :: List.ofFn l) = r then (1 : ℝ) else 0) / 2 ^ n =
      if y = 0 then (if x = r then (1 : ℝ) else 0) else S x (y - 1) n r := by
    by_cases hy : y = 0
    · simp only [matchesLeft, hy, ite_true]
      exact hconst _
    · simp only [matchesLeft, hy, ite_false, S]
  unfold S at hT hF ⊢
  rw [hsplit (fun L => if matchesLeft x y L = r then (1 : ℝ) else 0), ← hT, ← hF, pow_succ]
  ring

-- Pascal's rule for `q`.
private lemma q_succ_succ (x y r : ℕ) :
    q (x + 1) (y + 1) r = (q x (y + 1) r + q (x + 1) y r) / 2 := by
  unfold q
  rcases Nat.lt_or_ge y r with hr | hr
  · rcases Nat.lt_or_ge (y + 1) r with hr' | hr'
    · simp [show ¬ r ≤ y + 1 by omega, show ¬ r ≤ y by omega]
    · obtain rfl : r = y + 1 := by omega
      simp only [le_refl, ite_true, show ¬ y + 1 ≤ y by omega, ite_false, add_zero]
      rw [show x + 1 + (y + 1) - (y + 1) = x + 1 by omega, show x + (y + 1) - (y + 1) = x by omega]
      simp only [Nat.choose_self, Nat.cast_one]
      rw [pow_succ]
      ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
    simp only [show r ≤ r + k + 1 by omega, show r ≤ r + k by omega, ite_true]
    rw [show x + 1 + (r + k + 1) - r = (x + k + 1) + 1 by omega,
      show x + (r + k + 1) - r = x + k + 1 by omega, show x + 1 + (r + k) - r = x + k + 1 by omega,
      Nat.choose_succ_succ]
    push_cast
    rw [pow_succ (2 : ℝ) (x + k + 1 + 1)]
    ring

-- The first box empty from the start.
private lemma q_zero_succ (y r : ℕ) :
    q 0 (y + 1) r = ((if y + 1 = r then (1 : ℝ) else 0) + q 0 y r) / 2 := by
  unfold q
  rcases Nat.lt_or_ge (y + 1) r with hr | hr
  · simp [show ¬ r ≤ y + 1 by omega, show ¬ r ≤ y by omega, show y + 1 ≠ r by omega]
  rcases hr.lt_or_eq with hr | rfl
  · simp only [show r ≤ y + 1 by omega, show r ≤ y by omega, ite_true, show y + 1 ≠ r by omega,
      ite_false, zero_add, Nat.choose_zero_right, Nat.cast_one]
    rw [show y + 1 - r + 1 = (y - r + 1) + 1 by omega, pow_succ]
    ring
  · simp

-- The second box empty from the start.
private lemma q_succ_zero (x r : ℕ) : q (x + 1) 0 r = q x 0 r / 2 := by
  unfold q
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [pow_succ]
    ring
  · simp [show ¬ r ≤ 0 by omega]

private lemma q_zero_zero (r : ℕ) : q 0 0 r = (if r = 0 then (1 : ℝ) else 0) / 2 := by
  unfold q
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · simp [show ¬ r ≤ 0 by omega, show r ≠ 0 by omega]

-- With enough picks, the probability of `r` matches left is `q x y r + q y x r`.
private lemma S_eq (n : ℕ) : ∀ x y r, x + y + 1 ≤ n → S x y n r = q x y r + q y x r := by
  induction n with
  | zero => intro x y r h; omega
  | succ m ih =>
    intro x y r h
    rw [S_succ]
    rcases x with _ | x <;> rcases y with _ | y
    · simp only [ite_true, q_zero_zero]
      by_cases hr : r = 0
      · subst hr; norm_num
      · simp [hr, Ne.symm hr]
    · simp only [ite_true, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [ih 0 y r (by omega), q_zero_succ, q_succ_zero]
      ring
    · simp only [ite_true, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [ih x 0 r (by omega), q_zero_succ, q_succ_zero]
      ring
    · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [ih x (y + 1) r (by omega), ih (x + 1) y r (by omega), q_succ_succ, q_succ_succ]
      ring

/-- **For every $N \ge 0$ and independent fair picks between two boxes of $N$ matches, $r$ matches
are left in the other box when a box is first found empty with probability
$\binom{2N - r}{N}/2^{2N - r}$ for $r \le N$, and $0$ for $r > N$.** Let both boxes hold $N$ matches
and let the $2N + 1$ picks be uniform among the $2^{2N + 1}$ lists of choices. Then the number of
matches left in the other box when a box is first found empty is $r$ with probability
$\binom{2N - r}{N}/2^{2N - r}$ when $r \le N$, and with probability $0$ when $r > N$.

Source: in substance, W. Feller, *An Introduction to Probability Theory and Its Applications*,
Volume I, third edition, Wiley, 1968, Chapter VI, Section 8, the problem attributed there to Banach.
Derived here: the statement in this form. -/
theorem card_matchesLeft_eq (N r : ℕ) :
    (#{s : Fin (2 * N + 1) → Bool | matchesLeft N N (List.ofFn s) = r} : ℝ) / 2 ^ (2 * N + 1) =
      if r ≤ N then ((2 * N - r).choose N : ℝ) / 2 ^ (2 * N - r) else 0 := by
  have h := S_eq (2 * N + 1) N N r (by omega)
  unfold S at h
  rw [show (#{s : Fin (2 * N + 1) → Bool | matchesLeft N N (List.ofFn s) = r} : ℝ) =
      ∑ s : Fin (2 * N + 1) → Bool, if matchesLeft N N (List.ofFn s) = r then (1 : ℝ) else 0 by
    rw [sum_boole]]
  rw [h]
  unfold q
  split_ifs with hr
  · rw [show N + N - r = 2 * N - r by omega, pow_succ]
    ring
  · ring

end MathlibExt.Probability.BanachMatchbox
