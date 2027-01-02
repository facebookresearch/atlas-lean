/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.CohenKappa
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Cohen's kappa is at least −1

Two raters classify the same items into $k$ categories; a joint probability table $P$ gives the
share of items that the first rater puts in category $i$ and the second in category $j$. With row
margins $a$, column margins $b$, observed agreement $p_o = \sum_i P(i, i)$ and chance agreement
$p_e = \sum_i a_i b_i$, Cohen's kappa is $\kappa = (p_o - p_e)/(1 - p_e)$. For a joint
probability table on $k$ categories with chance agreement $p_e < 1$, kappa is at least $-1$,
because $p_e \le (1 + p_o)/2$. It equals $-1$ exactly when the raters never agree and each of them
gives each of two categories half of the time. Total disagreement alone does not give $-1$: three
categories used uniformly with cyclic disagreement give $p_e = 1/3$ and $\kappa = -1/2$.

**Setting.** Tables, margins, the two agreements and kappa are those of `CohenKappa`. At $p_e = 1$
the formula divides by $0$, and Lean's convention $x / 0 = 0$ makes `kappa` equal to $0$; the
statements about kappa assume $p_e < 1$.

* `chance_le_one_add_observed_div_two`: for every joint probability table, $p_e \le (1 + p_o)/2$.
* `neg_one_le_kappa`: kappa is at least $-1$.
* `neg_chance_div_le_kappa`: kappa is at least $-p_e/(1 - p_e)$, the bound that needs only
  $p_o \ge 0$.
* `kappa_eq_neg_one_iff`: kappa is $-1$ exactly when the observed agreement is $0$ and two
  categories have row and column margins $1/2$.

## References

* J. Cohen, *A coefficient of agreement for nominal scales*, Educational and Psychological
  Measurement 20 (1960).
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.CohenKappaWanted

open Finset

variable {k : ℕ} {P : Fin k → Fin k → ℝ}

-- Row margins of a table are nonnegative.
private theorem rowMargin_nonneg (hP : IsTable P) (c : Fin k) : 0 ≤ rowMargin P c :=
  sum_nonneg fun j _ => hP.1 c j

-- Column margins of a table are nonnegative.
private theorem colMargin_nonneg (hP : IsTable P) (j : Fin k) : 0 ≤ colMargin P j :=
  sum_nonneg fun c _ => hP.1 c j

-- The row margins of a table add up to 1.
private theorem sum_rowMargin (hP : IsTable P) : ∑ c, rowMargin P c = 1 := hP.2

-- The column margins of a table add up to 1.
private theorem sum_colMargin (hP : IsTable P) : ∑ j, colMargin P j = 1 := by
  unfold colMargin; rw [sum_comm]; exact hP.2

-- Row `i` and column `i` meet only at the cell `(i, i)`.
private theorem margins_le (hP : IsTable P) (c : Fin k) :
    rowMargin P c + colMargin P c ≤ 1 + P c c := by
  have h1 : ∑ a, ∑ b, P a b = rowMargin P c + ∑ a ∈ univ.erase c, ∑ b, P a b :=
    (add_sum_erase _ _ (mem_univ c)).symm
  have h2 : colMargin P c = P c c + ∑ a ∈ univ.erase c, P a c :=
    (add_sum_erase _ (fun a => P a c) (mem_univ c)).symm
  have h3 : ∑ a ∈ univ.erase c, P a c ≤ ∑ a ∈ univ.erase c, ∑ b, P a b :=
    sum_le_sum fun a _ => single_le_sum (fun b _ => hP.1 a b) (mem_univ c)
  have := hP.2
  linarith

-- One cell of a table is at most 1.
private theorem cell_le_one (hP : IsTable P) (c : Fin k) : P c c ≤ 1 := by
  have h1 : P c c ≤ rowMargin P c := single_le_sum (fun b _ => hP.1 c b) (mem_univ c)
  have h2 : rowMargin P c ≤ 1 := by
    rw [← sum_rowMargin hP]
    exact single_le_sum (fun a _ => rowMargin_nonneg hP a) (mem_univ c)
  linarith

-- The slack of one category in the bound on the chance agreement.
private theorem term_le (hP : IsTable P) (c : Fin k) :
    rowMargin P c * colMargin P c ≤
      (rowMargin P c + colMargin P c) / 4 + P c c / 2 := by
  have ha := rowMargin_nonneg hP c
  have hb := colMargin_nonneg hP c
  have hm := margins_le hP c
  have hd := hP.1 c c
  have hd1 := cell_le_one hP c
  nlinarith [sq_nonneg (rowMargin P c - colMargin P c)]

-- The bounds of the categories add up to one half plus half the observed agreement.
private theorem sum_bounds (hP : IsTable P) :
    ∑ c, ((rowMargin P c + colMargin P c) / 4 + P c c / 2) = (1 + observed P) / 2 := by
  rw [sum_add_distrib, ← sum_div, ← sum_div, sum_add_distrib, sum_rowMargin hP,
    sum_colMargin hP]
  unfold observed
  ring

/-- **For a joint probability table on $k$ categories, the chance agreement is at most one half plus
half the observed agreement.** For a table $P$ with nonnegative entries of total $1$,
$p_e \le (1 + p_o)/2$.

Source: derived here. -/
theorem chance_le_one_add_observed_div_two (hP : IsTable P) :
    chance P ≤ (1 + observed P) / 2 := by
  rw [← sum_bounds hP]
  exact sum_le_sum fun c _ => term_le hP c

/-- **For a joint probability table on $k$ categories with chance agreement $p_e < 1$, Cohen's kappa
is at least $-1$.**

Source: the coefficient of J. Cohen, *A coefficient of agreement for nominal scales*, Educational
and Psychological Measurement 20 (1960). Derived here: this statement. -/
theorem neg_one_le_kappa (hP : IsTable P) (he : chance P < 1) : -1 ≤ kappa P := by
  rw [kappa, le_div_iff₀ (by linarith)]
  have := chance_le_one_add_observed_div_two hP
  linarith

/-- **For a joint probability table on $k$ categories with chance agreement $p_e < 1$, Cohen's kappa
is at least $-p_e/(1 - p_e)$.** This is the bound that needs only $p_o \ge 0$; it is the value of
kappa when the observed agreement is $0$.

Source: derived here. -/
theorem neg_chance_div_le_kappa (hP : IsTable P) (he : chance P < 1) :
    -chance P / (1 - chance P) ≤ kappa P := by
  have ho : 0 ≤ observed P := sum_nonneg fun c _ => hP.1 c c
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- **For a joint probability table on $k$ categories with chance agreement $p_e < 1$, Cohen's kappa
is $-1$ exactly when the raters never agree and each gives each of two categories half of the
time.** For such a table $P$, $\kappa = -1$ if and only if $p_o = 0$ and there are two distinct
categories $c$ and $j$ whose row margins and column margins are all $1/2$; the other categories then
have margins $0$.

Source: derived here. -/
theorem kappa_eq_neg_one_iff (hP : IsTable P) (he : chance P < 1) :
    kappa P = -1 ↔ observed P = 0 ∧ ∃ c j, c ≠ j ∧ rowMargin P c = 1 / 2 ∧
      colMargin P c = 1 / 2 ∧ rowMargin P j = 1 / 2 ∧ colMargin P j = 1 / 2 := by
  classical
  have hden : (0 : ℝ) < 1 - chance P := by linarith
  have hk : kappa P = -1 ↔ observed P = 2 * chance P - 1 := by
    rw [kappa, div_eq_iff hden.ne']
    constructor <;> intro h <;> linarith
  rw [hk]
  set a := rowMargin P
  set b := colMargin P
  constructor
  · intro heq
    -- every slack vanishes
    have hslack : ∀ c, a c * b c = (a c + b c) / 4 + P c c / 2 := by
      have hs : ∑ c, ((a c + b c) / 4 + P c c / 2 - a c * b c) = 0 := by
        rw [sum_sub_distrib, sum_bounds hP]
        change (1 + observed P) / 2 - chance P = 0
        linarith
      intro c
      have := (sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.2 (term_le hP j)).1 hs c
        (mem_univ c)
      linarith
    -- no category has both margins equal to 1
    have hlt : ∀ c, a c * b c < 1 := fun c =>
      lt_of_le_of_lt (single_le_sum (f := fun c => a c * b c)
        (fun j _ => mul_nonneg (rowMargin_nonneg hP j) (colMargin_nonneg hP j)) (mem_univ c)) he
    have hcell : ∀ c, P c c = 0 ∧ a c = b c ∧ (a c = 0 ∨ a c = 1 / 2) := by
      intro c
      have ha := rowMargin_nonneg hP c
      have hb := colMargin_nonneg hP c
      have hm := margins_le hP c
      have hd := hP.1 c c
      have hd1 := cell_le_one hP c
      have h1 := hslack c
      have h2 := hlt c
      have hab : a c = b c := by nlinarith [sq_nonneg (a c - b c)]
      have hd0 : P c c = 0 := by nlinarith [sq_nonneg (a c - b c)]
      refine ⟨hd0, hab, ?_⟩
      rw [hd0, ← hab] at h1
      have : a c * (2 * a c - 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    refine ⟨sum_eq_zero fun c _ => (hcell c).1, ?_⟩
    -- the margin 1/2 is taken by exactly two categories
    set S := univ.filter fun c => a c = 1 / 2
    have hsum : ∑ c, a c = (S.card : ℝ) / 2 := by
      rw [← sum_filter_add_sum_filter_not univ (fun c => a c = 1 / 2)]
      have h0 : ∑ c ∈ univ.filter (fun c => ¬ a c = 1 / 2), a c = 0 :=
        sum_eq_zero fun c hi => ((hcell c).2.2.resolve_right (mem_filter.1 hi).2)
      rw [h0, add_zero, sum_congr rfl fun c hi => (mem_filter.1 hi).2, sum_const,
        nsmul_eq_mul]
      ring
    have hcard : S.card = 2 := by
      have := sum_rowMargin hP
      rw [hsum] at this
      have : (S.card : ℝ) = 2 := by linarith
      exact_mod_cast this
    obtain ⟨c, j, hij, hS⟩ := card_eq_two.1 hcard
    have hiS : c ∈ S := by rw [hS]; exact mem_insert_self c {j}
    have hjS : j ∈ S := by rw [hS]; exact mem_insert_of_mem (mem_singleton_self j)
    have hi : a c = 1 / 2 := (mem_filter.1 hiS).2
    have hj : a j = 1 / 2 := (mem_filter.1 hjS).2
    exact ⟨c, j, hij, hi, (hcell c).2.1 ▸ hi, hj, (hcell j).2.1 ▸ hj⟩
  · rintro ⟨ho, c, j, hij, hai, hbi, haj, hbj⟩
    -- the other categories have margins 0
    have hrest : ∀ l, l ≠ c → l ≠ j → a l = 0 := by
      intro l hli hlj
      have h := sum_rowMargin hP
      have hsplit : ∑ m, a m = a c + a j + ∑ m ∈ (univ.erase c).erase j, a m := by
        rw [← add_sum_erase _ _ (mem_univ c), ← add_sum_erase _ _ (mem_erase.2 ⟨hij.symm,
          mem_univ j⟩)]
        ring
      have hl : a l ≤ ∑ m ∈ (univ.erase c).erase j, a m :=
        single_le_sum (fun m _ => rowMargin_nonneg hP m)
          (mem_erase.2 ⟨hlj, mem_erase.2 ⟨hli, mem_univ l⟩⟩)
      have := rowMargin_nonneg hP l
      linarith
    have hchance : chance P = 1 / 2 := by
      have : chance P = a c * b c + a j * b j + ∑ m ∈ (univ.erase c).erase j, a m * b m := by
        unfold chance
        rw [← add_sum_erase _ _ (mem_univ c), ← add_sum_erase _ _ (mem_erase.2 ⟨hij.symm,
          mem_univ j⟩)]
        ring
      rw [this, sum_eq_zero fun m hm => by
        rw [hrest m (mem_erase.1 (mem_erase.1 hm).2).1 (mem_erase.1 hm).1, zero_mul],
        hai, hbi, haj, hbj]
      norm_num
    rw [ho, hchance]
    norm_num

end WantedExt.Biology.StatisticalGenetics.CohenKappaWanted
