/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import MathlibExt.Analysis.MonotonePowerSumInequalities
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Fleiss' kappa lies between −1/(n − 1) and 1

Each of $N$ items is rated by $n$ raters, who put it into one of $k$ categories; $x_{tc}$ is the
number of raters who put item $t$ in category $c$. The agreement on item $t$ is the share of pairs
of its raters who agree, $P_t = (\sum_c x_{tc}^2 - n)/(n(n - 1))$, and $\bar P$ is its mean over the
items. The share of all ratings in category $c$ is $p_c = \sum_t x_{tc}/(Nn)$, the chance agreement
is $\bar P_e = \sum_c p_c^2$, and Fleiss' kappa is $\kappa = (\bar P - \bar P_e)/(1 - \bar P_e)$.
For $N \ge 1$ items, $n \ge 2$ raters per item and $\bar P_e < 1$, kappa is at least $-1/(n - 1)$,
with equality exactly when every category has the same count on every item; if moreover every item
is rated by exactly $n$ raters, kappa is at most $1$, with equality exactly when every item is rated
unanimously.

**Setting.** Counts are natural numbers. When every item has exactly $n$ ratings, $\bar P$ is a mean
share of agreeing pairs of raters and $\bar P_e$ is a chance agreement. When $\bar P_e = 1$ the
formula divides by $0$, and Lean's convention $x / 0 = 0$ makes `fleissKappa` equal to $0$. The
lower bound and its equality case hold for all counts, for which $\bar P$ and $\bar P_e$ are only
the formulas; they come from the identity

$$N^2 n((n - 1)\bar P + 1 - n\bar P_e) = \sum_c (N \sum_t x_{tc}^2 - (\sum_t x_{tc})^2),$$

whose terms are nonnegative.

* `itemAgreement`, `meanAgreement`, `categoryShare`, `fleissChance`, `fleissKappa`: $P_t$,
  $\bar P$, $p_c$, $\bar P_e$ and kappa.
* `fleissKappa_le_one`, `fleissKappa_eq_one_iff`: when every item has exactly $n$ ratings,
  $\kappa \le 1$, with equality exactly when every item is unanimous.
* `neg_inv_le_fleissKappa`, `fleissKappa_eq_neg_inv_iff`: $\kappa \ge -1/(n - 1)$, with equality
  exactly when every category has the same count on every item.

**Reading.** With many raters the least value of Fleiss' kappa is close to $0$; it is reached when
the items cannot be told apart, not when the raters contradict each other.

## References

* J. L. Fleiss, *Measuring nominal scale agreement among many raters*, Psychological Bulletin 76
  (1971).
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.FleissKappa

open Finset

variable {N k n : ℕ}

/-- The **agreement on item $t$**, $P_t = (\sum_c x_{tc}^2 - n)/(n(n - 1))$: when the $x_{tc}$ add
up to $n \ge 2$, it is the share of ordered pairs of distinct raters of item $t$ who put it in the
same category. For $n \le 1$ the divisor is $0$, and Lean's convention $x / 0 = 0$ gives $0$.

Source: J. L. Fleiss, *Measuring nominal scale agreement among many raters*, Psychological
Bulletin 76 (1971), for the coefficient. Introduced here, as notation: this definition. -/
noncomputable def itemAgreement (n : ℕ) (x : Fin N → Fin k → ℕ) (t : Fin N) : ℝ :=
  (∑ c, (x t c : ℝ) ^ 2 - n) / (n * (n - 1))

/-- The **mean agreement** $\bar P$ over the $N$ items; for $N = 0$ it is $0$, by Lean's convention
$x / 0 = 0$.

Source: J. L. Fleiss, *Measuring nominal scale agreement among many raters*, Psychological
Bulletin 76 (1971), for the coefficient. Introduced here, as notation: this definition. -/
noncomputable def meanAgreement (n : ℕ) (x : Fin N → Fin k → ℕ) : ℝ :=
  (∑ t, itemAgreement n x t) / N

/-- The **share of category $c$**, $p_c = \sum_t x_{tc}/(Nn)$: when every item has $n$ ratings, the
share of all $Nn$ ratings that fall in category $c$. When $Nn = 0$ it is $0$, by Lean's convention
$x / 0 = 0$.

Source: J. L. Fleiss, *Measuring nominal scale agreement among many raters*, Psychological
Bulletin 76 (1971), for the coefficient. Introduced here, as notation: this definition. -/
noncomputable def categoryShare (n : ℕ) (x : Fin N → Fin k → ℕ) (c : Fin k) : ℝ :=
  (∑ t, (x t c : ℝ)) / (N * n)

/-- The **chance agreement** $\bar P_e = \sum_c p_c^2$.

Source: J. L. Fleiss, *Measuring nominal scale agreement among many raters*, Psychological
Bulletin 76 (1971), for the coefficient. Introduced here, as notation: this definition. -/
noncomputable def fleissChance (n : ℕ) (x : Fin N → Fin k → ℕ) : ℝ :=
  ∑ c, categoryShare n x c ^ 2

/-- **Fleiss' kappa** $\kappa = (\bar P - \bar P_e)/(1 - \bar P_e)$. When $\bar P_e$ is $1$ the
formula divides by $0$, and Lean's convention $x / 0 = 0$ gives $0$.

Source: J. L. Fleiss, *Measuring nominal scale agreement among many raters*, Psychological
Bulletin 76 (1971), for the coefficient. Introduced here, as notation: this definition. -/
noncomputable def fleissKappa (n : ℕ) (x : Fin N → Fin k → ℕ) : ℝ :=
  (meanAgreement n x - fleissChance n x) / (1 - fleissChance n x)

-- Lagrange's identity over a finite set, the case `g = 1` of `Finset.sum_sum_mul_sub_mul_sq`.
private theorem lagrange {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    ∑ a, ∑ b, (y a - y b) ^ 2 = 2 * Fintype.card ι * ∑ a, y a ^ 2 - 2 * (∑ a, y a) ^ 2 := by
  have h := MetaMathlibExt.Finset.sum_sum_mul_sub_mul_sq univ y fun _ => (1 : ℝ)
  simp only [mul_one, one_pow, sum_const, card_univ, nsmul_eq_mul] at h
  rw [h]
  ring

-- The key quantity: (n - 1) P̄ + 1 - n P̄_e, times N² n.
private theorem key (hN : 1 ≤ N) (hn : 2 ≤ n) (x : Fin N → Fin k → ℕ) :
    ((n - 1) * meanAgreement n x + 1 - n * fleissChance n x) * (N ^ 2 * n) =
      ∑ c, (N * ∑ t, (x t c : ℝ) ^ 2 - (∑ t, (x t c : ℝ)) ^ 2) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold meanAgreement fleissChance categoryShare itemAgreement
  rw [← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_sub_distrib, ← mul_sum, sum_comm (f := fun t c => (x t c : ℝ) ^ 2)]
  simp only [div_pow]
  rw [← sum_div]
  field_simp
  ring

-- Each category contributes a nonnegative amount, zero exactly for equal counts.
private theorem category_nonneg (x : Fin N → Fin k → ℕ) (c : Fin k) :
    0 ≤ N * ∑ t, (x t c : ℝ) ^ 2 - (∑ t, (x t c : ℝ)) ^ 2 := by
  have h := lagrange (fun t => (x t c : ℝ))
  rw [Fintype.card_fin] at h
  have : 0 ≤ ∑ a, ∑ b, ((x a c : ℝ) - x b c) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  linarith

-- A category contributes zero exactly when it has the same count on every item.
private theorem category_eq_zero_iff (x : Fin N → Fin k → ℕ) (c : Fin k) :
    N * ∑ t, (x t c : ℝ) ^ 2 - (∑ t, (x t c : ℝ)) ^ 2 = 0 ↔ ∀ t t', x t c = x t' c := by
  have h := lagrange (fun t => (x t c : ℝ))
  rw [Fintype.card_fin] at h
  have hnn : ∀ a b : Fin N, 0 ≤ ((x a c : ℝ) - x b c) ^ 2 := fun _ _ => sq_nonneg _
  constructor
  · intro h0 t t'
    have hs : ∑ a, ∑ b, ((x a c : ℝ) - x b c) ^ 2 = 0 := by linarith
    have h1 := (sum_eq_zero_iff_of_nonneg fun a _ => sum_nonneg fun b _ => hnn a b).1 hs t
      (mem_univ t)
    have h2 := (sum_eq_zero_iff_of_nonneg fun b _ => hnn t b).1 h1 t' (mem_univ t')
    have : (x t c : ℝ) = x t' c := by nlinarith
    exact_mod_cast this
  · intro he
    have hs : ∑ a, ∑ b, ((x a c : ℝ) - x b c) ^ 2 = 0 :=
      sum_eq_zero fun a _ => sum_eq_zero fun b _ => by rw [he a b]; ring
    linarith

-- The positivity facts used below.
private theorem facts (hN : 1 ≤ N) (hn : 2 ≤ n) :
    (0 : ℝ) < N ^ 2 * n ∧ (0 : ℝ) < n - 1 := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · positivity
  · linarith

/-- **For $N \ge 1$ items, $n \ge 2$ raters per item and $\bar P_e < 1$, Fleiss' kappa is at least
$-1/(n - 1)$.** The statement needs no condition on the counts beyond being natural numbers; when an
item does not have exactly $n$ ratings, $\bar P$ and $\bar P_e$ are only the formulas.

Source: the coefficient of J. L. Fleiss, *Measuring nominal scale agreement among many raters*,
Psychological Bulletin 76 (1971). Derived here: this statement. -/
theorem neg_inv_le_fleissKappa (hN : 1 ≤ N) (hn : 2 ≤ n) (x : Fin N → Fin k → ℕ)
    (he : fleissChance n x < 1) : -1 / ((n : ℝ) - 1) ≤ fleissKappa n x := by
  obtain ⟨hD, hn1⟩ := facts hN hn
  have hk := key hN hn x
  have hs : 0 ≤ ∑ c, (N * ∑ t, (x t c : ℝ) ^ 2 - (∑ t, (x t c : ℝ)) ^ 2) :=
    sum_nonneg fun c _ => category_nonneg x c
  have h0 : 0 ≤ (n - 1) * meanAgreement n x + 1 - n * fleissChance n x :=
    le_of_mul_le_mul_right (by rw [zero_mul, hk]; exact hs) hD
  unfold fleissKappa
  rw [div_le_div_iff₀ hn1 (by linarith)]
  nlinarith

/-- **For $N \ge 1$ items, $n \ge 2$ raters per item and $\bar P_e < 1$, Fleiss' kappa is
$-1/(n - 1)$ exactly when every category has the same count on every item.** That is,
$x_{tc} = x_{t'c}$ for every category $c$ and all items $t$ and $t'$. As for the bound, the counts
need not add up to $n$, and then $\bar P$ and $\bar P_e$ are only the formulas.

Source: derived here. -/
theorem fleissKappa_eq_neg_inv_iff (hN : 1 ≤ N) (hn : 2 ≤ n) (x : Fin N → Fin k → ℕ)
    (he : fleissChance n x < 1) :
    fleissKappa n x = -1 / ((n : ℝ) - 1) ↔ ∀ c t t', x t c = x t' c := by
  obtain ⟨hD, hn1⟩ := facts hN hn
  have hk := key hN hn x
  have hiff : fleissKappa n x = -1 / ((n : ℝ) - 1) ↔
      (n - 1) * meanAgreement n x + 1 - n * fleissChance n x = 0 := by
    unfold fleissKappa
    rw [div_eq_div_iff (by linarith) hn1.ne']
    constructor <;> intro h <;> linarith
  rw [hiff]
  constructor
  · intro h0 c
    rw [h0, zero_mul] at hk
    exact (category_eq_zero_iff x c).1
      ((sum_eq_zero_iff_of_nonneg fun c _ => category_nonneg x c).1 hk.symm c (mem_univ c))
  · intro he'
    have : ∑ c, (N * ∑ t, (x t c : ℝ) ^ 2 - (∑ t, (x t c : ℝ)) ^ 2) = 0 :=
      sum_eq_zero fun c _ => (category_eq_zero_iff x c).2 (he' c)
    rw [this] at hk
    rcases mul_eq_zero.1 hk with h | h
    · exact h
    · exact absurd h hD.ne'

-- One item: the squares of its counts add up to at most `n²`, with equality exactly when one
-- category holds all `n` ratings.
private theorem item_sq_le (hn : 1 ≤ n) (y : Fin k → ℕ) (hy : ∑ c, y c = n) :
    ∑ c, (y c : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 ∧
      (∑ c, (y c : ℝ) ^ 2 = (n : ℝ) ^ 2 ↔ ∃ c, y c = n) := by
  have hyR : ∑ c, (y c : ℝ) = n := by exact_mod_cast hy
  have hle : ∀ c, (y c : ℝ) ≤ n := fun c => by
    have : y c ≤ n := hy ▸ single_le_sum (fun d _ => Nat.zero_le (y d)) (mem_univ c)
    exact_mod_cast this
  -- the gap is a sum of nonnegative terms
  have hgap : (n : ℝ) ^ 2 - ∑ c, (y c : ℝ) ^ 2 = ∑ c, (y c : ℝ) * (n - y c) := by
    rw [sq (n : ℝ)]
    conv_lhs => rw [← hyR]
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [hyR]
    ring
  have hterm : ∀ c, 0 ≤ (y c : ℝ) * (n - y c) := fun c =>
    mul_nonneg (Nat.cast_nonneg _) (by linarith [hle c])
  refine ⟨by linarith [sum_nonneg fun c (_ : c ∈ univ) => hterm c], ?_⟩
  constructor
  · intro h
    have h0 : ∑ c, (y c : ℝ) * (n - y c) = 0 := by linarith
    have hc := fun c => (sum_eq_zero_iff_of_nonneg fun d _ => hterm d).1 h0 c (mem_univ c)
    by_contra hno
    have hall : ∀ c, y c = 0 := by
      intro c
      rcases mul_eq_zero.1 (hc c) with h1 | h1
      · exact_mod_cast h1
      · exact absurd (by have : (y c : ℝ) = n := by linarith
                         exact_mod_cast this) (fun h2 => hno ⟨c, h2⟩)
    have : ∑ c, y c = 0 := sum_eq_zero fun c _ => hall c
    omega
  · rintro ⟨c, hc⟩
    have hrest : ∀ d ∈ univ.erase c, y d = 0 := by
      have := add_sum_erase univ y (mem_univ c)
      rw [hy, hc] at this
      intro d hd
      exact (sum_eq_zero_iff.1 (by omega)) d hd
    have : ∑ d, (y d : ℝ) ^ 2 = (y c : ℝ) ^ 2 := by
      rw [← add_sum_erase _ _ (mem_univ c), sum_eq_zero fun d hd => by rw [hrest d hd]; simp,
        add_zero]
    rw [this, hc]

/-- **For $N \ge 1$ items, each rated by exactly $n \ge 2$ raters, and $\bar P_e < 1$, Fleiss' kappa
is at most $1$.**

Source: the coefficient of J. L. Fleiss, *Measuring nominal scale agreement among many raters*,
Psychological Bulletin 76 (1971). Derived here: this statement. -/
theorem fleissKappa_le_one (hN : 1 ≤ N) (hn : 2 ≤ n) (x : Fin N → Fin k → ℕ)
    (hx : ∀ t, ∑ c, x t c = n) (he : fleissChance n x < 1) : fleissKappa n x ≤ 1 := by
  obtain ⟨hD, hn1⟩ := facts hN hn
  have hn0 : (0 : ℝ) < n * (n - 1) := by
    have : (0 : ℝ) < n := by linarith
    positivity
  have hP : ∀ t, itemAgreement n x t ≤ 1 := fun t => by
    unfold itemAgreement
    rw [div_le_one hn0]
    have := (item_sq_le (by omega) (x t) (hx t)).1
    nlinarith
  have hm : meanAgreement n x ≤ 1 := by
    unfold meanAgreement
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_one hN']
    calc ∑ t, itemAgreement n x t ≤ ∑ _i : Fin N, (1 : ℝ) := sum_le_sum fun t _ => hP t
      _ = N := by simp
  unfold fleissKappa
  rw [div_le_one (by linarith)]
  linarith

/-- **For $N \ge 1$ items, each rated by exactly $n \ge 2$ raters, and $\bar P_e < 1$, Fleiss' kappa
is $1$ exactly when every item is rated unanimously.** That is, for every item $t$ some category $c$
has all $n$ ratings.

Source: derived here. -/
theorem fleissKappa_eq_one_iff (hN : 1 ≤ N) (hn : 2 ≤ n) (x : Fin N → Fin k → ℕ)
    (hx : ∀ t, ∑ c, x t c = n) (he : fleissChance n x < 1) :
    fleissKappa n x = 1 ↔ ∀ t, ∃ c, x t c = n := by
  obtain ⟨hD, hn1⟩ := facts hN hn
  have hn0 : (0 : ℝ) < n * (n - 1) := by
    have : (0 : ℝ) < n := by linarith
    positivity
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hP : ∀ t, itemAgreement n x t = 1 ↔ ∃ c, x t c = n := fun t => by
    unfold itemAgreement
    rw [div_eq_one_iff_eq hn0.ne', ← (item_sq_le (by omega) (x t) (hx t)).2]
    constructor <;> intro h <;> nlinarith
  have hPle : ∀ t, itemAgreement n x t ≤ 1 := fun t => by
    unfold itemAgreement
    rw [div_le_one hn0]
    have := (item_sq_le (by omega) (x t) (hx t)).1
    nlinarith
  unfold fleissKappa
  rw [div_eq_one_iff_eq (by linarith), sub_left_inj]
  unfold meanAgreement
  rw [div_eq_one_iff_eq hN'.ne']
  constructor
  · intro h t
    have hs : ∑ j, (1 - itemAgreement n x j) = 0 := by
      rw [sum_sub_distrib]; simp [h]
    exact (hP t).1 (by
      have := (sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.2 (hPle j)).1 hs t (mem_univ t)
      linarith)
  · intro h
    rw [sum_congr rfl fun t _ => (hP t).2 (h t)]
    simp

end Domains.Biology.StatisticalGenetics.FleissKappa
