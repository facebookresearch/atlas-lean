/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Selling one unit at the first price above the geometric mean of the price range

A seller has one unit to sell within $T$ days. One price is offered each day, every price lies in a
known range $[m, M]$ with $0 < m \le M$, and a unit not sold before the last day is sold at the last
price. A rule decides each day, from the prices seen so far, whether to sell. How close to the best
price of the $T$ days can a rule be sure to come? Selling at the first price at least $\sqrt{mM}$
comes within the factor $\sqrt{M/m}$, and no deterministic rule has a smaller guaranteed ratio. For
$m = M$ both statements hold with the ratio $1$.

* `earnings`: the price at which a rule sells, given the earlier prices and the prices to come.
* `reservationRule`: sell at the first price at least $\sqrt{mM}$.
* `le_sqrt_mul_earnings_reservationRule`: for $0 < m \le M$, every number $T \ge 1$ of days and
  prices in $[m, M]$, every price is at most $\sqrt{M/m}$ times the earnings of the
  reservation-price rule.
* `exists_le_sqrt_mul_earnings`: for $0 < m \le M$, every rule and every number $T \ge 2$ of days,
  some prices in $[m, M]$ make the best price at least $\sqrt{M/m}$ times what the rule earns.

**Reading.** For prices between $1$ and $100$ the reservation price is $10$: on the prices $3$, $20$
and $80$ the rule sells at $20$, and $80 \le 10 \cdot 20$. A rule that waits for a price of $50$
sells at $1$ on the prices $49$ and $1$ (tests).

## References

* R. El-Yaniv, A. Fiat, R. M. Karp and G. Turpin, *Optimal search and one-way trading online
  algorithms*, Algorithmica 30 (2001).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Online.OneWayTrading

/-- **The earnings of a selling rule.** A rule $r$ gives, for the prices $h$ of the earlier days and
the price $a$ of today, whether to sell today. From the history $h$ and the prices $a_1, \dots, a_T$
still to come, the earnings are the first $a_t$ with $t < T$ at which the rule sells, after the
history $h, a_1, \dots, a_{t-1}$, and $a_T$ when the rule does not sell before the last day. With no
day left, for the empty list of prices, the earnings are $0$.

Source: introduced here, as notation, for the one-way trading problem of R. El-Yaniv, A. Fiat, R. M.
Karp and G. Turpin, *Optimal search and one-way trading online algorithms*, Algorithmica 30
(2001). -/
noncomputable def earnings (r : List ℝ → ℝ → Bool) : List ℝ → List ℝ → ℝ
  | _, [] => 0
  | _, [a] => a
  | past, a :: b :: l => if r past a then a else earnings r (past ++ [a]) (b :: l)

/-- **The reservation-price rule: sell at the first price at least $\sqrt{mM}$.** For real $m$ and
$M$, the rule that sells today exactly when today's price is at least $\sqrt{mM}$, whatever the
earlier prices, with Lean's convention $\sqrt{x} = 0$ for $x < 0$.

Source: introduced here, as notation, for the reservation price policy of R. El-Yaniv, A. Fiat, R.
M. Karp and G. Turpin, *Optimal search and one-way trading online algorithms*, Algorithmica 30
(2001). -/
noncomputable def reservationRule (m M : ℝ) : List ℝ → ℝ → Bool :=
  fun _ a => decide (Real.sqrt (m * M) ≤ a)

-- The earnings are one of the prices.
private lemma earnings_mem (r : List ℝ → ℝ → Bool) :
    ∀ (past l : List ℝ), l ≠ [] → earnings r past l ∈ l
  | _, [], h => (h rfl).elim
  | _, [a], _ => by simp [earnings]
  | past, a :: b :: l, _ => by
    rw [earnings]
    split_ifs
    · simp
    · exact List.mem_cons_of_mem _ (earnings_mem r (past ++ [a]) (b :: l) (by simp))

-- The two identities of the reservation price.
private lemma sqrt_identities {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) :
    Real.sqrt (M / m) * Real.sqrt (m * M) = M ∧ Real.sqrt (M / m) * m = Real.sqrt (m * M) ∧
      1 ≤ Real.sqrt (M / m) ∧ Real.sqrt (m * M) ∈ Set.Icc m M := by
  have hM : 0 < M := hm.trans_le hmM
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Real.sqrt_mul (div_nonneg hM.le hm.le), show M / m * (m * M) = M ^ 2 by
      field_simp, Real.sqrt_sq hM.le]
  · rw [show m = Real.sqrt (m ^ 2) from (Real.sqrt_sq hm.le).symm]
    rw [← Real.sqrt_mul (div_nonneg hM.le (by positivity)), Real.sqrt_sq hm.le]
    congr 1
    field_simp
  · rw [Real.one_le_sqrt]
    rw [le_div_iff₀ hm]
    linarith
  · constructor
    · calc m = Real.sqrt (m * m) := (Real.sqrt_mul_self hm.le).symm
        _ ≤ Real.sqrt (m * M) := Real.sqrt_le_sqrt (by nlinarith)
    · calc Real.sqrt (m * M) ≤ Real.sqrt (M * M) := Real.sqrt_le_sqrt (by nlinarith)
        _ = M := Real.sqrt_mul_self hM.le

-- The bound of the reservation-price rule, from every history.
private lemma le_sqrt_mul_earnings_aux {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) :
    ∀ (past l : List ℝ), l ≠ [] → (∀ q ∈ l, q ∈ Set.Icc m M) →
      ∀ q ∈ l, q ≤ Real.sqrt (M / m) * earnings (reservationRule m M) past l
  | _, [], h, _ => (h rfl).elim
  | _, [a], _, hl => by
    intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    simp only [earnings]
    have ha := hl q (by simp)
    have h1 := (sqrt_identities hm hmM).2.2.1
    nlinarith [ha.1]
  | past, a :: b :: l, _, hl => by
    obtain ⟨i1, i2, i3, i4⟩ := sqrt_identities hm hmM
    rw [earnings]
    by_cases hs : Real.sqrt (m * M) ≤ a
    · have hr : reservationRule m M past a = true := by simp [reservationRule, hs]
      rw [ite_eq_left hr]
      intro q hq
      have hqM := (hl q hq).2
      nlinarith [Real.sqrt_nonneg (M / m)]
    · have hr : reservationRule m M past a = false := by simp [reservationRule, hs]
      rw [ite_eq_right (by simp [hr])]
      have hl' : ∀ q ∈ b :: l, q ∈ Set.Icc m M := fun q hq => hl q (List.mem_cons_of_mem _ hq)
      have ih := le_sqrt_mul_earnings_aux hm hmM (past ++ [a]) (b :: l) (by simp) hl'
      have hE := (hl' _ (earnings_mem (reservationRule m M) (past ++ [a]) (b :: l) (by simp))).1
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · rw [not_le] at hs
        nlinarith [Real.sqrt_nonneg (M / m)]
      · exact ih q hq

/-- **For $0 < m \le M$, every number $T \ge 1$ of days and prices in $[m, M]$, every price is at
most $\sqrt{M/m}$ times the earnings of the reservation-price rule.** Let $0 < m \le M$ and let
$a_1, \dots, a_T$, $T \ge 1$, be prices in $[m, M]$. Then the reservation-price rule, from the empty
history, earns an amount $E$ with $a_t \le \sqrt{M/m}\, E$ for every day $t$.

Source: in substance, R. El-Yaniv, A. Fiat, R. M. Karp and G. Turpin, *Optimal search and one-way
trading online algorithms*, Algorithmica 30 (2001). Derived here: the statement in this form. -/
theorem le_sqrt_mul_earnings_reservationRule {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    {p : List ℝ} (hp : p ≠ []) (hpr : ∀ q ∈ p, q ∈ Set.Icc m M) :
    ∀ q ∈ p, q ≤ Real.sqrt (M / m) * earnings (reservationRule m M) [] p :=
  le_sqrt_mul_earnings_aux hm hmM [] p hp hpr

/-- **For $0 < m \le M$, every rule and every number $T \ge 2$ of days, some prices in $[m, M]$ make
the best price at least $\sqrt{M/m}$ times what the rule earns: no deterministic rule has a smaller
guaranteed ratio.** Let $0 < m \le M$, let $r$ be a rule and $T \ge 2$. Then there are prices
$a_1, \dots, a_T$ in $[m, M]$ and a day $t$ with $\sqrt{M/m}\, E \le a_t$, where $E$ is the earnings
of $r$ from the empty history.

Source: in substance, R. El-Yaniv, A. Fiat, R. M. Karp and G. Turpin, *Optimal search and one-way
trading online algorithms*, Algorithmica 30 (2001). Derived here: the statement in this form. -/
theorem exists_le_sqrt_mul_earnings {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (r : List ℝ → ℝ → Bool) {T : ℕ} (hT : 2 ≤ T) :
    ∃ p : List ℝ, p.length = T ∧ (∀ q ∈ p, q ∈ Set.Icc m M) ∧
      ∃ q ∈ p, Real.sqrt (M / m) * earnings r [] p ≤ q := by
  obtain ⟨i1, i2, i3, i4⟩ := sqrt_identities hm hmM
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 2 := ⟨T - 2, by omega⟩
  by_cases hr : r [] (Real.sqrt (m * M)) = true
  · -- the rule sells on day 1: the later days show `M`
    refine ⟨Real.sqrt (m * M) :: List.replicate (k + 1) M, by simp, ?_, M, by simp, ?_⟩
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact i4
      · rw [List.eq_of_mem_replicate hq]
        exact ⟨hmM, le_rfl⟩
    · rw [List.replicate_succ, earnings, ite_eq_left hr, i1]
  · -- the rule holds on day 1: the later days show `m`
    refine ⟨Real.sqrt (m * M) :: List.replicate (k + 1) m, by simp, ?_, Real.sqrt (m * M),
      by simp, ?_⟩
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact i4
      · rw [List.eq_of_mem_replicate hq]
        exact ⟨le_rfl, hmM⟩
    · rw [List.replicate_succ, earnings, ite_eq_right hr, ← List.replicate_succ]
      have hE := earnings_mem r ([] ++ [Real.sqrt (m * M)]) (List.replicate (k + 1) m) (by simp)
      rw [List.eq_of_mem_replicate hE, i2]

end Cslib.Algorithms.Lean.Online.OneWayTrading
