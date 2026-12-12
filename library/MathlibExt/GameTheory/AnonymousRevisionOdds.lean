/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Inverse anonymous binary revision from an occupancy histogram -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AnonymousRevisionOdds

open Finset

/-- **Conservation of occupancy probability under asynchronous revision.** There are
$n>0$ players with binary actions. Pick one uniformly; if $k$ of the other players are
active, it chooses activity with probability $a_k$. Given count probabilities $p_k$, the
upward net flow between $k$ and $k+1$, scaled by $n$, is
$J_k=p_k(n-k)a_k-p_{k+1}(k+1)(1-a_k)$. Stationarity requires zero net outflow at the
lower boundary and conservation at each interior count. Counts run from zero to $n$;
values of these arrays outside the indicated range are irrelevant.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §4.4, equation (4.9), p. 87, relates potential
differences to unilateral payoff differences. The random revision process is defined here. -/
def Stationary (n : ℕ) (a p : ℕ → ℝ) :=
  let J := fun k : ℕ => p k * (n - k : ℕ) * a k - p (k + 1) * (k + 1 : ℕ) * (1 - a k)
  J 0=0 ∧ ∀ k, k + 1<n → J (k + 1)=J k

private theorem zero_flow (n : ℕ) (hn : 0 < n) (a p : ℕ → ℝ) : Stationary n a p ↔
    ∀ k<n, p k * (n - k : ℕ) * a k=p (k + 1) * (k + 1 : ℕ) * (1 - a k) := by
  dsimp [Stationary]; constructor
  · rintro ⟨first, interior⟩ k hk; induction k with
    | zero => simpa using sub_eq_zero.mp first
    | succ k ih => have e := interior k hk; linarith [ih (by omega)]
  · intro eq; exact ⟨sub_eq_zero.mpr (eq 0 hn), fun k hk => by
      rw [sub_eq_zero.mpr (eq (k + 1) hk), sub_eq_zero.mpr (eq k (by omega))]⟩

/-- **Exact revision odds identified by a count histogram.** For $n>0$ suppose every count from
zero to $n$ has strictly positive probability. The histogram is stationary precisely when the
probability of choosing activity against $k$ active opponents is
$(k+1)p_{k+1}/((n-k)p_k+(k+1)p_{k+1})$ for every $k<n$. All these probabilities lie strictly
between zero and one. The ratio of successive histogram masses need not equal the revision odds:
multiply the mass ratio by $(k+1)/(n-k)$ to obtain them. A common positive rescaling of a
histogram does not affect this test.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §4.4, equation (4.9), p. 87, describes action
incentives. Identification of the revision probabilities is proved here. -/
theorem identify (n : ℕ) (hn : 0 < n) (p a : ℕ → ℝ) (hp : ∀ k ≤ n, 0 < p k) :
    let prob := fun k : ℕ =>
      (p (k + 1) * (k + 1 : ℕ)) / (p k * (n - k : ℕ) + p (k + 1) * (k + 1 : ℕ))
    (Stationary n a p ↔ ∀ k<n, a k=prob k) ∧ ∀ k<n, prob k ∈ Set.Ioo 0 1 := by
  intro prob
  have bounds k (h : k<n) : 0 < p k * (n - k : ℕ) ∧ 0 < p (k + 1) * (k + 1 : ℕ) := by
    have a := hp k h.le; have b := hp (k + 1) h; have c : 0<n - k := by omega
    constructor <;> positivity
  rw [zero_flow n hn]; constructor
  · constructor
    · intro f k hk; obtain ⟨l, r⟩ := bounds k hk; apply (eq_div_iff (add_pos l r).ne').2
      linarith [f k hk]
    · intro f k hk; obtain ⟨l, r⟩ := bounds k hk
      have w := (eq_div_iff (add_pos l r).ne').1 (f k hk); linarith
  · intro k hk; obtain ⟨l, r⟩ := bounds k hk
    exact ⟨div_pos r (add_pos l r), (div_lt_one (add_pos l r)).2 (by linarith)⟩

/-- **Unique normalized stationary count law.** For $n>0$, if every revision probability is
strictly between zero and one, start a weight sequence at $w_0=1$. Multiply each $w_k$ by
$(n-k)a_k/((k+1)(1-a_k))$ to get $w_{k+1}$. Dividing by the sum of these $n+1$ weights gives a
stationary histogram. Every normalized stationary histogram agrees with this one on every
admissible count, and is strictly positive there. No hypothesis is made about the probabilities
assigned to array indices beyond the feasible count range.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §4.4, equation (4.9), p. 87, concerns unilateral
incentives. The normalized occupancy law for stochastic revision is proved here. -/
theorem law (n : ℕ) (hn : 0 < n) (a : ℕ → ℝ) (ha : ∀ k < n, a k ∈ Set.Ioo 0 1) :
    let r := fun k : ℕ => ((n - k : ℕ) * a k) / ((k + 1 : ℕ) * (1 - a k))
    let w := fun k => ∏ j ∈ range k, r j
    let Z := ∑ k ∈ range (n + 1), w k
    (∀ k ≤ n, 0 < w k / Z) ∧ Stationary n a (fun k => w k / Z) ∧
      (∑ k ∈ range (n + 1), w k / Z)=1 ∧ ∀ p, Stationary n a p → (∑ k ∈ range (n + 1), p k)=1 →
        ∀ k ≤ n, p k=w k / Z := by
  intro r w Z
  have den k (hk : k<n) : 0 < (k + 1 : ℕ) * (1 - a k) := by
    have h := sub_pos.mpr (ha _ hk).2; positivity
  have rp k (hk : k<n) : 0 < r k := by
    have h := (ha k hk).1; have sub : 0<n - k := by omega
    exact div_pos (by positivity) (den k hk)
  have wp k (hk : k ≤ n) : 0 < w k := prod_pos fun j hj => rp j ((mem_range.mp hj).trans_le hk)
  have zpos : 0 < Z := sum_pos (fun k h => wp k (by simpa using mem_range.mp h))
    (by simp : (range (n + 1)).Nonempty)
  have step k (hk : k<n) : w (k + 1) * ((k + 1 : ℕ) * (1 - a k))=w k * ((n - k : ℕ) * a k) := by
    dsimp only [w]; rw [prod_range_succ, mul_assoc]; congr 1
    exact div_mul_cancel₀ _ (den k hk).ne'
  refine ⟨fun k hk => div_pos (wp k hk) zpos, (zero_flow _ hn _ _).2 ?_, ?_, ?_⟩
  · intro k hk; have e := step k hk; field_simp; linarith
  · rw [← sum_div]; exact div_self zpos.ne'
  · intro p st mass
    have scale k (hk : k ≤ n) : p k=p 0 * w k := by
      induction k with
      | zero => simp [w]
      | succ k ih =>
        have e := (zero_flow _ hn _ _).1 st k hk; rw [ih (by omega)] at e
        apply mul_right_cancel₀ (den k hk).ne'
        rw [mul_assoc, step k hk]; linarith
    have total : p 0 * Z=1 := by
      dsimp [Z]; rw [mul_sum]
      exact (sum_congr rfl fun k h => (scale k (by simpa using mem_range.mp h)).symm).trans mass
    intro k hk; apply (eq_div_iff zpos.ne').2; rw [scale k hk]; linear_combination w k * total

end MathlibExt.GameTheory.AnonymousRevisionOdds
