/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.IndustrialOrganization.LinearMonopoly
import Mathlib.Tactic

/-!
# Successive monopolies: double marginalization in a chain of firms

A chain of $n \ge 1$ firms with zero costs brings a good to consumers who buy $\max(0, 1 - p)$ at
price $p$. Firm $0$ pays $0$. Each firm $k < n$ sets the price at which it sells on as a function of
the price $w$ it pays, never below $w$; firm $n - 1$ sells to the consumers. Each firm earns its
margin times the quantity the consumers buy. In every subgame-perfect equilibrium each firm $k < n$
sets $(1 + w)/2$ at every input price $w < 1$, its unique best response; at an input price $w \ge 1$
every price it may set sells nothing. Firm $k < n$ then sets $1 - 2^{-(k+1)}$, the consumers buy
$2^{-n}$, firm $k$ earns $2^{-(n+k+1)}$, and firm $0$ takes the share $2^{n-1}/(2^n - 1)$ of the
profit of the chain. For $n \ge 2$ the chain earns less than the integrated monopoly, and the
consumers buy less and are worse off.

* `demand`, `finalPrice`, `IsSubgamePerfect`, `pathPrice`, `profit`, `consumerSurplus`: the
  demand, the price paid by the consumers when the later firms follow a strategy profile,
  subgame perfection, the prices along the chain, the profits and the consumer surplus.
* `demand_finalPrice_of_one_le`, `best_response_unique`: when every firm prices at least at its
  input price, a price of at least $1$ sells nothing; when no firm prices below its input price and
  the later firms set $(1 + w)/2$ at input prices $w < 1$, a firm that pays $w < 1$ earns strictly
  less with any price other than $(1 + w)/2$.
* `isSubgamePerfect_iff`, `halfway`, `isSubgamePerfect_halfway`: a profile with $\sigma_k(w) \ge w$
  for every index $k$ and every real $w$ is subgame perfect exactly when each of the $n$ firms sets
  $(1 + w)/2$ at input prices $w < 1$; such a profile exists for every $n$.
* `outcome_of_isSubgamePerfect`: for $n \ge 1$, the prices, the quantity, the profits, the share
  of firm $0$ and the consumer surplus in every subgame-perfect equilibrium.
* `integrated`, `integrated_better`: the integrated monopoly of `LinearMonopoly` with inverse demand
  $1 - q$ and zero cost sells $1/2$ and earns $1/4$, as a chain of one firm does in subgame-perfect
  equilibrium; for $n \ge 2$ a subgame-perfect chain earns less, sells less and leaves less consumer
  surplus.

**Reading.** In subgame-perfect equilibrium with two firms instead of one, the consumers buy $1/4$
instead of $1/2$, the firms together earn $3/16$ instead of $1/4$, and the consumer surplus falls
from $1/8$ to $1/32$. With ten firms the consumers buy $1/1024$ of the good, and the first firm
still takes $512/1023$ of what the chain earns.

## References

* J. J. Spengler, *Vertical integration and antitrust policy*, Journal of Political Economy 58(4)
  (1950), 347–352.
* J. Tirole, *The Theory of Industrial Organization*, MIT Press, 1988, Chapter 4.
-/

@[expose] public section

namespace MathlibExt.Economics.MarkupChain

open Finset

/-- **The demand of the consumers.** At price $p$ the consumers buy $\max(0, 1 - p)$.

Source: in substance J. Tirole, *The Theory of Industrial Organization*, MIT Press, 1988, Chapter 4,
for linear demand. -/
noncomputable def demand (p : ℝ) : ℝ := max 0 (1 - p)

/-- **The price paid by the consumers.** When firm $k$ pays $w$ and the $m$ firms
$k, k + 1, \ldots, k + m - 1$ set their prices in turn by the profile $\sigma$, each as a function
of the price it pays, the last price set; for $m = 0$ it is $w$.

Source: introduced here as notation. -/
def finalPrice (σ : ℕ → ℝ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | _, 0, w => w
  | k, m + 1, w => finalPrice σ (k + 1) m (σ k w)

/-- **Subgame perfection in a chain of $n$ firms.** The price $\sigma_k(w)$ depends only on the
price $w$ that firm $k$ pays, and $\sigma_k(w) \ge w$ is asked for every natural number $k$ and
every real $w$. The profile is subgame perfect when, for every $k < n$ and every input price $w$, no
price $v \ge w$ earns firm $k$ more than $\sigma_k(w)$ when the later firms $k + 1, \ldots, n - 1$
follow $\sigma$; firm $k$ earns $v - w$ times the demand at the price paid by the consumers.

Source: for the two-firm pricing problem, J. J. Spengler, *Vertical integration and antitrust
policy*, Journal of Political Economy 58(4) (1950), 347–352, and J. Tirole, *The Theory of
Industrial Organization*, MIT Press, 1988, Chapter 4. The pure rules, global price constraint and
optimality at every real input for an arbitrary chain are the formulation here. -/
def IsSubgamePerfect (n : ℕ) (σ : ℕ → ℝ → ℝ) : Prop :=
  (∀ k w, w ≤ σ k w) ∧
    ∀ k < n, ∀ w v, w ≤ v →
      (v - w) * demand (finalPrice σ (k + 1) (n - k - 1) v) ≤
        (σ k w - w) * demand (finalPrice σ (k + 1) (n - k - 1) (σ k w))

/-- **The prices along the chain.** The prices set by firms $0, 1, 2, \ldots$ when each follows
$\sigma$ and firm $0$ pays $0$.

Source: introduced here as notation. -/
def pathPrice (σ : ℕ → ℝ → ℝ) : ℕ → ℝ
  | 0 => σ 0 0
  | k + 1 => σ (k + 1) (pathPrice σ k)

/-- **The profit of firm $k < n$ along the chain.** Its margin over the price it pays ($0$ for firm
$0$) times the demand at the price set by firm $n - 1$; for $n = 0$ the subtraction of natural
numbers gives $n - 1 = 0$, and the demand is taken at the price of firm $0$.

Source: for the two-firm margins, J. J. Spengler, *Vertical integration and antitrust policy*,
Journal of Political Economy 58(4) (1950), 347–352. Written here for an arbitrary chain. -/
noncomputable def profit (n : ℕ) (σ : ℕ → ℝ → ℝ) (k : ℕ) : ℝ :=
  (pathPrice σ k - if k = 0 then 0 else pathPrice σ (k - 1)) * demand (pathPrice σ (n - 1))

/-- **The consumer surplus.** At price $p$, the area $\max(0, 1 - p)^2/2$ under the demand curve
above $p$.

Source: in substance J. Tirole, *The Theory of Industrial Organization*, MIT Press, 1988, Chapter 4.
-/
noncomputable def consumerSurplus (p : ℝ) : ℝ := demand p ^ 2 / 2

/-- **The halving strategy.** At an input price $w < 1$ set $(1 + w)/2$; otherwise set $w$.

Source: for the two-firm linear-demand calculation, J. Tirole, *The Theory of Industrial
Organization*, MIT Press, 1988, Chapter 4. Setting the price equal to the input at or above $1$ is a
convention here. -/
noncomputable def halfway (_k : ℕ) (w : ℝ) : ℝ := if w < 1 then (1 + w) / 2 else w

/-- **The integrated monopoly.** The monopoly with inverse demand $1 - q$ and zero cost of
`LinearMonopoly`, whose demand at price $p \le 1$ is the demand $1 - p$ of the consumers of the
chain.

Source: a case of `LinearMonopoly.Model`. -/
def integrated : LinearMonopoly.Model := ⟨1, 1, 0, one_pos, zero_lt_one⟩

/-! ### Prices downstream -/

private theorem le_finalPrice {σ : ℕ → ℝ → ℝ} (hval : ∀ k w, w ≤ σ k w) :
    ∀ m k w, w ≤ finalPrice σ k m w
  | 0, _, _ => le_rfl
  | m + 1, k, w => (hval k w).trans (le_finalPrice hval m (k + 1) (σ k w))

private theorem finalPrice_best {σ : ℕ → ℝ → ℝ} :
    ∀ m k, (∀ j, k ≤ j → j < k + m → ∀ w < 1, σ j w = (1 + w) / 2) →
      ∀ v < 1, finalPrice σ k m v = 1 - (1 - v) / 2 ^ m
  | 0, _, _, v, _ => by simp [finalPrice]
  | m + 1, k, h, v, hv => by
    rw [finalPrice, h k le_rfl (by omega) v hv,
      finalPrice_best m (k + 1) (fun j hj1 hj2 => h j (by omega) (by omega)) _ (by linarith)]
    rw [pow_succ]
    field_simp
    ring

-- The profit of a firm whose downstream firms all halve the distance to `1`.
private theorem profit_downstream {σ : ℕ → ℝ → ℝ} (hval : ∀ k w, w ≤ σ k w) {k m : ℕ}
    (h : ∀ j, k ≤ j → j < k + m → ∀ w < 1, σ j w = (1 + w) / 2) (w v : ℝ) :
    (v - w) * demand (finalPrice σ k m v) = if v < 1 then (v - w) * ((1 - v) / 2 ^ m) else 0 := by
  split_ifs with hv
  · rw [finalPrice_best m k h v hv, demand,
      show 1 - (1 - (1 - v) / 2 ^ m) = (1 - v) / 2 ^ m by ring,
      max_eq_right (div_nonneg (by linarith) (by positivity))]
  · have : 1 ≤ finalPrice σ k m v := (not_lt.1 hv).trans (le_finalPrice hval m k v)
    rw [demand, max_eq_left (by linarith), mul_zero]

-- Halving the distance to `1` is the unique best response to an input price below `1`.
private theorem best_response {w : ℝ} (hw : w < 1) (v : ℝ) (m : ℕ) :
    (if v < 1 then (v - w) * ((1 - v) / 2 ^ m) else 0) ≤
        ((1 + w) / 2 - w) * ((1 - (1 + w) / 2) / 2 ^ m) ∧
      (v ≠ (1 + w) / 2 → (if v < 1 then (v - w) * ((1 - v) / 2 ^ m) else 0) <
        ((1 + w) / 2 - w) * ((1 - (1 + w) / 2) / 2 ^ m)) := by
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have key : ((1 + w) / 2 - w) * ((1 - (1 + w) / 2) / 2 ^ m) = (1 - w) ^ 2 / 4 / 2 ^ m := by
    field_simp; ring
  rw [key]
  have hpos : 0 < (1 - w) ^ 2 / 4 / 2 ^ m := by
    have : 0 < 1 - w := by linarith
    positivity
  split_ifs with hv
  · have hgap := LinearMonopoly.profit_gap_eq
      (⟨1, 1, w, by norm_num, hw⟩ : LinearMonopoly.Model) (1 - v)
    have e : (v - w) * ((1 - v) / 2 ^ m) =
        (1 - w) ^ 2 / 4 / 2 ^ m - (v - (1 + w) / 2) ^ 2 / 2 ^ m := by
      norm_num [LinearMonopoly.profit, LinearMonopoly.inverseDemand,
        LinearMonopoly.monopolyQuantity] at hgap
      field_simp
      nlinarith [hgap]
    rw [e]
    refine ⟨by have := div_nonneg (sq_nonneg (v - (1 + w) / 2)) h2.le; linarith, fun hne => ?_⟩
    have : 0 < (v - (1 + w) / 2) ^ 2 / 2 ^ m := div_pos (by positivity) h2
    linarith
  · exact ⟨hpos.le, fun _ => hpos⟩

/-- **When every firm prices at least at its input price, a price of at least $1$ sells nothing to
consumers who buy $\max(0, 1 - p)$ at price $p$.** If every firm sets a price at least equal to the
price it pays, then after a price $v \ge 1$ the price paid by the consumers is at least $v$, and the
consumers buy nothing, whatever the later firms do.

Source: derived here. -/
theorem demand_finalPrice_of_one_le {σ : ℕ → ℝ → ℝ} (hval : ∀ k w, w ≤ σ k w) (k m : ℕ)
    {v : ℝ} (hv : 1 ≤ v) : demand (finalPrice σ k m v) = 0 := by
  rw [demand, max_eq_left (by linarith [le_finalPrice hval m k v])]

/-- **For consumers who buy $\max(0, 1 - p)$ at price $p$ and firms that never price below their
input price, when no firm prices below its input price and the later firms set $(1 + w)/2$ at input
prices $w < 1$, this price is the unique best response of a firm to an input price below $1$.** If
every firm prices at least at its input price and the firms $j$ with $k < j < n$ set $(1 + w)/2$ at
input prices $w < 1$, then for $w < 1$ every real $v \ne (1 + w)/2$ earns firm $k$ strictly less
than $(1 + w)/2$.

Source: in substance for the two-firm linear-demand best responses, J. Tirole, *The Theory of
Industrial Organization*, MIT Press, 1988, Chapter 4. The comparison for arbitrary downstream length
and every other real price is derived here. -/
theorem best_response_unique {n : ℕ} {σ : ℕ → ℝ → ℝ} (hval : ∀ k w, w ≤ σ k w) {k : ℕ}
    (hdown : ∀ j, k < j → j < n → ∀ w < 1, σ j w = (1 + w) / 2) {w v : ℝ} (hw : w < 1)
    (hne : v ≠ (1 + w) / 2) :
    (v - w) * demand (finalPrice σ (k + 1) (n - k - 1) v) <
      ((1 + w) / 2 - w) * demand (finalPrice σ (k + 1) (n - k - 1) ((1 + w) / 2)) := by
  have h : ∀ j, k + 1 ≤ j → j < k + 1 + (n - k - 1) → ∀ w < 1, σ j w = (1 + w) / 2 :=
    fun j hj1 hj2 => hdown j (by omega) (by omega)
  rw [profit_downstream hval h, profit_downstream hval h,
    ite_eq_left (show (1 + w) / 2 < 1 by linarith)]
  exact (best_response hw v _).2 hne

/-! ### Subgame perfection -/

/-- **In a chain of $n$ firms with zero costs and demand $\max(0, 1 - p)$, a profile of prices never
below the input price is subgame perfect if and only if every firm $k < n$ sets $(1 + w)/2$ at every
input price $w < 1$.** A profile in which every firm prices at least at its input price is subgame
perfect exactly when each firm $k < n$ sets $(1 + w)/2$ at every input price $w < 1$; at input
prices $w \ge 1$ the condition asks only for prices at least $w$.

Source: derived here for arbitrary length and every real input. For two-firm double marginalization,
see J. J. Spengler, *Vertical integration and antitrust policy*, Journal of Political Economy 58(4)
(1950), 347–352. -/
theorem isSubgamePerfect_iff (n : ℕ) (σ : ℕ → ℝ → ℝ) :
    IsSubgamePerfect n σ ↔ (∀ k w, w ≤ σ k w) ∧ ∀ k < n, ∀ w < 1, σ k w = (1 + w) / 2 := by
  constructor
  · rintro ⟨hval, hopt⟩
    refine ⟨hval, ?_⟩
    have hall : ∀ m k, k + m = n → ∀ j, k ≤ j → j < n → ∀ w < 1, σ j w = (1 + w) / 2 := by
      intro m
      induction m with
      | zero => intro k hk j hj1 hj2; omega
      | succ m ih =>
        intro k hk j hj1 hj2 w hw
        rcases eq_or_lt_of_le hj1 with hkj | hj
        · subst hkj
          have hdown : ∀ i, k + 1 ≤ i → i < k + 1 + (n - k - 1) → ∀ w < 1,
              σ i w = (1 + w) / 2 := fun i hi1 hi2 => ih (k + 1) (by omega) i hi1 (by omega)
          by_contra hne
          have h1 := hopt k hj2 w ((1 + w) / 2) (by linarith)
          rw [profit_downstream hval hdown, profit_downstream hval hdown] at h1
          have h2 := (best_response hw (σ k w) (n - k - 1)).2 hne
          have h3 := (best_response hw ((1 + w) / 2) (n - k - 1)).1
          rw [ite_eq_left (show (1 + w) / 2 < 1 by linarith)] at h1 h3
          linarith
        · exact ih (k + 1) (by omega) j hj hj2 w hw
    exact fun k hk w hw => hall n 0 (by omega) k (Nat.zero_le k) hk w hw
  · rintro ⟨hval, hbest⟩
    refine ⟨hval, fun k hk w v hwv => ?_⟩
    have hdown : ∀ i, k + 1 ≤ i → i < k + 1 + (n - k - 1) → ∀ w < 1, σ i w = (1 + w) / 2 :=
      fun i hi1 hi2 => hbest i (by omega)
    rw [profit_downstream hval hdown, profit_downstream hval hdown]
    by_cases hw : w < 1
    · rw [hbest k hk w hw, ite_eq_left (show (1 + w) / 2 < 1 by linarith)]
      exact (best_response hw v _).1
    · have h1 : ¬ σ k w < 1 := fun h => hw ((hval k w).trans_lt h)
      have h2 : ¬ v < 1 := fun h => hw (hwv.trans_lt h)
      rw [ite_eq_right h1, ite_eq_right h2]

/-- **With zero costs and demand $\max(0, 1 - p)$, the halving strategy is subgame perfect in a
chain of any length.** For every $n$, the profile in which each firm sets $(1 + w)/2$ at input
prices $w < 1$ and $w$ otherwise is subgame perfect.

Source: derived here. -/
theorem isSubgamePerfect_halfway (n : ℕ) : IsSubgamePerfect n halfway := by
  rw [isSubgamePerfect_iff]
  refine ⟨fun k w => ?_, fun k _ w hw => ite_eq_left hw⟩
  unfold halfway
  split_ifs with h
  · linarith
  · exact le_rfl

/-! ### The outcome -/

private theorem pathPrice_eq {n : ℕ} {σ : ℕ → ℝ → ℝ} (hσ : IsSubgamePerfect n σ) :
    ∀ k < n, pathPrice σ k = 1 - (1 / 2) ^ (k + 1) := by
  have hbest := ((isSubgamePerfect_iff n σ).1 hσ).2
  intro k
  induction k with
  | zero => intro hk; rw [pathPrice, hbest 0 hk 0 (by norm_num)]; norm_num
  | succ k ih =>
    intro hk
    have hp := ih (by omega)
    have h0 : 0 < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    rw [pathPrice, hp, hbest (k + 1) hk _ (by linarith), pow_succ (1 / 2 : ℝ) (k + 1)]
    ring

/-- **In every subgame-perfect equilibrium of a chain of $n \ge 1$ firms with zero costs and demand
$\max(0, 1 - p)$, the first firm paying $0$, firm $k < n$ sets the price $1 - 2^{-(k+1)}$, the
consumers buy $2^{-n}$ and firm $0$ takes the share $2^{n-1}/(2^n - 1)$ of the profit of the
chain.** Firm $k < n$ sets $1 - 2^{-(k+1)}$, the consumers buy $2^{-n}$, firm $k$ earns
$2^{-(n+k+1)}$, the chain earns $2^{-n}(1 - 2^{-n})$, firm $0$ takes the share $2^{n-1}/(2^n - 1)$
of it, and the consumer surplus is $2^{-(2n+1)}$.

Source: for two-firm double marginalization, J. J. Spengler, *Vertical integration and antitrust
policy*, Journal of Political Economy 58(4) (1950), 347–352; for the linear-demand calculation, J.
Tirole, *The Theory of Industrial Organization*, MIT Press, 1988, Chapter 4. The general chain
formulas, including the first firm's share and consumer surplus, are derived here. -/
theorem outcome_of_isSubgamePerfect {n : ℕ} (hn : 1 ≤ n) {σ : ℕ → ℝ → ℝ}
    (hσ : IsSubgamePerfect n σ) :
    (∀ k < n, pathPrice σ k = 1 - (1 / 2) ^ (k + 1)) ∧
      demand (pathPrice σ (n - 1)) = (1 / 2) ^ n ∧
      (∀ k < n, profit n σ k = (1 / 2) ^ (n + k + 1)) ∧
      ∑ k ∈ range n, profit n σ k = (1 / 2) ^ n * (1 - (1 / 2) ^ n) ∧
      profit n σ 0 / ∑ k ∈ range n, profit n σ k = 2 ^ (n - 1) / (2 ^ n - 1) ∧
      consumerSurplus (pathPrice σ (n - 1)) = (1 / 2) ^ (2 * n + 1) := by
  have hp := pathPrice_eq hσ
  have hq : demand (pathPrice σ (n - 1)) = (1 / 2) ^ n := by
    rw [hp (n - 1) (by omega), Nat.sub_add_cancel hn, demand,
      show 1 - (1 - (1 / 2 : ℝ) ^ n) = (1 / 2) ^ n by ring, max_eq_right (by positivity)]
  have hprof : ∀ k < n, profit n σ k = (1 / 2) ^ (n + k + 1) := by
    intro k hk
    rw [profit, hq, hp k hk]
    rcases k with _ | k
    · simp only [↓reduceIte]
      rw [pow_add]; ring
    · rw [ite_eq_right (by omega), Nat.add_sub_cancel, hp k (by omega)]
      rw [pow_add, pow_add, pow_succ, pow_succ]
      ring
  have htot : ∑ k ∈ range n, profit n σ k = (1 / 2) ^ n * (1 - (1 / 2) ^ n) := by
    rw [sum_congr rfl fun k hk => hprof k (mem_range.1 hk)]
    have : ∀ k, (1 / 2 : ℝ) ^ (n + k + 1) = (1 / 2) ^ n * ((1 / 2) * (1 / 2) ^ k) := by
      intro k; rw [pow_add, pow_succ]; ring
    simp_rw [this]
    rw [← mul_sum, ← mul_sum, geom_sum_eq (by norm_num)]
    ring
  refine ⟨hp, hq, hprof, htot, ?_, ?_⟩
  · rw [htot, hprof 0 (by omega)]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel, add_zero]
    have ht : (0 : ℝ) < 2 ^ n' := by positivity
    have ht1 : (1 : ℝ) ≤ 2 ^ n' := one_le_pow₀ (by norm_num)
    rw [one_div_pow, one_div_pow, pow_succ, pow_succ]
    set t : ℝ := 2 ^ n'
    have h1 : t * 2 - 1 ≠ 0 := by linarith
    have h2 : t * 2 * 2 ≠ 0 := by positivity
    field_simp
  · rw [consumerSurplus, hq, ← pow_mul, pow_succ]
    ring

/-! ### The integrated firm -/

/-- **In every subgame-perfect equilibrium of a chain of $n \ge 2$ firms with zero costs and demand
$\max(0, 1 - p)$, the first firm paying $0$, the chain earns less and sells less than the integrated
monopoly, and the consumer surplus is lower.** The integrated monopoly with inverse demand $1 - q$
and zero cost sells $1/2$ and earns $1/4$, and a chain of one firm in subgame-perfect equilibrium
earns $1/4$; in every subgame-perfect equilibrium of a chain of $n \ge 2$ firms, the chain earns
less than $1/4$, the consumers buy less than $1/2$, and the consumer surplus is less than its value
at price $1/2$.

Source: in substance for the two-firm comparison, J. J. Spengler, *Vertical integration and
antitrust policy*, Journal of Political Economy 58(4) (1950), 347–352, and J. Tirole, *The Theory of
Industrial Organization*, MIT Press, 1988, Chapter 4. The extension to $n>2$ is derived here. -/
theorem integrated_better {n : ℕ} {σ : ℕ → ℝ → ℝ} (hσ : IsSubgamePerfect n σ) :
    LinearMonopoly.monopolyQuantity integrated = 1 / 2 ∧
      LinearMonopoly.profit integrated (LinearMonopoly.monopolyQuantity integrated) = 1 / 4 ∧
      (n = 1 → ∑ k ∈ range n, profit n σ k = 1 / 4) ∧
      (2 ≤ n → ∑ k ∈ range n, profit n σ k < 1 / 4 ∧
        demand (pathPrice σ (n - 1)) < 1 / 2 ∧
        consumerSurplus (pathPrice σ (n - 1)) < consumerSurplus (1 / 2)) := by
  have hm : LinearMonopoly.monopolyQuantity integrated = 1 / 2 := by
    norm_num [LinearMonopoly.monopolyQuantity, integrated]
  refine ⟨hm, ?_, fun h1 => ?_, fun h2 => ?_⟩
  · rw [hm]; simp [LinearMonopoly.profit, LinearMonopoly.inverseDemand, integrated]; norm_num
  · subst h1
    rw [(outcome_of_isSubgamePerfect le_rfl hσ).2.2.2.1]
    norm_num
  · obtain ⟨-, hq, -, htot, -, hcs⟩ := outcome_of_isSubgamePerfect (by omega) hσ
    have hx : (1 / 2 : ℝ) ^ n ≤ 1 / 4 := by
      calc (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) h2
        _ = 1 / 4 := by norm_num
    have hx0 : 0 < (1 / 2 : ℝ) ^ n := by positivity
    have hcs2 : consumerSurplus (1 / 2) = 1 / 8 := by
      rw [consumerSurplus, demand, max_eq_right (by norm_num)]; norm_num
    refine ⟨by rw [htot]; nlinarith, by rw [hq]; linarith, ?_⟩
    rw [hcs, hcs2, pow_succ, pow_mul]
    have : ((1 / 2 : ℝ) ^ 2) ^ n ≤ ((1 / 2 : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h2
    norm_num at this ⊢
    linarith

end MathlibExt.Economics.MarkupChain
