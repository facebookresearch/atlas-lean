/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Costly cognition and hold-up in contract design

Tirole's model of one-sided cognition in contract design: a buyer, who alone can think ahead
at a cost, and a seller contract on a common-knowledge design `A`, which a design `A′` that only
cognition reveals may beat; a delivered `A` can be renegotiated into `A′`, and the seller holds
the buyer up in that renegotiation.

## Main definitions

* `Params`: the values, costs, probability and bargaining powers of the model.
* `Params.posterior`, `Params.holdUp`: the posterior `ρ̂(b)` and the hold-up `h`.
* `Params.payoff`: the buyer's expected payoff from an intensity at a price.
* `Params.IsEquilibrium`: a pure-strategy equilibrium in which the buyer contracts on `A` when
  unaware.
* `IsCognitionCost`: a cognition cost on `[0, 1)` with Tirole's Assumption 1.

## Main results

* `cognition_holdUp`: the equilibrium price and intensity, the existence condition against
  non-local deviations, and the comparison with the efficient intensity.

## Implementation notes

The intensities range over `[0, 1)`, where the cost is finite; the source's `T_B(1) = +∞` is the
limit `T(b) → +∞` as `b → 1`, and the derivatives `T'` and `T''` are given as functions with
`HasDerivAt` hypotheses on `[0, 1)`. The positive seller's bargaining power `σ_pos` is added to
the source's parameters: with `σ = 0` the hold-up and the hold-up discount vanish, the
first-order condition reads `T'(b) = ρ a`, and the comparison with the efficient intensity
fails. The buyer's payoff (`payoff`) has all three choices after learning `A′` and both choices
when unaware, so an equilibrium excludes the non-local deviations as well as the local ones.

At the price of an equilibrium with intensity `b*`, the buyer's payoff is the larger of two
payoffs: `-T(b)` plus an affine function of `b` when he contracts on `A` when unaware, and
`-T(b) + ρ b β (v - c)` when he does not. As `T'` is strictly increasing, the first has its
unique maximum where `T'(b) = ρ a + ρ (h - ρ̂(b*) σ Δ)` (a support-line argument from the mean
value theorem); Assumption 1 makes `T'` minus the right-hand side of (4) strictly increasing,
and the intermediate value theorem gives the solutions, as `T'` is unbounded on `[0, 1)`. The
second payoff tends to `-∞` at `1`, so it has a maximizer on `[0, 1)` by compactness.

Not stated here: Tirole's Appendix 1 (condition (5) holds exactly when `β ≥ β₀` for some
`β₀ ∈ (0, 1)`), the comparative statics of `b*` in `a`, `Δ` and `σ`, the threshold `Δ*(a)` of
(6), the value of brightness or experience, and two-sided cognition.

## References

* J. Tirole, "Cognition and incomplete contracts", American Economic Review 99(1) (2009),
  265–294.
-/

@[expose] public section

namespace Domains.Economics.CognitionHoldUp

open Set Filter Topology

-- The parameters of the model: the buyer's utility `v` from the appropriate design, the seller's
-- cost `c`, the buyer's loss `Δ > 0` from the design `A` when `A′` is appropriate, the
-- adjustment cost `a ∈ [0, Δ)`, the probability `ρ ∈ (0, 1)` that `A′` is appropriate, and the
-- bargaining powers `β ≥ 0` of the buyer and `σ > 0` of the seller, `β + σ = 1`, with
-- `v - c - ρ a > 0`.
structure Params where
  /-- The buyer's utility from the appropriate design. -/
  v : ℝ
  /-- The seller's cost. -/
  c : ℝ
  /-- The buyer's loss from the design `A` when `A′` is appropriate. -/
  Δ : ℝ
  /-- The adjustment cost. -/
  a : ℝ
  /-- The probability that `A′` is appropriate. -/
  ρ : ℝ
  /-- The buyer's bargaining power. -/
  β : ℝ
  /-- The seller's bargaining power. -/
  σ : ℝ
  Δ_pos : 0 < Δ
  a_nonneg : 0 ≤ a
  a_lt_Δ : a < Δ
  ρ_pos : 0 < ρ
  ρ_lt_one : ρ < 1
  β_nonneg : 0 ≤ β
  σ_pos : 0 < σ
  β_add_σ : β + σ = 1
  gains_pos : 0 < v - c - ρ * a

namespace Params

variable (P : Params)

-- The posterior probability `ρ̂(b) = ρ (1 - b) / (1 - ρ b)` that `A` is not appropriate after the
-- intensity `b` and no discovery.
noncomputable def posterior (b : ℝ) : ℝ := P.ρ * (1 - b) / (1 - P.ρ * b)

-- The hold-up `h = σ (Δ - a)`: the seller's share of the gains from renegotiating `A` into `A′`.
def holdUp : ℝ := P.σ * (P.Δ - P.a)

-- The buyer's expected payoff from the intensity `b` when `A` is priced at `p`: the cognition
-- cost, then, if he learns `A′` (probability `ρ b`), the best of disclosing it (the share `β` of
-- the gains from trade `v - c`), concealing it and contracting on `A` (`v - a - h - p` after the
-- renegotiation) and not trading (`0`), and if he learns nothing (probability `1 - ρ b`), the
-- better of contracting on `A` (`v - p - ρ̂(b) (a + h)` in expectation) and not trading.
noncomputable def payoff (T : ℝ → ℝ) (p b : ℝ) : ℝ :=
  -T b + P.ρ * b * max (P.β * (P.v - P.c)) (max (P.v - P.a - P.holdUp - p) 0) +
    (1 - P.ρ * b) * max (P.v - p - P.posterior b * (P.a + P.holdUp)) 0

-- A pure-strategy equilibrium in which the buyer, when he learns nothing, contracts on `A`: the
-- buyer's intensity `b ∈ [0, 1)`; the price `p` of `A`, at which the seller's expected profit
-- `p - c + ρ̂(b) h`, with her expected hold-up rent, is the share `σ` of the expected gains from
-- trade `v - c - ρ̂(b) a`; contracting on `A` when unaware is worth at least `0` to the buyer; and
-- `b` maximizes the buyer's expected payoff over `[0, 1)` at the price `p`.
def IsEquilibrium (T : ℝ → ℝ) (b p : ℝ) : Prop :=
  b ∈ Ico (0 : ℝ) 1 ∧
    p - P.c + P.posterior b * P.holdUp = P.σ * (P.v - P.c - P.posterior b * P.a) ∧
    0 ≤ P.v - p - P.posterior b * (P.a + P.holdUp) ∧
    ∀ b' ∈ Ico (0 : ℝ) 1, P.payoff T p b' ≤ P.payoff T p b

end Params

-- A cognition cost `T` on the intensities `[0, 1)`, with the derivatives `T'` and `T''` there:
-- `T(0) = 0`, `T'(0) = 0`, `T(b) → +∞` as `b → 1`, and
-- `T''(b) > ρ² (1 - ρ) σ Δ / (1 - ρ b)²` on `[0, 1)`.
structure IsCognitionCost (P : Params) (T T' T'' : ℝ → ℝ) : Prop where
  hasDerivAt : ∀ b ∈ Ico (0 : ℝ) 1, HasDerivAt T (T' b) b
  hasDerivAt_deriv : ∀ b ∈ Ico (0 : ℝ) 1, HasDerivAt T' (T'' b) b
  zero : T 0 = 0
  deriv_zero : T' 0 = 0
  tendsto_atTop : Tendsto T (𝓝[<] 1) atTop
  lt_secondDeriv : ∀ b ∈ Ico (0 : ℝ) 1,
    P.ρ ^ 2 * (1 - P.ρ) * P.σ * P.Δ / (1 - P.ρ * b) ^ 2 < T'' b

namespace Params

variable {P : Params}

/-! ### Algebra of the model -/

private theorem one_sub_mul_pos {b : ℝ} (hb : b ∈ Ico (0 : ℝ) 1) : 0 < 1 - P.ρ * b := by
  have h := mul_le_mul_of_nonneg_left hb.2.le P.ρ_pos.le
  have := P.ρ_lt_one
  linarith

private theorem posterior_nonneg {b : ℝ} (hb : b ∈ Ico (0 : ℝ) 1) : 0 ≤ P.posterior b :=
  div_nonneg (mul_nonneg P.ρ_pos.le (by linarith [hb.2])) (one_sub_mul_pos (P := P) hb).le

private theorem posterior_le {b : ℝ} (hb : b ∈ Ico (0 : ℝ) 1) : P.posterior b ≤ P.ρ := by
  unfold posterior
  rw [div_le_iff₀ (one_sub_mul_pos (P := P) hb)]
  have := mul_nonneg (mul_nonneg P.ρ_pos.le hb.1) (sub_nonneg.2 P.ρ_lt_one.le)
  nlinarith

private theorem mul_posterior {b : ℝ} (hb : b ∈ Ico (0 : ℝ) 1) :
    (1 - P.ρ * b) * P.posterior b = P.ρ * (1 - b) := by
  unfold posterior
  field_simp [(one_sub_mul_pos (P := P) hb).ne']

private theorem one_sub_posterior {b : ℝ} (hb : b ∈ Ico (0 : ℝ) 1) :
    1 - P.posterior b = (1 - P.ρ) / (1 - P.ρ * b) := by
  unfold posterior
  field_simp [(one_sub_mul_pos (P := P) hb).ne']
  ring

private theorem β_eq : P.β = 1 - P.σ := by linarith [P.β_add_σ]

-- The price condition of an equilibrium, solved for the price.
private theorem price_iff (b p : ℝ) :
    p - P.c + P.posterior b * P.holdUp = P.σ * (P.v - P.c - P.posterior b * P.a) ↔
      p = P.c + P.σ * (P.v - P.c - P.posterior b * P.Δ) := by
  unfold holdUp
  constructor <;> intro h <;> linear_combination h

-- At the price of an equilibrium with intensity `b`, contracting on `A` when unaware gives the
-- buyer the share `β` of the expected gains from trade.
private theorem trade_share (b : ℝ) :
    P.v - (P.c + P.σ * (P.v - P.c - P.posterior b * P.Δ)) - P.posterior b * (P.a + P.holdUp) =
      P.β * (P.v - P.c - P.posterior b * P.a) := by
  unfold holdUp
  rw [β_eq]
  ring

-- At that price, disclosing `A′` beats concealing it.
private theorem conceal_le {b : ℝ} (hb : b ∈ Ico (0 : ℝ) 1) :
    P.v - P.a - P.holdUp - (P.c + P.σ * (P.v - P.c - P.posterior b * P.Δ)) ≤
      P.β * (P.v - P.c) := by
  unfold holdUp
  have h1 := posterior_le (P := P) hb
  have h2 : 0 ≤ P.σ * P.Δ * (1 - P.posterior b) :=
    mul_nonneg (mul_nonneg P.σ_pos.le P.Δ_pos.le) (by linarith [P.ρ_lt_one])
  have h3 := mul_nonneg P.β_nonneg P.a_nonneg
  rw [β_eq] at h3 ⊢
  nlinarith

private theorem v_sub_c_pos : 0 < P.v - P.c := by
  have := mul_nonneg P.ρ_pos.le P.a_nonneg
  linarith [P.gains_pos]

-- `ρ (β a + σ Δ (1 - ρ)) > 0`.
private theorem key_pos : 0 < P.ρ * P.a + P.ρ * (P.holdUp - P.ρ * P.σ * P.Δ) := by
  unfold holdUp
  have h : 0 < P.β * P.a + P.σ * P.Δ * (1 - P.ρ) :=
    add_pos_of_nonneg_of_pos (mul_nonneg P.β_nonneg P.a_nonneg)
      (mul_pos (mul_pos P.σ_pos P.Δ_pos) (sub_pos.2 P.ρ_lt_one))
  have h' := mul_pos P.ρ_pos h
  rw [β_eq] at h'
  linarith

/-! ### The buyer's payoffs -/

-- The buyer's payoff when he contracts on `A` whenever he learns nothing and discloses `A′`.
private noncomputable def tradePayoff (P : Params) (T : ℝ → ℝ) (p b : ℝ) : ℝ :=
  -T b + P.ρ * b * (P.β * (P.v - P.c)) +
    ((1 - P.ρ * b) * (P.v - p) - P.ρ * (1 - b) * (P.a + P.holdUp))

-- The buyer's payoff when he does not trade when unaware and discloses `A′`.
private noncomputable def noTradePayoff (P : Params) (T : ℝ → ℝ) (b : ℝ) : ℝ :=
  -T b + P.ρ * b * (P.β * (P.v - P.c))

-- At the price of an equilibrium with intensity `bs`, the buyer's payoff is the larger of the two.
private theorem payoff_eq (T : ℝ → ℝ) {bs b : ℝ} (hbs : bs ∈ Ico (0 : ℝ) 1)
    (hb : b ∈ Ico (0 : ℝ) 1) :
    P.payoff T (P.c + P.σ * (P.v - P.c - P.posterior bs * P.Δ)) b =
      max (tradePayoff P T (P.c + P.σ * (P.v - P.c - P.posterior bs * P.Δ)) b)
        (noTradePayoff P T b) := by
  set p := P.c + P.σ * (P.v - P.c - P.posterior bs * P.Δ) with hp
  have h0 : 0 ≤ P.β * (P.v - P.c) := mul_nonneg P.β_nonneg v_sub_c_pos.le
  have h1 : max (P.β * (P.v - P.c)) (max (P.v - P.a - P.holdUp - p) 0) = P.β * (P.v - P.c) :=
    max_eq_left (max_le (conceal_le (P := P) hbs) h0)
  have h2 : (1 - P.ρ * b) * max (P.v - p - P.posterior b * (P.a + P.holdUp)) 0 =
      max ((1 - P.ρ * b) * (P.v - p) - P.ρ * (1 - b) * (P.a + P.holdUp)) 0 := by
    rw [mul_max_of_nonneg _ _ (one_sub_mul_pos (P := P) hb).le, mul_zero, mul_sub, ← mul_assoc,
      mul_posterior (P := P) hb]
  unfold payoff tradePayoff noTradePayoff
  rw [h1, h2, ← max_add_add_left, add_zero]

-- The trade payoff exceeds the no-trade payoff when contracting on `A` is worth at least `0`.
private theorem noTrade_le_trade (T : ℝ → ℝ) {p b : ℝ} (hb : b ∈ Ico (0 : ℝ) 1)
    (h : 0 ≤ P.v - p - P.posterior b * (P.a + P.holdUp)) :
    noTradePayoff P T b ≤ tradePayoff P T p b := by
  have e : (1 - P.ρ * b) * (P.v - p - P.posterior b * (P.a + P.holdUp)) =
      (1 - P.ρ * b) * (P.v - p) - P.ρ * (1 - b) * (P.a + P.holdUp) := by
    rw [mul_sub, ← mul_assoc, mul_posterior (P := P) hb]
  have := mul_nonneg (one_sub_mul_pos (P := P) hb).le h
  unfold tradePayoff noTradePayoff
  linarith

-- The trade payoff at the equilibrium price and intensity.
private theorem tradePayoff_self (T : ℝ → ℝ) {b : ℝ} (hb : b ∈ Ico (0 : ℝ) 1) :
    tradePayoff P T (P.c + P.σ * (P.v - P.c - P.posterior b * P.Δ)) b =
      P.β * (P.v - P.c - P.ρ * (1 - b) * P.a) - T b := by
  have e := trade_share (P := P) b
  have e2 : (1 - P.ρ * b) * (P.v - (P.c + P.σ * (P.v - P.c - P.posterior b * P.Δ)) -
      P.posterior b * (P.a + P.holdUp)) =
      (1 - P.ρ * b) * (P.v - (P.c + P.σ * (P.v - P.c - P.posterior b * P.Δ))) -
        P.ρ * (1 - b) * (P.a + P.holdUp) := by
    rw [mul_sub, ← mul_assoc, mul_posterior (P := P) hb]
  have e3 : (1 - P.ρ * b) * (P.β * (P.v - P.c - P.posterior b * P.a)) =
      P.β * ((1 - P.ρ * b) * (P.v - P.c) - P.ρ * (1 - b) * P.a) := by
    rw [mul_left_comm, mul_sub, ← mul_assoc (1 - P.ρ * b), mul_posterior (P := P) hb]
  rw [e] at e2
  unfold tradePayoff
  linear_combination -e2 + e3

/-! ### Calculus of the cost -/

variable {T T' T'' : ℝ → ℝ}

private theorem continuousOn_of_subset (hT : IsCognitionCost P T T' T'') {s : Set ℝ}
    (hs : s ⊆ Ico (0 : ℝ) 1) : ContinuousOn T s :=
  fun y hy => (hT.hasDerivAt y (hs hy)).continuousAt.continuousWithinAt

private theorem continuousOn_deriv_of_subset (hT : IsCognitionCost P T T' T'') {s : Set ℝ}
    (hs : s ⊆ Ico (0 : ℝ) 1) : ContinuousOn T' s :=
  fun y hy => (hT.hasDerivAt_deriv y (hs hy)).continuousAt.continuousWithinAt

private theorem secondDeriv_pos (hT : IsCognitionCost P T T' T'') {b : ℝ}
    (hb : b ∈ Ico (0 : ℝ) 1) : 0 < T'' b :=
  lt_of_le_of_lt (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
    (sub_nonneg.2 P.ρ_lt_one.le)) P.σ_pos.le) P.Δ_pos.le) (sq_nonneg _)) (hT.lt_secondDeriv b hb)

-- `T'` is strictly increasing on `[0, 1)`.
private theorem deriv_strictMonoOn (hT : IsCognitionCost P T T' T'') :
    StrictMonoOn T' (Ico (0 : ℝ) 1) :=
  strictMonoOn_of_deriv_pos (convex_Ico 0 1) (continuousOn_deriv_of_subset hT subset_rfl)
    fun y hy => by
      rw [interior_Ico] at hy
      rw [(hT.hasDerivAt_deriv y (Ioo_subset_Ico_self hy)).deriv]
      exact secondDeriv_pos hT (Ioo_subset_Ico_self hy)

-- The strict support line: `T b > T x + T'(x) (b - x)` for `b ≠ x` in `[0, 1)`.
private theorem support_lt (hT : IsCognitionCost P T T' T'') {x b : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hb : b ∈ Ico (0 : ℝ) 1) (hne : b ≠ x) : T x + T' x * (b - x) < T b := by
  have hmono := deriv_strictMonoOn hT
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : Icc b x ⊆ Ico (0 : ℝ) 1 := fun y hy => ⟨hb.1.trans hy.1, hy.2.trans_lt hx.2⟩
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope T T' hlt (continuousOn_of_subset hT hsub)
      fun y hy => hT.hasDerivAt y (hsub (Ioo_subset_Icc_self hy))
    have hξx : T' ξ < T' x := hmono (hsub (Ioo_subset_Icc_self hξ)) hx hξ.2
    rw [eq_div_iff (sub_ne_zero.2 hlt.ne')] at hξeq
    nlinarith [mul_lt_mul_of_pos_right hξx (sub_pos.2 hlt)]
  · have hsub : Icc x b ⊆ Ico (0 : ℝ) 1 := fun y hy => ⟨hx.1.trans hy.1, hy.2.trans_lt hb.2⟩
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope T T' hgt (continuousOn_of_subset hT hsub)
      fun y hy => hT.hasDerivAt y (hsub (Ioo_subset_Icc_self hy))
    have hxξ : T' x < T' ξ := hmono hx (hsub (Ioo_subset_Icc_self hξ)) hξ.1
    rw [eq_div_iff (sub_ne_zero.2 hgt.ne')] at hξeq
    nlinarith [mul_lt_mul_of_pos_right hxξ (sub_pos.2 hgt)]

-- `T'` is unbounded on `[0, 1)`: otherwise `T` would stay bounded.
private theorem exists_lt_deriv (hT : IsCognitionCost P T T' T'') (M : ℝ) :
    ∃ b ∈ Ico (0 : ℝ) 1, M < T' b := by
  by_contra hcon
  push Not at hcon
  have hbound : ∀ b ∈ Ico (0 : ℝ) 1, T b ≤ max M 0 := by
    intro b hb
    rcases eq_or_lt_of_le hb.1 with h0 | hpos
    · rw [← h0, hT.zero]
      exact le_max_right _ _
    · have hsub : Icc 0 b ⊆ Ico (0 : ℝ) 1 := fun y hy => ⟨hy.1, hy.2.trans_lt hb.2⟩
      obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope T T' hpos (continuousOn_of_subset hT hsub)
        fun y hy => hT.hasDerivAt y (hsub (Ioo_subset_Icc_self hy))
      rw [hT.zero, sub_zero, sub_zero, eq_div_iff hpos.ne'] at hξeq
      have hξM := hcon ξ (hsub (Ioo_subset_Icc_self hξ))
      have h1 := mul_le_mul_of_nonneg_right hξM hpos.le
      have h2 := mul_le_mul_of_nonneg_right (le_max_left M 0) hpos.le
      have h3 := mul_le_mul_of_nonneg_left hb.2.le (le_max_right M 0)
      linarith
  obtain ⟨b, hb1, hb2⟩ := ((hT.tendsto_atTop.eventually_gt_atTop (max M 0)).and
    (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  exact absurd (hbound b (Ioo_subset_Ico_self hb2)) (not_le.2 hb1)

/-! ### The first-order condition -/

-- The right-hand side `ρ a + ρ (h - ρ (1 - b) / (1 - ρ b) σ Δ)` of the first-order condition.
private noncomputable def rhs (P : Params) (b : ℝ) : ℝ :=
  P.ρ * P.a + P.ρ * (P.holdUp - P.ρ * (1 - b) / (1 - P.ρ * b) * P.σ * P.Δ)

private theorem hasDerivAt_rhs {b : ℝ} (hb : b ∈ Ico (0 : ℝ) 1) :
    HasDerivAt (rhs P) (P.ρ ^ 2 * (1 - P.ρ) * P.σ * P.Δ / (1 - P.ρ * b) ^ 2) b := by
  have hd : 1 - P.ρ * b ≠ 0 := (one_sub_mul_pos (P := P) hb).ne'
  have h1 : HasDerivAt (fun y => P.ρ * (1 - y)) (P.ρ * (-1)) b :=
    ((hasDerivAt_id' b).const_sub 1).const_mul P.ρ
  have h2 : HasDerivAt (fun y => 1 - P.ρ * y) (-(P.ρ * 1)) b :=
    ((hasDerivAt_id' b).const_mul P.ρ).const_sub 1
  have h4 := ((((h1.div h2 hd).mul_const P.σ).mul_const P.Δ).const_sub P.holdUp).const_mul
    P.ρ |>.const_add (P.ρ * P.a)
  convert h4 using 1
  · funext y
    simp only [rhs, Pi.div_apply]
  · field_simp
    ring

-- `T' - rhs` is strictly increasing on `[0, 1)`, by the bound on `T''`.
private theorem gap_strictMonoOn (hT : IsCognitionCost P T T' T'') :
    StrictMonoOn (fun b => T' b - rhs P b) (Ico (0 : ℝ) 1) :=
  strictMonoOn_of_deriv_pos (convex_Ico 0 1)
    (fun y hy =>
      ((hT.hasDerivAt_deriv y hy).sub (hasDerivAt_rhs hy)).continuousAt.continuousWithinAt)
    fun y hy => by
      rw [interior_Ico] at hy
      have hy' := Ioo_subset_Ico_self hy
      have hd : HasDerivAt (fun b => T' b - rhs P b)
          (T'' y - P.ρ ^ 2 * (1 - P.ρ) * P.σ * P.Δ / (1 - P.ρ * y) ^ 2) y :=
        (hT.hasDerivAt_deriv y hy').sub (hasDerivAt_rhs hy')
      rw [hd.deriv]
      linarith [hT.lt_secondDeriv y hy']

private theorem rhs_le {b : ℝ} (hb : b ∈ Ico (0 : ℝ) 1) :
    rhs P b ≤ P.ρ * P.a + P.ρ * P.holdUp := by
  have h := mul_nonneg (mul_nonneg (posterior_nonneg (P := P) hb) P.σ_pos.le) P.Δ_pos.le
  have h' := mul_nonneg P.ρ_pos.le h
  unfold rhs
  unfold posterior at h'
  linarith

private theorem rhs_pos {b : ℝ} (hb : b ∈ Ico (0 : ℝ) 1) : 0 < rhs P b := by
  have h1 := posterior_le (P := P) hb
  have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (mul_nonneg P.ρ_pos.le P.σ_pos.le)
    P.Δ_pos.le)
  have h3 := key_pos (P := P)
  unfold rhs
  unfold posterior at h2
  nlinarith

-- The first-order condition has a solution in `(0, 1)`.
private theorem exists_root (hT : IsCognitionCost P T T' T'') :
    ∃ b ∈ Ioo (0 : ℝ) 1, T' b = rhs P b := by
  have hg0 : T' 0 - rhs P 0 < 0 := by
    have h := key_pos (P := P)
    rw [hT.deriv_zero]
    unfold rhs
    simp only [mul_zero, sub_zero, div_one, mul_one]
    linarith
  obtain ⟨b₁, hb₁, hlt⟩ := exists_lt_deriv hT (P.ρ * P.a + P.ρ * P.holdUp)
  have hg1 : 0 < T' b₁ - rhs P b₁ := by linarith [rhs_le (P := P) hb₁]
  have hb₁pos : 0 < b₁ := by
    rcases eq_or_lt_of_le hb₁.1 with h | h
    · rw [← h] at hg1
      linarith
    · exact h
  have hsub : Icc 0 b₁ ⊆ Ico (0 : ℝ) 1 := fun y hy => ⟨hy.1, hy.2.trans_lt hb₁.2⟩
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc hb₁pos.le
    (fun y hy => ((hT.hasDerivAt_deriv y (hsub hy)).sub
      (hasDerivAt_rhs (hsub hy))).continuousAt.continuousWithinAt) ⟨hg0.le, hg1.le⟩
  have hgx' : T' x - rhs P x = 0 := hgx
  have hx0 : 0 < x := lt_of_le_of_ne hx.1 fun h => by rw [← h] at hgx'; linarith
  exact ⟨x, ⟨hx0, hx.2.trans_lt hb₁.2⟩, by linarith⟩

-- The efficient intensity exists.
private theorem exists_efficient (hT : IsCognitionCost P T T' T'') :
    ∃ b ∈ Ico (0 : ℝ) 1, T' b = P.ρ * P.a := by
  obtain ⟨b₁, hb₁, hlt⟩ := exists_lt_deriv hT (P.ρ * P.a)
  have h0 : T' 0 ≤ P.ρ * P.a := by
    rw [hT.deriv_zero]
    exact mul_nonneg P.ρ_pos.le P.a_nonneg
  have hsub : Icc 0 b₁ ⊆ Ico (0 : ℝ) 1 := fun y hy => ⟨hy.1, hy.2.trans_lt hb₁.2⟩
  obtain ⟨x, hx, hxeq⟩ := intermediate_value_Icc hb₁.1 (continuousOn_deriv_of_subset hT hsub)
    ⟨h0, hlt.le⟩
  exact ⟨x, hsub hx, hxeq⟩

-- The no-trade payoff has a maximizer on `[0, 1)`: it tends to `-∞` as `b → 1`.
private theorem exists_isMaxOn_noTrade (hT : IsCognitionCost P T T' T'') :
    ∃ b' ∈ Ico (0 : ℝ) 1,
      IsMaxOn (fun b => -T b + P.ρ * b * P.β * (P.v - P.c)) (Ico (0 : ℝ) 1) b' := by
  set C := P.ρ * P.β * (P.v - P.c) with hC
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg P.ρ_pos.le P.β_nonneg) v_sub_c_pos.le
  obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1
    (hT.tendsto_atTop.eventually_gt_atTop C)
  have hl1 : max l 0 < 1 := max_lt hl (by norm_num)
  have hIcc : Icc 0 (max l 0) ⊆ Ico (0 : ℝ) 1 := fun y hy => ⟨hy.1, hy.2.trans_lt hl1⟩
  have hcont : ContinuousOn (fun b => -T b + P.ρ * b * P.β * (P.v - P.c)) (Icc 0 (max l 0)) :=
    (continuousOn_of_subset hT hIcc).neg.add (by fun_prop)
  obtain ⟨b', hb', hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (le_max_right l 0))
    hcont
  refine ⟨b', hIcc hb', isMaxOn_iff.2 fun b hb => ?_⟩
  rw [isMaxOn_iff] at hmax
  by_cases hbl : b ≤ max l 0
  · exact hmax b ⟨hb.1, hbl⟩
  · push Not at hbl
    have hTb : C < T b := hsub ⟨lt_of_le_of_lt (le_max_left l 0) hbl, hb.2⟩
    have hf0 : -T 0 + P.ρ * 0 * P.β * (P.v - P.c) ≤ -T b' + P.ρ * b' * P.β * (P.v - P.c) :=
      hmax 0 ⟨le_refl 0, le_max_right l 0⟩
    rw [hT.zero, mul_zero, zero_mul, zero_mul, neg_zero, zero_add] at hf0
    have : P.ρ * b * P.β * (P.v - P.c) ≤ C := by
      have := mul_le_mul_of_nonneg_right hb.2.le hC0
      rw [hC] at this ⊢
      nlinarith
    change -T b + P.ρ * b * P.β * (P.v - P.c) ≤ -T b' + P.ρ * b' * P.β * (P.v - P.c)
    linarith

/-! ### Equilibria -/

-- The slope of the trade payoff at the equilibrium price is the right-hand side.
private theorem slope_eq (b : ℝ) :
    P.ρ * (P.β * (P.v - P.c)) - P.ρ * (P.v - (P.c + P.σ * (P.v - P.c - P.posterior b * P.Δ))) +
      P.ρ * (P.a + P.holdUp) = rhs P b := by
  unfold rhs posterior
  rw [β_eq]
  ring

-- With the slope `K = T'(x)`, the trade payoff has its strict maximum on `[0, 1)` at `x`.
private theorem tradePayoff_lt (hT : IsCognitionCost P T T' T'') {p x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1)
    (hK : T' x = P.ρ * (P.β * (P.v - P.c)) - P.ρ * (P.v - p) + P.ρ * (P.a + P.holdUp))
    {b : ℝ} (hb : b ∈ Ico (0 : ℝ) 1) (hne : b ≠ x) :
    tradePayoff P T p b < tradePayoff P T p x := by
  have h := support_lt hT hx hb hne
  unfold tradePayoff
  rw [hK] at h
  nlinarith

private theorem tradePayoff_le (hT : IsCognitionCost P T T' T'') {p x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1)
    (hK : T' x = P.ρ * (P.β * (P.v - P.c)) - P.ρ * (P.v - p) + P.ρ * (P.a + P.holdUp))
    {b : ℝ} (hb : b ∈ Ico (0 : ℝ) 1) : tradePayoff P T p b ≤ tradePayoff P T p x := by
  rcases eq_or_ne b x with rfl | hne
  · exact le_rfl
  · exact (tradePayoff_lt hT hx hK hb hne).le

-- Every equilibrium has the price of the source, an interior intensity, and the first-order
-- condition.
private theorem of_isEquilibrium (hT : IsCognitionCost P T T' T'') {b p : ℝ}
    (h : P.IsEquilibrium T b p) :
    p = P.c + P.σ * (P.v - P.c - P.posterior b * P.Δ) ∧ b ∈ Ioo (0 : ℝ) 1 ∧
      T' b = rhs P b := by
  obtain ⟨hb, hprice, htrade, hmax⟩ := h
  have hp := (price_iff b p).1 hprice
  refine ⟨hp, ?_⟩
  subst hp
  set K := P.ρ * (P.β * (P.v - P.c)) -
    P.ρ * (P.v - (P.c + P.σ * (P.v - P.c - P.posterior b * P.Δ))) + P.ρ * (P.a + P.holdUp)
    with hKdef
  have hKr : K = rhs P b := slope_eq b
  have hKpos : 0 < K := hKr ▸ rhs_pos hb
  obtain ⟨b₁, hb₁, hlt⟩ := exists_lt_deriv hT K
  have hsub : Icc 0 b₁ ⊆ Ico (0 : ℝ) 1 := fun y hy => ⟨hy.1, hy.2.trans_lt hb₁.2⟩
  obtain ⟨x, hx₀, hxeq⟩ := intermediate_value_Icc hb₁.1 (continuousOn_deriv_of_subset hT hsub)
    ⟨by rw [hT.deriv_zero]; exact hKpos.le, hlt.le⟩
  have hx : x ∈ Ioo (0 : ℝ) b₁ := ⟨lt_of_le_of_ne hx₀.1 fun h => by
      rw [← h, hT.deriv_zero] at hxeq; linarith,
    lt_of_le_of_ne hx₀.2 fun h => by rw [h] at hxeq; linarith⟩
  have hx' : x ∈ Ico (0 : ℝ) 1 := ⟨hx.1.le, hx.2.trans hb₁.2⟩
  have htb : ∀ b' ∈ Ico (0 : ℝ) 1, tradePayoff P T (P.c + P.σ * (P.v - P.c -
      P.posterior b * P.Δ)) b' ≤ tradePayoff P T (P.c + P.σ * (P.v - P.c -
        P.posterior b * P.Δ)) b := by
    intro b' hb'
    calc _ ≤ P.payoff T (P.c + P.σ * (P.v - P.c - P.posterior b * P.Δ)) b' := by
          rw [payoff_eq T hb hb']
          exact le_max_left _ _
      _ ≤ P.payoff T (P.c + P.σ * (P.v - P.c - P.posterior b * P.Δ)) b := hmax b' hb'
      _ = _ := by
          rw [payoff_eq T hb hb]
          exact max_eq_left (noTrade_le_trade T hb htrade)
  have hbx : b = x := by
    by_contra hne
    exact absurd (htb x hx') (not_le.2 (tradePayoff_lt hT hx' hxeq hb hne))
  subst hbx
  exact ⟨⟨hx.1, hx.2.trans hb₁.2⟩, by rw [hxeq, hKr]⟩

-- The intensity solving the first-order condition, at the price of the source, is an
-- equilibrium as soon as no deviation to not trading when unaware pays.
private theorem isEquilibrium_of (hT : IsCognitionCost P T T' T'') {b : ℝ}
    (hb : b ∈ Ioo (0 : ℝ) 1) (hfoc : T' b = rhs P b)
    (hN : ∀ b' ∈ Ico (0 : ℝ) 1, noTradePayoff P T b' ≤
      P.β * (P.v - P.c - P.ρ * (1 - b) * P.a) - T b) :
    P.IsEquilibrium T b (P.c + P.σ * (P.v - P.c - P.posterior b * P.Δ)) := by
  have hb' := Ioo_subset_Ico_self hb
  have htrade : 0 ≤ P.v - (P.c + P.σ * (P.v - P.c - P.posterior b * P.Δ)) -
      P.posterior b * (P.a + P.holdUp) := by
    rw [trade_share]
    have h1 := posterior_le (P := P) hb'
    have h2 := mul_le_mul_of_nonneg_right h1 P.a_nonneg
    exact mul_nonneg P.β_nonneg (by linarith [P.gains_pos])
  refine ⟨hb', (price_iff b _).2 rfl, htrade, fun b'' hb'' => ?_⟩
  rw [payoff_eq T hb' hb'', payoff_eq T hb' hb']
  refine le_trans (max_le ?_ ?_) (le_max_left _ _)
  · exact tradePayoff_le hT hb' (hfoc.trans (slope_eq b).symm) hb''
  · rw [tradePayoff_self T hb']
    exact hN b'' hb''

end Params

open Params in
/-- **Costly cognition with positive seller bargaining power.**
A buyer and a seller contract on a good.
A common-knowledge design $A$ costs the seller $c$ to produce; with probability $1 - \rho$ it is
appropriate and gives the buyer utility $v$. With probability $\rho \in (0, 1)$ another design
$A'$ gives utility $v$ while $A$ gives only $v - \Delta$, with $\Delta > 0$; converting a delivered
$A$ into $A'$ costs the seller $a \in [0, \Delta)$, while specifying $A'$ at the contracting stage
costs only $c$; and $v - c - \rho a > 0$. The contract and its renegotiation follow the
generalized Nash bargaining solution with bargaining powers $\beta \ge 0$ of the buyer and
$\sigma > 0$ of the seller, $\beta + \sigma = 1$. Only the buyer thinks ahead: he chooses an
unobserved intensity $b \in [0, 1)$ at cost $T(b)$ and, if $A'$ is the appropriate design, learns
$A'$ with probability $b$. Here $T$ has derivatives $T'$ and $T''$ on $[0, 1)$,
$T(0) = T'(0) = 0$, $T(b) \to +\infty$ as $b \to 1$, and
$T''(b) > \rho^2 (1 - \rho) \sigma \Delta / (1 - \rho b)^2$ for all $b \in [0, 1)$. Write
$\hat\rho(b) = \rho (1 - b) / (1 - \rho b)$ and $h = \sigma (\Delta - a)$.

Consider a pure-strategy equilibrium in which the buyer, when he learns nothing, contracts on
$A$: an intensity $b^* \in [0, 1)$ and a price $p$ of $A$ such that the seller's expected profit
$p - c + \hat\rho(b^*) h$ is the share $\sigma$ of the expected gains from trade
$v - c - \hat\rho(b^*) a$, contracting on $A$ when unaware is worth at least $0$ to the buyer,
and $b^*$ maximizes over $[0, 1)$ the buyer's expected payoff at the price $p$. That payoff is
$-T(b)$, plus, with probability $\rho b$, the best of disclosing $A'$ (the share $\beta$ of
$v - c$), concealing it ($v - a - h - p$ after the renegotiation) and not trading ($0$), plus,
with probability $1 - \rho b$, the better of contracting on $A$ ($v - p - \hat\rho(b) (a + h)$ in
expectation) and not trading ($0$). Then:

1. in every such equilibrium $p = c + \sigma (v - c - \hat\rho(b^*) \Delta)$ and $b^* \in (0, 1)$,
   and $b^*$ is the unique solution in $(0, 1)$ of
   $T'(b) = \rho a + \rho \left[h - \frac{\rho (1 - b)}{1 - \rho b} \sigma \Delta\right]$;
2. this equation has a solution $b^*$ in $(0, 1)$, the function
   $b \mapsto -T(b) + \rho b \beta (v - c)$ has a maximizer $b'$ on $[0, 1)$, and for all such
   $b^*$ and $b'$, an equilibrium exists if and only if
   $\beta (v - c - \rho (1 - b^*) a) - T(b^*) \ge \rho b' \beta (v - c) - T(b')$;
3. exactly one $\hat b \in [0, 1)$ has $T'(\hat b) = \rho a$, and in every equilibrium
   $b^* > \hat b$ if and only if $\frac{1 - \rho}{1 - \rho b^*} \Delta > a$; if $a = 0$, then
   $\hat b = 0 < b^*$.

The intensities range over $[0, 1)$, on which $T$ is finite, and $T(1) = +\infty$ is stated as
$T(b) \to +\infty$ as $b \to 1$. The condition $\sigma > 0$ is added here; the source assumes it
implicitly.

Source's version: Tirole states 1 as the price (1) and the first-order conditions (3) and (4) of
the buyer's problem (2), which assumes that the buyer trades when he learns nothing, and shows
that (4) has a unique solution, which lies in $(0, 1)$, from Assumption 1, $T_B(0) = 0$ and
$T_B(1) = +\infty$. He states 2 as condition (5), against the deviation to not trading when unaware,
and 3 as condition (6), including the case $a = 0$. He takes $T_B$ smooth, increasing and convex on
$[0, 1]$, and Assumption 1 for all $b \in [0, 1]$. The maximizer $b'$, an argmax in the source, is
shown to exist here.

Source: J. Tirole, "Cognition and incomplete contracts", American Economic Review 99(1) (2009),
265–294 (not read); numbering of the author's manuscript of March 25, 2008, marked "Forthcoming,
American Economic Review" (the version read): Section II, Assumption 1, and Section II.A(a),
(1)–(6) and footnote 12. -/
theorem cognition_holdUp (P : Params) {T T' T'' : ℝ → ℝ} (hT : IsCognitionCost P T T' T'') :
    (∀ b p, P.IsEquilibrium T b p →
      p = P.c + P.σ * (P.v - P.c - P.posterior b * P.Δ) ∧ b ∈ Ioo (0 : ℝ) 1 ∧
        T' b = P.ρ * P.a + P.ρ * (P.holdUp - P.ρ * (1 - b) / (1 - P.ρ * b) * P.σ * P.Δ) ∧
        ∀ b' ∈ Ioo (0 : ℝ) 1,
          T' b' = P.ρ * P.a + P.ρ * (P.holdUp - P.ρ * (1 - b') / (1 - P.ρ * b') * P.σ * P.Δ) →
            b' = b) ∧
    (∃ b ∈ Ioo (0 : ℝ) 1,
      T' b = P.ρ * P.a + P.ρ * (P.holdUp - P.ρ * (1 - b) / (1 - P.ρ * b) * P.σ * P.Δ)) ∧
    (∃ b' ∈ Ico (0 : ℝ) 1,
      IsMaxOn (fun b => -T b + P.ρ * b * P.β * (P.v - P.c)) (Ico (0 : ℝ) 1) b') ∧
    (∀ b ∈ Ioo (0 : ℝ) 1,
      T' b = P.ρ * P.a + P.ρ * (P.holdUp - P.ρ * (1 - b) / (1 - P.ρ * b) * P.σ * P.Δ) →
      ∀ b' ∈ Ico (0 : ℝ) 1,
        IsMaxOn (fun b => -T b + P.ρ * b * P.β * (P.v - P.c)) (Ico (0 : ℝ) 1) b' →
        ((∃ b₀ p, P.IsEquilibrium T b₀ p) ↔
          P.ρ * b' * P.β * (P.v - P.c) - T b' ≤ P.β * (P.v - P.c - P.ρ * (1 - b) * P.a) - T b))
      ∧
    (∃! bh, bh ∈ Ico (0 : ℝ) 1 ∧ T' bh = P.ρ * P.a) ∧
    (∀ bh ∈ Ico (0 : ℝ) 1, T' bh = P.ρ * P.a → ∀ b p, P.IsEquilibrium T b p →
      (bh < b ↔ P.a < (1 - P.ρ) / (1 - P.ρ * b) * P.Δ)) ∧
    (P.a = 0 → ∀ bh ∈ Ico (0 : ℝ) 1, T' bh = P.ρ * P.a →
      bh = 0 ∧ ∀ b p, P.IsEquilibrium T b p → bh < b) := by
  have hmono := gap_strictMonoOn hT
  have hT'mono := deriv_strictMonoOn hT
  have huniq : ∀ x ∈ Ioo (0 : ℝ) 1, T' x = rhs P x → ∀ y ∈ Ioo (0 : ℝ) 1, T' y = rhs P y →
      y = x := fun x hx hxe y hy hye =>
    hmono.injOn (Ioo_subset_Ico_self hy) (Ioo_subset_Ico_self hx)
      (show T' y - rhs P y = T' x - rhs P x by rw [hxe, hye, sub_self, sub_self])
  refine ⟨fun b p h => ?_, exists_root hT, exists_isMaxOn_noTrade hT,
    fun b hb hfoc b' hb' hmax' => ?_, ?_, fun bh hbh hbhe b p h => ?_, fun ha bh hbh hbhe => ?_⟩
  · obtain ⟨hp, hb, hfoc⟩ := of_isEquilibrium hT h
    exact ⟨hp, hb, hfoc, fun b' hb' hfoc' => huniq b hb hfoc b' hb' hfoc'⟩
  · have hbIco := Ioo_subset_Ico_self hb
    rw [isMaxOn_iff] at hmax'
    constructor
    · rintro ⟨b₀, p₀, h₀⟩
      have h₀' := h₀
      obtain ⟨hp₀, hb₀, hfoc₀⟩ := of_isEquilibrium hT h₀
      obtain rfl : b₀ = b := huniq b hb hfoc b₀ hb₀ hfoc₀
      subst hp₀
      have h1 : noTradePayoff P T b' ≤ P.payoff T (P.c + P.σ * (P.v - P.c -
          P.posterior b₀ * P.Δ)) b' := by
        rw [payoff_eq T hbIco hb']
        exact le_max_right _ _
      have h2 := h₀'.2.2.2 b' hb'
      have h3 : P.payoff T (P.c + P.σ * (P.v - P.c - P.posterior b₀ * P.Δ)) b₀ =
          P.β * (P.v - P.c - P.ρ * (1 - b₀) * P.a) - T b₀ := by
        rw [payoff_eq T hbIco hbIco, max_eq_left (noTrade_le_trade T hbIco h₀'.2.2.1),
          tradePayoff_self T hbIco]
      unfold noTradePayoff at h1
      linarith
    · intro h5
      refine ⟨b, _, isEquilibrium_of hT hb hfoc fun b'' hb'' => ?_⟩
      have : -T b'' + P.ρ * b'' * P.β * (P.v - P.c) ≤ -T b' + P.ρ * b' * P.β * (P.v - P.c) :=
        hmax' b'' hb''
      unfold noTradePayoff
      linarith
  · obtain ⟨bh, hbh, hbhe⟩ := exists_efficient hT
    exact ⟨bh, ⟨hbh, hbhe⟩, fun y hy => hT'mono.injOn hy.1 hbh (hy.2.trans hbhe.symm)⟩
  · obtain ⟨-, hb, hfoc⟩ := of_isEquilibrium hT h
    have hbIco := Ioo_subset_Ico_self hb
    rw [← hT'mono.lt_iff_lt hbh hbIco, hbhe, hfoc]
    have key : rhs P b - P.ρ * P.a =
        P.ρ * P.σ * ((1 - P.ρ) / (1 - P.ρ * b) * P.Δ - P.a) := by
      have h1 := one_sub_posterior (P := P) hbIco
      unfold rhs holdUp
      unfold posterior at h1
      rw [← h1]
      ring
    rw [← sub_pos, key, mul_pos_iff_of_pos_left (mul_pos P.ρ_pos P.σ_pos), sub_pos]
  · have hbh0 : bh = 0 := hT'mono.injOn hbh ⟨le_refl 0, by norm_num⟩
      (by rw [hbhe, hT.deriv_zero, ha, mul_zero])
    exact ⟨hbh0, fun b p h => hbh0 ▸ (of_isEquilibrium hT h).2.1.1⟩


end Domains.Economics.CognitionHoldUp
