/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.IteratedGameMeanDistribution
public import Domains.Biology.Ecology.ZeroDeterminantStrategyEqualizerScore
public import Domains.Biology.Ecology.ZeroDeterminantStrategyMarginals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.TFAE

/-!
# Memory-one partner strategies in the iterated prisoner's dilemma

In the repeated prisoner's dilemma with stage payoffs `T > R > P > S`, `2R > T + S` and
continuation probability `0 ≤ δ < 1`, player I's payoff is `π_I = v · g_I` and player II's is
`π_II = v · g_II`, where `v = discountedDist σ τ δ` is the discounted mean distribution of the
outcomes `CC, CD, DC, DD`, `g_I = (R, S, T, P)` (`payoffX`) and `g_II = (R, T, S, P)` (`payoffY`).
A partner strategy (`IsPartner`) is a nice strategy with which `π_I < R` forces `π_II < R`,
whatever the co-player does.

The theorem `memoryOne_partner_strategies` states and proves Lemma 1, the remarks after
Definition 3, Proposition 1 and Corollary 1 of Hilbe, Traulsen and Sigmund: the memory-one
identity, that partner strategies are Nash equilibria whose best replies give both players `R`,
the characterization of nice memory-one partner strategies by two test co-players and by the
inequalities `B₁ < 0`, `B₂ < 0`, and the conditions on `δ` for Grim, Tit-for-Tat and
win-stay lose-shift. Co-players may use arbitrary behaviour strategies (`Strategy`).

## References

* C. Hilbe, A. Traulsen and K. Sigmund, "Partners or rivals? Strategies for the iterated
  prisoner's dilemma", Games and Economic Behavior 92 (2015), 41–52, Lemmas 1–2, Definition 3,
  Proposition 1 and Corollary 1. https://doi.org/10.1016/j.geb.2015.05.005
-/

@[expose] public section

namespace Domains.Biology.Ecology.MemoryOnePartnerStrategies

open Filter Finset Matrix Topology
open WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted
open Domains.Biology.Ecology.IteratedGameMeanDistribution

/-- **Partner strategy in the iterated prisoner's dilemma.** For stage payoffs `R, S, T, P` and a
real `δ`, a strategy `σ` of player I is a partner strategy when it is nice and, for
every strategy `τ` of player II, `π_I < R` implies `π_II < R`. Here `π_I = v · g_I` and
`π_II = v · g_II`, with `v = discountedDist σ τ δ`, `g_I = (R, S, T, P)` (`payoffX`) and
`g_II = (R, T, S, P)` (`payoffY`).

Source: C. Hilbe, A. Traulsen and K. Sigmund, Games and Economic Behavior 92 (2015), 41–52,
Definition 3 (i). -/
def IsPartner (R S T P δ : ℝ) (σ : Strategy) : Prop :=
  IsNice σ ∧ ∀ τ : Strategy,
    discountedDist σ τ δ ⬝ᵥ payoffX R S T P < R → discountedDist σ τ δ ⬝ᵥ payoffY R S T P < R

section Payoffs

variable {R S T P δ : ℝ}

private theorem dotProduct_payoffX (v : Fin 4 → ℝ) :
    v ⬝ᵥ payoffX R S T P = v 0 * R + v 1 * S + v 2 * T + v 3 * P := by
  simp [dotProduct, Fin.sum_univ_four, payoffX]

private theorem dotProduct_payoffY (v : Fin 4 → ℝ) :
    v ⬝ᵥ payoffY R S T P = v 0 * R + v 1 * T + v 2 * S + v 3 * P := by
  simp [dotProduct, Fin.sum_univ_four, payoffY]

/- Exchanging the players exchanges their payoffs. -/
theorem payoffX_swap (σ τ : Strategy) :
    discountedDist τ σ δ ⬝ᵥ payoffX R S T P = discountedDist σ τ δ ⬝ᵥ payoffY R S T P := by
  have e0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
  have e3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
  simp only [dotProduct_payoffX, dotProduct_payoffY, discountedDist_swap σ τ, e0, e3,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

-- The mean distribution is a probability vector.
theorem dist_facts (σ τ : Strategy) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    (∀ o, 0 ≤ discountedDist σ τ δ o) ∧
      discountedDist σ τ δ 0 + discountedDist σ τ δ 1 + discountedDist σ τ δ 2 +
        discountedDist σ τ δ 3 = 1 := by
  refine ⟨discountedDist_nonneg σ τ hδ₀ hδ₁, ?_⟩
  have h := sum_discountedDist σ τ hδ₀ hδ₁
  simpa [Fin.sum_univ_four] using h

/- When both players are nice, both payoffs are `R`. -/
theorem payoffs_of_isNice {σ τ : Strategy} (hσ : IsNice σ) (hτ : IsNice τ) (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ < 1) :
    discountedDist σ τ δ ⬝ᵥ payoffX R S T P = R ∧ discountedDist σ τ δ ⬝ᵥ payoffY R S T P = R := by
  simp [dotProduct_payoffX, dotProduct_payoffY, discountedDist_of_isNice hσ hτ hδ₀ hδ₁]

/- With `P < R` and `T + S < 2R`, the total payoff `π_I + π_II` is less than `2R` when
`v_CC < 1` (Hilbe, Traulsen and Sigmund 2015, Lemma 2). -/
theorem payoff_add_lt (hRP : P < R) (h2R : T + S < 2 * R) (σ τ : Strategy) (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ < 1) (hv : discountedDist σ τ δ 0 < 1) :
    discountedDist σ τ δ ⬝ᵥ payoffX R S T P + discountedDist σ τ δ ⬝ᵥ payoffY R S T P < 2 * R := by
  obtain ⟨h₀, hs⟩ := dist_facts σ τ hδ₀ hδ₁
  rw [dotProduct_payoffX, dotProduct_payoffY]
  set v := discountedDist σ τ δ
  have e : v 0 * R + v 1 * S + v 2 * T + v 3 * P + (v 0 * R + v 1 * T + v 2 * S + v 3 * P) -
      2 * R = -((2 * R - (T + S)) * (v 1 + v 2) + 2 * (R - P) * v 3) := by
    linear_combination 2 * R * hs
  rw [← sub_neg, e, neg_neg_iff_pos]
  have h3 := h₀ 3
  rcases (add_nonneg (h₀ 1) (h₀ 2)).eq_or_lt with h12 | h12
  · have hv3 : 0 < v 3 := by linarith
    have := mul_pos (by linarith : (0 : ℝ) < 2 * (R - P)) hv3
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * R - (T + S)) (add_nonneg (h₀ 1) (h₀ 2))]
  · have := mul_pos (by linarith : (0 : ℝ) < 2 * R - (T + S)) h12
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (R - P)) h3]

/- With `P < R` and `T + S < 2R`, the total payoff `π_I + π_II` is at most `2R`. -/
theorem payoff_add_le (hRP : P < R) (h2R : T + S < 2 * R) (σ τ : Strategy) (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ < 1) :
    discountedDist σ τ δ ⬝ᵥ payoffX R S T P + discountedDist σ τ δ ⬝ᵥ payoffY R S T P ≤ 2 * R := by
  obtain ⟨h₀, hs⟩ := dist_facts σ τ hδ₀ hδ₁
  rcases (show discountedDist σ τ δ 0 ≤ 1 by linarith [h₀ 1, h₀ 2, h₀ 3]).lt_or_eq with h | h
  · exact (payoff_add_lt hRP h2R σ τ hδ₀ hδ₁ h).le
  · have h1 : discountedDist σ τ δ 1 = 0 := by linarith [h₀ 1, h₀ 2, h₀ 3]
    have h2 : discountedDist σ τ δ 2 = 0 := by linarith [h₀ 1, h₀ 2, h₀ 3]
    have h3 : discountedDist σ τ δ 3 = 0 := by linarith [h₀ 1, h₀ 2, h₀ 3]
    rw [dotProduct_payoffX, dotProduct_payoffY, h, h1, h2, h3]
    linarith

end Payoffs

/-! ### Partner strategies are Nash equilibria -/

section Partner

variable {R S T P δ : ℝ}

/- Against a partner strategy, no co-player earns more than `R`. -/
theorem payoffY_le_of_isPartner (hRP : P < R) (h2R : T + S < 2 * R) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    {σ : Strategy} (hσ : IsPartner R S T P δ σ) (τ : Strategy) :
    discountedDist σ τ δ ⬝ᵥ payoffY R S T P ≤ R := by
  by_contra! h
  have hsum := payoff_add_le hRP h2R σ τ hδ₀ hδ₁
  have hI : discountedDist σ τ δ ⬝ᵥ payoffX R S T P < R := by linarith
  linarith [hσ.2 τ hI]

/- Against a partner strategy, a co-player earns less than `R` whenever `v_CC < 1`. -/
theorem payoffY_lt_of_isPartner (hRP : P < R) (h2R : T + S < 2 * R) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    {σ : Strategy} (hσ : IsPartner R S T P δ σ) (τ : Strategy) (hv : discountedDist σ τ δ 0 < 1) :
    discountedDist σ τ δ ⬝ᵥ payoffY R S T P < R := by
  by_contra! h
  have hsum := payoff_add_lt hRP h2R σ τ hδ₀ hδ₁ hv
  have hI : discountedDist σ τ δ ⬝ᵥ payoffX R S T P < R := by linarith
  linarith [hσ.2 τ hI]

/- A partner strategy is a Nash equilibrium against itself, in either role. -/
theorem isNash_of_isPartner (hRP : P < R) (h2R : T + S < 2 * R) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    {σ : Strategy} (hσ : IsPartner R S T P δ σ) :
    (∀ τ, discountedDist σ τ δ ⬝ᵥ payoffY R S T P ≤ discountedDist σ σ δ ⬝ᵥ payoffY R S T P) ∧
      ∀ τ, discountedDist τ σ δ ⬝ᵥ payoffX R S T P ≤ discountedDist σ σ δ ⬝ᵥ payoffX R S T P := by
  obtain ⟨hσσI, hσσII⟩ := payoffs_of_isNice (R := R) (S := S) (T := T) (P := P) hσ.1 hσ.1 hδ₀ hδ₁
  refine ⟨fun τ => ?_, fun τ => ?_⟩
  · rw [hσσII]
    exact payoffY_le_of_isPartner hRP h2R hδ₀ hδ₁ hσ τ
  · rw [hσσI, payoffX_swap]
    exact payoffY_le_of_isPartner hRP h2R hδ₀ hδ₁ hσ τ

/- Every best reply to a partner strategy gives both players `R`. -/
theorem payoffs_of_isBestReply (hRP : P < R) (h2R : T + S < 2 * R) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    {σ : Strategy} (hσ : IsPartner R S T P δ σ) {τ : Strategy}
    (hτ : ∀ τ', discountedDist σ τ' δ ⬝ᵥ payoffY R S T P ≤
      discountedDist σ τ δ ⬝ᵥ payoffY R S T P) :
    discountedDist σ τ δ ⬝ᵥ payoffX R S T P = R ∧ discountedDist σ τ δ ⬝ᵥ payoffY R S T P = R := by
  have hσσ := (payoffs_of_isNice (R := R) (S := S) (T := T) (P := P) hσ.1 hσ.1 hδ₀ hδ₁).2
  have hII : discountedDist σ τ δ ⬝ᵥ payoffY R S T P = R :=
    le_antisymm (payoffY_le_of_isPartner hRP h2R hδ₀ hδ₁ hσ τ) (by linarith [hτ σ])
  refine ⟨le_antisymm ?_ ?_, hII⟩
  · linarith [payoff_add_le (R := R) (S := S) (T := T) (P := P) hRP h2R σ τ hδ₀ hδ₁]
  · by_contra! h
    linarith [hσ.2 τ h]

end Partner

/-! ### Nice memory-one strategies -/

section MemoryOne

variable {R S T P δ : ℝ} {p : Fin 4 → ℝ} {p₀ : ℝ} (hp : IsStrategy p)
  (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)

/- For a nice memory-one strategy, the memory-one identity and `1 · v = 1` give
`δ (1 - p_CD) v_CD = (1 - δ + δ p_DC) v_DC + (1 - δ + δ p_DD) v_DD`. -/
private theorem nice_identity (hnice : IsNice (memoryOne p p₀ hp hp₀)) (τ : Strategy)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    δ * (1 - p 1) * discountedDist (memoryOne p p₀ hp hp₀) τ δ 1 =
      (1 - δ + δ * p 2) * discountedDist (memoryOne p p₀ hp hp₀) τ δ 2 +
        (1 - δ + δ * p 3) * discountedDist (memoryOne p p₀ hp hp₀) τ δ 3 := by
  obtain ⟨h₀, hCC⟩ := (isNice_memoryOne_iff hp hp₀).1 hnice
  have hid := pTilde_smul_dotProduct_discountedDist hp hp₀ τ hδ₀ hδ₁
  have hs := (dist_facts (memoryOne p p₀ hp hp₀) τ hδ₀ hδ₁).2
  set v := discountedDist (memoryOne p p₀ hp hp₀) τ δ
  have e0 : pTilde (δ • p) 0 = -1 + δ * p 0 := rfl
  have e1 : pTilde (δ • p) 1 = -1 + δ * p 1 := rfl
  have e2 : pTilde (δ • p) 2 = δ * p 2 := rfl
  have e3 : pTilde (δ • p) 3 = δ * p 3 := rfl
  simp only [dotProduct, Fin.sum_univ_four, e0, e1, e2, e3, hCC, h₀] at hid
  linear_combination (-1 : ℝ) * hid + (δ - 1) * hs

-- A co-player who never cooperates leaves only the outcomes `CD` and `DD`.
theorem allD_dist (σ : Strategy) :
    discountedDist σ (memoryOne ![0, 0, 0, 0] 0) δ 0 = 0 ∧
      discountedDist σ (memoryOne ![0, 0, 0, 0] 0) δ 2 = 0 := by
  have hcoop : ∀ t (h : Fin t → Fin 4), (memoryOne ![0, 0, 0, 0] 0).coop t h = 0 := by
    intro t h
    cases t with
    | zero => rfl
    | succ t =>
      rw [memoryOne_coop_succ]
      generalize h (Fin.last t) = a
      fin_cases a <;> rfl
  have hstep : ∀ t h, stepProb σ (memoryOne ![0, 0, 0, 0] 0) t h 0 = 0 ∧
      stepProb σ (memoryOne ![0, 0, 0, 0] 0) t h 2 = 0 :=
    fun t h => by simp [stepProb, hcoop]
  have hzero : ∀ t, outcomeDist σ (memoryOne ![0, 0, 0, 0] 0) t 0 = 0 ∧
      outcomeDist σ (memoryOne ![0, 0, 0, 0] 0) t 2 = 0 :=
    fun t => ⟨by simp [outcomeDist, (hstep t _).1], by simp [outcomeDist, (hstep t _).2]⟩
  exact ⟨by simp [discountedDist_apply, (hzero _).1], by simp [discountedDist_apply, (hzero _).2]⟩

/- Against a nice memory-one strategy, the co-player `(0, 1, 1, 1; 0)` never meets mutual
defection, and the first round is `CD`. -/
private theorem probe_dist (hnice : IsNice (memoryOne p p₀ hp hp₀)) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 1, 1, 1] 0) δ 3 = 0 ∧
      1 - δ ≤ discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 1, 1, 1] 0) δ 1 := by
  obtain ⟨h₀, hCC⟩ := (isNice_memoryOne_iff hp hp₀).1 hnice
  have hstep : ∀ t h, stepProb (memoryOne p p₀ hp hp₀) (memoryOne ![0, 1, 1, 1] 0) t h 3 = 0 := by
    intro t h
    cases t with
    | zero => simp [stepProb, memoryOne_coop_zero, h₀]
    | succ t =>
      simp only [stepProb, memoryOne_coop_succ, Function.comp_apply]
      generalize h (Fin.last t) = a
      fin_cases a <;> simp [hCC, Equiv.swap_apply_def]
  have hD3 : ∀ t, outcomeDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 1, 1, 1] 0) t 3 = 0 :=
    fun t => by simp [outcomeDist, hstep]
  have hD1 : outcomeDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 1, 1, 1] 0) 0 1 = 1 := by
    simp [outcomeDist, histProb_zero, stepProb, memoryOne_coop_zero, h₀]
  refine ⟨by simp [discountedDist_apply, hD3], ?_⟩
  have hle := (summable_outcomeDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 1, 1, 1] 0) hδ₀ hδ₁
    1).le_tsum 0 fun t _ => mul_nonneg (pow_nonneg hδ₀ t) (outcomeDist_nonneg _ _ t 1)
  simp only [pow_zero, one_mul, hD1] at hle
  rw [discountedDist_apply]
  nlinarith [mul_le_mul_of_nonneg_left hle (by linarith : (0 : ℝ) ≤ 1 - δ)]

/- **Proposition 1.** For a nice memory-one strategy `p`, the following are equivalent: `p` is a
partner strategy; against AllD and against `(0, 1, 1, 1; 0)` the co-player earns less than `R`;
`B₁ < 0` and `B₂ < 0`. -/
theorem isPartner_tfae (hTR : R < T) (hRP : P < R) (h2R : T + S < 2 * R)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (hnice : IsNice (memoryOne p p₀ hp hp₀)) :
    List.TFAE [IsPartner R S T P δ (memoryOne p p₀ hp hp₀),
      discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 0, 0, 0] 0) δ ⬝ᵥ payoffY R S T P < R ∧
        discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 1, 1, 1] 0) δ ⬝ᵥ
          payoffY R S T P < R,
      δ * (T - R) * p 3 - δ * (R - P) * (1 - p 1) + (1 - δ) * (T - R) < 0 ∧
        δ * (T - R) * p 2 - δ * (R - S) * (1 - p 1) + (1 - δ) * (T - R) < 0] := by
  have hp1 := hp 1
  have hp2 := hp 2
  have hp3 := hp 3
  tfae_have 1 → 2 := by
    intro hpart
    constructor
    · obtain ⟨h0, -⟩ := allD_dist (δ := δ) (memoryOne p p₀ hp hp₀)
      exact payoffY_lt_of_isPartner hRP h2R hδ₀ hδ₁ hpart _ (by rw [h0]; norm_num)
    · obtain ⟨h₀, hs⟩ := dist_facts (memoryOne p p₀ hp hp₀) (memoryOne ![0, 1, 1, 1] 0) hδ₀ hδ₁
      obtain ⟨-, h1⟩ := probe_dist hp hp₀ hnice hδ₀ hδ₁
      refine payoffY_lt_of_isPartner hRP h2R hδ₀ hδ₁ hpart _ ?_
      linarith [h₀ 2, h₀ 3]
  tfae_have 2 → 3 := by
    rintro ⟨hallD, hprobe⟩
    constructor
    · -- against AllD only `CD` and `DD` occur
      obtain ⟨h0, h2⟩ := allD_dist (δ := δ) (memoryOne p p₀ hp hp₀)
      obtain ⟨h₀, hs⟩ := dist_facts (memoryOne p p₀ hp hp₀) (memoryOne ![0, 0, 0, 0] 0) hδ₀ hδ₁
      have hid := nice_identity hp hp₀ hnice (memoryOne ![0, 0, 0, 0] 0) hδ₀ hδ₁
      rw [dotProduct_payoffY] at hallD
      set v := discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 0, 0, 0] 0) δ
      rw [h0, h2] at hs hallD
      rw [h2] at hid
      have key : δ * (T - R) * p 3 - δ * (R - P) * (1 - p 1) + (1 - δ) * (T - R) =
          (δ * (1 - p 1) + (1 - δ + δ * p 3)) * (0 * R + v 1 * T + 0 * S + v 3 * P - R) := by
        linear_combination (-(T - P)) * hid - ((T - R) * (1 - δ + δ * p 3) -
          (R - P) * (δ * (1 - p 1)) + (δ * (1 - p 1) + (1 - δ + δ * p 3)) * R) * hs
      have hpos : 0 < δ * (1 - p 1) + (1 - δ + δ * p 3) := by
        nlinarith [mul_nonneg hδ₀ (sub_nonneg.2 hp1.2), mul_nonneg hδ₀ hp3.1]
      rw [key]
      exact mul_neg_of_pos_of_neg hpos (by linarith)
    · -- against `(0, 1, 1, 1; 0)` the outcome `DD` never occurs
      obtain ⟨h3, h1⟩ := probe_dist hp hp₀ hnice hδ₀ hδ₁
      obtain ⟨h₀, hs⟩ := dist_facts (memoryOne p p₀ hp hp₀) (memoryOne ![0, 1, 1, 1] 0) hδ₀ hδ₁
      have hid := nice_identity hp hp₀ hnice (memoryOne ![0, 1, 1, 1] 0) hδ₀ hδ₁
      rw [dotProduct_payoffY] at hprobe
      set v := discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 1, 1, 1] 0) δ
      have hc : 0 < 1 - δ + δ * p 2 := by nlinarith [mul_nonneg hδ₀ hp2.1]
      have key : (1 - δ + δ * p 2) * (v 0 * R + v 1 * T + v 2 * S + v 3 * P - R) =
          (δ * (T - R) * p 2 - δ * (R - S) * (1 - p 1) + (1 - δ) * (T - R)) * v 1 := by
        linear_combination (R - S) * hid + ((R - S) * (1 - δ + δ * p 3) +
          (1 - δ + δ * p 2) * (P - R)) * h3 + (1 - δ + δ * p 2) * R * hs
      have hv1 : 0 < v 1 := by linarith
      have hneg : (1 - δ + δ * p 2) * (v 0 * R + v 1 * T + v 2 * S + v 3 * P - R) < 0 :=
        mul_neg_of_pos_of_neg hc (by linarith)
      rw [key] at hneg
      exact neg_of_mul_neg_left hneg hv1.le
  tfae_have 3 → 1 := by
    rintro ⟨hB₁, hB₂⟩
    refine ⟨hnice, fun τ hI => ?_⟩
    by_contra! hII
    obtain ⟨h₀, hs⟩ := dist_facts (memoryOne p p₀ hp hp₀) τ hδ₀ hδ₁
    have hid := nice_identity hp hp₀ hnice τ hδ₀ hδ₁
    rw [dotProduct_payoffX] at hI
    rw [dotProduct_payoffY] at hII
    set v := discountedDist (memoryOne p p₀ hp hp₀) τ δ
    have ha : 0 < δ * (1 - p 1) := by
      nlinarith [mul_nonneg (mul_nonneg hδ₀ (by linarith : (0 : ℝ) ≤ T - R)) hp3.1]
    have key : δ * (1 - p 1) * (v 0 * R + v 1 * T + v 2 * S + v 3 * P - R) =
        (δ * (T - R) * p 2 - δ * (R - S) * (1 - p 1) + (1 - δ) * (T - R)) * v 2 +
          (δ * (T - R) * p 3 - δ * (R - P) * (1 - p 1) + (1 - δ) * (T - R)) * v 3 := by
      linear_combination (T - R) * hid + δ * (1 - p 1) * R * hs
    have hge : 0 ≤ δ * (1 - p 1) * (v 0 * R + v 1 * T + v 2 * S + v 3 * P - R) :=
      mul_nonneg ha.le (by linarith)
    rw [key] at hge
    have hv2 : v 2 = 0 := by nlinarith [mul_nonpos_of_nonpos_of_nonneg hB₁.le (h₀ 3),
      mul_nonpos_of_nonpos_of_nonneg hB₂.le (h₀ 2), h₀ 2]
    have hv3 : v 3 = 0 := by nlinarith [mul_nonpos_of_nonpos_of_nonneg hB₁.le (h₀ 3),
      mul_nonpos_of_nonpos_of_nonneg hB₂.le (h₀ 2), h₀ 3]
    rw [hv2, hv3] at hid
    have hv1 : v 1 = 0 := by
      have : δ * (1 - p 1) * v 1 = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    have hv0 : v 0 = 1 := by linarith
    rw [hv0, hv1, hv2, hv3] at hI
    linarith
  tfae_finish

end MemoryOne

/-! ### Grim, Tit-for-Tat and win-stay lose-shift -/

section Corollary

variable {R S T P δ : ℝ}

private theorem one_mem_Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one

/- Proposition 1, (i) ⟺ (iii), for a memory-one strategy `(p; 1)` with `p_CC = 1`. -/
private theorem isPartner_iff {p : Fin 4 → ℝ} (hp : IsStrategy p) (hCC : p 0 = 1) (hTR : R < T)
    (hRP : P < R) (h2R : T + S < 2 * R) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    IsPartner R S T P δ (memoryOne p 1 hp one_mem_Icc) ↔
      δ * (T - R) * p 3 - δ * (R - P) * (1 - p 1) + (1 - δ) * (T - R) < 0 ∧
        δ * (T - R) * p 2 - δ * (R - S) * (1 - p 1) + (1 - δ) * (T - R) < 0 :=
  (isPartner_tfae hp one_mem_Icc hTR hRP h2R hδ₀ hδ₁
    ((isNice_memoryOne_iff hp one_mem_Icc).2 ⟨rfl, hCC⟩)).out 1 3

/- Grim `= (1, 0, 0, 0; 1)` is a partner strategy exactly when `δ > (T - R) / (T - P)`. -/
theorem isPartner_grim_iff (hTR : R < T) (hRP : P < R) (hPS : S < P) (h2R : T + S < 2 * R)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    IsPartner R S T P δ (memoryOne ![1, 0, 0, 0] 1) ↔ (T - R) / (T - P) < δ := by
  rw [isPartner_iff _ rfl hTR hRP h2R hδ₀ hδ₁, div_lt_iff₀ (by linarith)]
  have e1 : (![1, 0, 0, 0] : Fin 4 → ℝ) 1 = 0 := rfl
  have e2 : (![1, 0, 0, 0] : Fin 4 → ℝ) 2 = 0 := rfl
  have e3 : (![1, 0, 0, 0] : Fin 4 → ℝ) 3 = 0 := rfl
  simp only [e1, e2, e3]
  constructor
  · rintro ⟨h₁, -⟩
    linarith
  · intro h
    refine ⟨by linarith, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : T - P ≤ T - S) hδ₀]

/- Tit-for-Tat `= (1, 0, 1, 0; 1)` is a partner strategy exactly when `δ > (T - R) / (T - P)` and
`δ > (T - R) / (R - S)`. -/
theorem isPartner_titForTat_iff (hTR : R < T) (hRP : P < R) (hPS : S < P) (h2R : T + S < 2 * R)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    IsPartner R S T P δ (memoryOne ![1, 0, 1, 0] 1) ↔
      (T - R) / (T - P) < δ ∧ (T - R) / (R - S) < δ := by
  rw [isPartner_iff _ rfl hTR hRP h2R hδ₀ hδ₁, div_lt_iff₀ (by linarith),
    div_lt_iff₀ (by linarith)]
  have e1 : (![1, 0, 1, 0] : Fin 4 → ℝ) 1 = 0 := rfl
  have e2 : (![1, 0, 1, 0] : Fin 4 → ℝ) 2 = 1 := rfl
  have e3 : (![1, 0, 1, 0] : Fin 4 → ℝ) 3 = 0 := rfl
  simp only [e1, e2, e3]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith

/- Win-stay lose-shift `= (1, 0, 0, 1; 1)` is a partner strategy exactly when
`δ > (T - R) / (R - P)` and `δ > (T - R) / (T - S)`. -/
theorem isPartner_winStayLoseShift_iff (hTR : R < T) (hRP : P < R) (hPS : S < P)
    (h2R : T + S < 2 * R) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    IsPartner R S T P δ (memoryOne ![1, 0, 0, 1] 1) ↔
      (T - R) / (R - P) < δ ∧ (T - R) / (T - S) < δ := by
  rw [isPartner_iff _ rfl hTR hRP h2R hδ₀ hδ₁, div_lt_iff₀ (by linarith),
    div_lt_iff₀ (by linarith)]
  have e1 : (![1, 0, 0, 1] : Fin 4 → ℝ) 1 = 0 := rfl
  have e2 : (![1, 0, 0, 1] : Fin 4 → ℝ) 2 = 0 := rfl
  have e3 : (![1, 0, 0, 1] : Fin 4 → ℝ) 3 = 1 := rfl
  simp only [e1, e2, e3]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith

/- A memory-one partner strategy exists exactly when Grim is one: `B₁` and `B₂` are least at
`p_CD = p_DC = p_DD = 0`. -/
theorem exists_isPartner_iff (hTR : R < T) (hRP : P < R) (h2R : T + S < 2 * R) (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ < 1) :
    (∃ (p : Fin 4 → ℝ) (p₀ : ℝ) (hp : IsStrategy p) (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1),
      IsPartner R S T P δ (memoryOne p p₀ hp hp₀)) ↔
      IsPartner R S T P δ (memoryOne ![1, 0, 0, 0] 1) := by
  refine ⟨fun ⟨p, p₀, hp, hp₀, hpart⟩ => ?_, fun h => ⟨_, _, _, _, h⟩⟩
  obtain ⟨hB₁, hB₂⟩ := (isPartner_tfae hp hp₀ hTR hRP h2R hδ₀ hδ₁ hpart.1).out 1 3 |>.1 hpart
  rw [isPartner_iff _ rfl hTR hRP h2R hδ₀ hδ₁]
  have e1 : (![1, 0, 0, 0] : Fin 4 → ℝ) 1 = 0 := rfl
  have e2 : (![1, 0, 0, 0] : Fin 4 → ℝ) 2 = 0 := rfl
  have e3 : (![1, 0, 0, 0] : Fin 4 → ℝ) 3 = 0 := rfl
  simp only [e1, e2, e3]
  have h1 := (hp 1).1
  have h2 := (hp 2).1
  have h3 := (hp 3).1
  have hTR' : 0 ≤ T - R := by linarith
  constructor
  · nlinarith [mul_nonneg (mul_nonneg hδ₀ hTR') h3, mul_nonneg (mul_nonneg hδ₀ (by linarith :
      (0 : ℝ) ≤ R - P)) h1]
  · nlinarith [mul_nonneg (mul_nonneg hδ₀ hTR') h2, mul_nonneg (mul_nonneg hδ₀ (by linarith :
      (0 : ℝ) ≤ R - S)) h1]

end Corollary

/-! ### The page's statement -/

/-- **Memory-one partner strategies in the iterated prisoner's dilemma.** Let `T > R > P > S`,
`2R > T + S` and `0 ≤ δ < 1`. When player I uses the strategy `σ` and player II the strategy `τ`,
both behaviour strategies of arbitrary memory (`Strategy`), let `v = discountedDist σ τ δ` be the
discounted mean distribution of the outcomes `CC, CD, DC, DD` and `v(t) = outcomeDist σ τ t` the
distribution of round `t`; player I's payoff is `π_I = v · g_I` with `g_I = (R, S, T, P)` and
player II's is `π_II = v · g_II` with `g_II = (R, T, S, P)`. The memory-one strategy `(p; p₀)` is
`memoryOne p p₀`, and `g₀ = (1, 1, 0, 0)`.

1. `v` is a probability vector: its entries are nonnegative and sum to `1`.
2. Memory-one identity: if player I uses `(p; p₀)` and player II any strategy, then
   `(δ p - g₀) · v = -(1 - δ) p₀`, where `δ p - g₀ = pTilde (δ • p)`; and if the Cesàro means
   `(n + 1)⁻¹ ∑_{t ≤ n} v(t)` converge to a vector `v'`, then `(p - g₀) · v' = 0`, where
   `p - g₀ = pTilde p`.
3. A memory-one strategy `(p; p₀)` is nice exactly when `p₀ = p_CC = 1`.
4. A partner strategy `σ` is a Nash equilibrium against itself: no strategy of player II earns
   more against `σ` than `σ` itself, and no strategy of player I earns more against `σ` than `σ`
   itself. Every best reply `τ` of player II to `σ`, one that earns at least as much against `σ`
   as every strategy does, gives both players exactly `R`.
5. For a nice memory-one strategy `(p; p₀)` the following are equivalent: it is a partner
   strategy; against AllD `= (0, 0, 0, 0; 0)` and against `(0, 1, 1, 1; 0)`, as player II's
   strategies, player II earns less than `R`; `B₁ < 0` and `B₂ < 0`, where
   `B₁ = δ (T - R) p_DD - δ (R - P) (1 - p_CD) + (1 - δ) (T - R)` and
   `B₂ = δ (T - R) p_DC - δ (R - S) (1 - p_CD) + (1 - δ) (T - R)`.
6. A memory-one partner strategy exists if and only if Grim `= (1, 0, 0, 0; 1)` is one, and Grim
   is one if and only if `δ > (T - R) / (T - P)`. Tit-for-Tat `= (1, 0, 1, 0; 1)` is a partner
   strategy if and only if `δ > (T - R) / (T - P)` and `δ > (T - R) / (R - S)`, and win-stay
   lose-shift `= (1, 0, 0, 1; 1)` if and only if `δ > (T - R) / (R - P)` and
   `δ > (T - R) / (T - S)`.

Source: C. Hilbe, A. Traulsen and K. Sigmund, "Partners or rivals? Strategies for the iterated
prisoner's dilemma", Games and Economic Behavior 92 (2015), 41–52: Section 2, Eqs. (3)–(5) (the
setting and item 1); Lemma 1 (item 2); the remark after Definition 2 (item 3); Definition 3 and the
remarks after it, which use Lemma 2 (item 4); Proposition 1 (item 5); Corollary 1, the remark after
it and the examples after Proposition 1 (item 6). -/
theorem memoryOne_partner_strategies {R S T P δ : ℝ} (hTR : R < T) (hRP : P < R) (hPS : S < P)
    (h2R : T + S < 2 * R) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    (∀ σ τ : Strategy, (∀ o, 0 ≤ discountedDist σ τ δ o) ∧ ∑ o, discountedDist σ τ δ o = 1) ∧
    (∀ (p : Fin 4 → ℝ) (p₀ : ℝ) (hp : IsStrategy p) (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
      (τ : Strategy),
      pTilde (δ • p) ⬝ᵥ discountedDist (memoryOne p p₀ hp hp₀) τ δ = -(1 - δ) * p₀ ∧
      ∀ v' : Fin 4 → ℝ, Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ •
          ∑ t ∈ range (n + 1), outcomeDist (memoryOne p p₀ hp hp₀) τ t) atTop (𝓝 v') →
        pTilde p ⬝ᵥ v' = 0) ∧
    (∀ (p : Fin 4 → ℝ) (p₀ : ℝ) (hp : IsStrategy p) (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1),
      IsNice (memoryOne p p₀ hp hp₀) ↔ p₀ = 1 ∧ p 0 = 1) ∧
    (∀ σ : Strategy, IsPartner R S T P δ σ →
      ((∀ τ, discountedDist σ τ δ ⬝ᵥ payoffY R S T P ≤
          discountedDist σ σ δ ⬝ᵥ payoffY R S T P) ∧
        ∀ τ, discountedDist τ σ δ ⬝ᵥ payoffX R S T P ≤
          discountedDist σ σ δ ⬝ᵥ payoffX R S T P) ∧
      ∀ τ, (∀ τ', discountedDist σ τ' δ ⬝ᵥ payoffY R S T P ≤
          discountedDist σ τ δ ⬝ᵥ payoffY R S T P) →
        discountedDist σ τ δ ⬝ᵥ payoffX R S T P = R ∧
          discountedDist σ τ δ ⬝ᵥ payoffY R S T P = R) ∧
    (∀ (p : Fin 4 → ℝ) (p₀ : ℝ) (hp : IsStrategy p) (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1),
      IsNice (memoryOne p p₀ hp hp₀) →
      List.TFAE [IsPartner R S T P δ (memoryOne p p₀ hp hp₀),
        discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 0, 0, 0] 0) δ ⬝ᵥ
            payoffY R S T P < R ∧
          discountedDist (memoryOne p p₀ hp hp₀) (memoryOne ![0, 1, 1, 1] 0) δ ⬝ᵥ
            payoffY R S T P < R,
        δ * (T - R) * p 3 - δ * (R - P) * (1 - p 1) + (1 - δ) * (T - R) < 0 ∧
          δ * (T - R) * p 2 - δ * (R - S) * (1 - p 1) + (1 - δ) * (T - R) < 0]) ∧
    ((∃ (p : Fin 4 → ℝ) (p₀ : ℝ) (hp : IsStrategy p) (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1),
        IsPartner R S T P δ (memoryOne p p₀ hp hp₀)) ↔
      IsPartner R S T P δ (memoryOne ![1, 0, 0, 0] 1)) ∧
    (IsPartner R S T P δ (memoryOne ![1, 0, 0, 0] 1) ↔ (T - R) / (T - P) < δ) ∧
    (IsPartner R S T P δ (memoryOne ![1, 0, 1, 0] 1) ↔
      (T - R) / (T - P) < δ ∧ (T - R) / (R - S) < δ) ∧
    (IsPartner R S T P δ (memoryOne ![1, 0, 0, 1] 1) ↔
      (T - R) / (R - P) < δ ∧ (T - R) / (T - S) < δ) :=
  ⟨fun σ τ => ⟨discountedDist_nonneg σ τ hδ₀ hδ₁, sum_discountedDist σ τ hδ₀ hδ₁⟩,
    fun _ _ hp hp₀ τ => ⟨pTilde_smul_dotProduct_discountedDist hp hp₀ τ hδ₀ hδ₁,
      fun _ hv => pTilde_dotProduct_eq_zero_of_tendsto hp hp₀ τ hv⟩,
    fun _ _ hp hp₀ => isNice_memoryOne_iff hp hp₀,
    fun _ hσ => ⟨isNash_of_isPartner hRP h2R hδ₀ hδ₁ hσ,
      fun _ hτ => payoffs_of_isBestReply hRP h2R hδ₀ hδ₁ hσ hτ⟩,
    fun _ _ hp hp₀ hnice => isPartner_tfae hp hp₀ hTR hRP h2R hδ₀ hδ₁ hnice,
    exists_isPartner_iff hTR hRP h2R hδ₀ hδ₁,
    isPartner_grim_iff hTR hRP hPS h2R hδ₀ hδ₁,
    isPartner_titForTat_iff hTR hRP hPS h2R hδ₀ hδ₁,
    isPartner_winStayLoseShift_iff hTR hRP hPS h2R hδ₀ hδ₁⟩

end Domains.Biology.Ecology.MemoryOnePartnerStrategies
