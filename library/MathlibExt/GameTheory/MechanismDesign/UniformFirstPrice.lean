/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AuctionFormats
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform first-price auctions: legal deviations and failure of truthfulness

The existing first-price mechanism allocates to the highest bidder (least index at ties).
We compute the payoff of every nonnegative bid, including bids outside the range of the
symmetric equilibrium strategy. A different opponent profile, in which everyone bids their
value, admits a strictly profitable half-value bid for every positive type.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace MathlibExt.GameTheory.MechanismDesign.QuasilinearMechanism

variable {n : ℕ} [Nonempty (Fin n)] {Ω : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω} {X : Fin n → Ω → ℝ}

/-- The interim payoff of bid `b` for type `v` against opponents playing the common pure
strategy `β`. The bidder's own coordinate is replaced by the chosen bid. With independent
private values the law of those opponents is the same at every own type.

Source: Brown University CS1951k/2951z, [*Bayes-Nash Equilibrium in the First-Price Auction*](https://cs.brown.edu/courses/cs1951k/lectures/2020/first_price_BNE.pdf), 2020-01-29, Theorem 0.1 and its proof. -/
noncomputable def firstPriceInterimPayoff (μ : Measure Ω) (X : Fin n → Ω → ℝ)
    (β : ℝ → ℝ) (i : Fin n) (v b : ℝ) : ℝ :=
  ∫ ω, (firstPrice n).utility i v (Function.update (fun j => β (X j ω)) i b) ∂μ

/-- A measurable pure strategy on the unit value interval gives a symmetric interim
Bayes–Nash equilibrium if it is nonnegative there and no bidder of any type in `[0,1]`
gains by replacing its bid by any nonnegative real. There is no upper bound on deviations.
The strategy is presented as a measurable function on the ambient real line.

Source: Brown University CS1951k/2951z, [*Bayes-Nash Equilibrium in the First-Price Auction*](https://cs.brown.edu/courses/cs1951k/lectures/2020/first_price_BNE.pdf), 2020-01-29, Theorem 0.1 and its proof. -/
def IsFirstPriceSymmetricBayesNash (μ : Measure Ω) (X : Fin n → Ω → ℝ)
    (β : ℝ → ℝ) : Prop :=
  Measurable β ∧ (∀ v ∈ Icc 0 1, 0 ≤ β v) ∧
    ∀ (i : Fin n) (v : ℝ), v ∈ Icc 0 1 → ∀ b : ℝ, 0 ≤ b →
      firstPriceInterimPayoff μ X β i v b ≤ firstPriceInterimPayoff μ X β i v (β v)

/-- Against the shaded strategy, a legal bid wins with the `(n-1)`-st power of
`min 1 (n*b/(n-1))`. The least-index tie-break has no effect on this probability:
for each competitor, its continuous, strictly increasing bid equals the fixed bid
with probability zero.

Source: Brown University CS1951k/2951z, [*Bayes-Nash Equilibrium in the First-Price Auction*](https://cs.brown.edu/courses/cs1951k/lectures/2020/first_price_BNE.pdf), 2020-01-29, Theorem 0.1 and the p. 1 Technical Note, for the winning probability and its saturation.

In the note's threshold calculation, `v′` is the highest rival **value**, despite the prose
calling it a bid. Shading it once gives the highest rival bid. The exact endpoints and the
least-index tie treatment are proved here. -/
theorem measureReal_firstPriceUniformBid_win (hn : 2 ≤ n) (hX : ∀ j, Measurable (X j))
    (hind : iIndepFun X μ) (hlaw : ∀ j, μ.map (X j) = volume.restrict (Icc 0 1))
    (i : Fin n) {b : ℝ} (hb : 0 ≤ b) :
    μ.real {ω | vickreyWinner
        (Function.update (fun j => firstPriceUniformBid n (X j ω)) i b) = i} =
      (min 1 ((n : ℝ) * b / ((n : ℝ) - 1))) ^ (n - 1) := by
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hn₁ : 0 < (n : ℝ) - 1 := by linarith
  let q := (n : ℝ) * b / ((n : ℝ) - 1)
  change _ = min 1 q ^ (n - 1)
  by_cases h : q ≤ 1
  · have hq : q ∈ Icc 0 1 := ⟨div_nonneg (mul_nonneg hn₀.le hb) hn₁.le, h⟩
    have hbid : firstPriceUniformBid n q = b := by
      unfold firstPriceUniformBid q
      field_simp
    rw [min_eq_right h, ← hbid]
    exact measureReal_vickreyWinner_update_eq_pow hX hind hlaw
      ((strictMono_firstPriceUniformBid hn).strictMonoOn _) i hq
  · have := hind.isProbabilityMeasure
    have ha : ∀ᵐ ω ∂μ, ∀ j, X j ω ∈ Icc (0 : ℝ) 1 := by
      rw [ae_all_iff]
      intro j
      apply ae_of_ae_map (hX j).aemeasurable
      rw [hlaw j]
      exact ae_restrict_mem measurableSet_Icc
    have hcap : firstPriceUniformBid n 1 < b := by
      have hnum : (n : ℝ) - 1 < (n : ℝ) * b := (one_lt_div hn₁).mp (lt_of_not_ge h)
      rw [firstPriceUniformBid, mul_one, div_lt_iff₀ hn₀, mul_comm b]
      exact hnum
    have hw : {ω | vickreyWinner
        (Function.update (fun j => firstPriceUniformBid n (X j ω)) i b) = i} =ᵐ[μ] univ := by
      filter_upwards [ha] with ω hω
      refine ⟨fun _ => mem_univ ω, fun _ => ?_⟩
      apply vickreyWinner_eq_of_forall_lt
      intro j hj
      rw [Function.update_of_ne hj, Function.update_self]
      exact ((strictMono_firstPriceUniformBid hn).monotone (hω j).2).trans_lt hcap
    rw [measureReal_congr hw, probReal_univ, min_eq_left (le_of_not_ge h), one_pow]

/-- Against the shaded profile, interim utility is the capped win probability times
`v - b`. At and above the maximum shaded bid it is exactly `v - b`.

Source: Brown University CS1951k/2951z, [*Bayes-Nash Equilibrium in the First-Price Auction*](https://cs.brown.edu/courses/cs1951k/lectures/2020/first_price_BNE.pdf), 2020-01-29, Theorem 0.1 and the p. 1 Technical Note, for the payoff formula and saturation.

The endpoint proof is derived here. The note's final paragraph on p. 2 incorrectly says
neither endpoint gives positive utility. With `n = 3` and `v = 1`, the cap `b = 2/3` is
exactly the equilibrium bid and gives payoff `1/3`. -/
theorem firstPriceInterimPayoff_uniformBid (hn : 2 ≤ n) (hX : ∀ j, Measurable (X j))
    (hind : iIndepFun X μ) (hlaw : ∀ j, μ.map (X j) = volume.restrict (Icc 0 1))
    (i : Fin n) (v : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    firstPriceInterimPayoff μ X (firstPriceUniformBid n) i v b =
      (min 1 ((n : ℝ) * b / ((n : ℝ) - 1))) ^ (n - 1) * (v - b) := by
  rw [firstPriceInterimPayoff,
    integral_firstPrice_utility_update (continuous_firstPriceUniformBid n).measurable hX,
    measureReal_firstPriceUniformBid_win hn hX hind hlaw i hb]

/-- Against truthful opponents, truthful bidding gives zero payoff, while bidding half
of any positive value in `[0,1]` gives strictly positive interim payoff.

Source: Brown University CS1951k/2951z, [*Bayes-Nash Equilibrium in the First-Price Auction*](https://cs.brown.edu/courses/cs1951k/lectures/2020/first_price_BNE.pdf), 2020-01-29, Theorem 0.1, for the first-price payoff and independent-uniform threshold calculation.

The profitable deviation against the truthful profile is derived here. -/
theorem firstPriceInterimPayoff_truthful_lt_half (hX : ∀ j, Measurable (X j))
    (hind : iIndepFun X μ) (hlaw : ∀ j, μ.map (X j) = volume.restrict (Icc 0 1))
    (i : Fin n) {v : ℝ} (hv : v ∈ Ioc 0 1) :
    firstPriceInterimPayoff μ X id i v v < firstPriceInterimPayoff μ X id i v (v / 2) := by
  have hy : v / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  unfold firstPriceInterimPayoff
  rw [integral_firstPrice_utility_update measurable_id hX,
    integral_firstPrice_utility_update measurable_id hX, sub_self, mul_zero]
  have hw := measureReal_vickreyWinner_update_eq_pow hX hind hlaw
    (strictMono_id.strictMonoOn _) i hy
  simp only [id_eq] at hw ⊢
  rw [hw]
  exact mul_pos (pow_pos (div_pos hv.1 (by norm_num)) _) (by linarith [hv.1])

/-- **Bayes–Nash equilibrium of the first-price auction with uniform values.** For at least
two independent uniform `[0,1]` bidders, `β(v) = (n-1)v/n` is a symmetric Bayes–Nash
equilibrium of the first-price auction; truthful bidding is not. The expected first-price
receipts at the equilibrium and second-price receipts under truthful bidding are both
`(n-1)/(n+1)`. In both auctions the highest bid wins, with least-index tie-breaking.

Source: Brown University CS1951k/2951z, [*Bayes-Nash Equilibrium in the First-Price Auction*](https://cs.brown.edu/courses/cs1951k/lectures/2020/first_price_BNE.pdf), Theorem 0.1, for the shaded bid. Background: V. Krishna, [*Auction Theory*](https://www.sciencedirect.com/book/monograph/9780123745071/auction-theory), 2nd ed., Academic Press, 2010, Chapter 2.

The proof combines the existing all-bids best response with the strict truthful-profile
counterexample. The expected receipts reuse `integral_firstPrice_revenue_uniform` and
`integral_vickrey_revenue_uniform` from `AuctionFormats`, not the Brown note. The equality
concerns expected receipts, not pointwise payments. -/
theorem firstPrice_uniform_equilibrium_and_revenue (hn : 2 ≤ n)
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hlaw : ∀ j, μ.map (X j) = volume.restrict (Icc 0 1)) :
    IsFirstPriceSymmetricBayesNash μ X (firstPriceUniformBid n) ∧
      ¬ IsFirstPriceSymmetricBayesNash μ X id ∧
      (∫ ω, ∑ i, (firstPrice n).pay (fun j => firstPriceUniformBid n (X j ω)) i ∂μ) =
        ((n : ℝ) - 1) / ((n : ℝ) + 1) ∧
      (∫ ω, ∑ i, (vickrey n).pay (fun j => X j ω) i ∂μ) = ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
  refine ⟨?_, ?_, integral_firstPrice_revenue_uniform hn hX hind hlaw,
    integral_vickrey_revenue_uniform hn hX hind hlaw⟩
  · refine ⟨(continuous_firstPriceUniformBid n).measurable, ?_, ?_⟩
    · intro v hv
      have h₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
      unfold firstPriceUniformBid
      exact mul_nonneg (div_nonneg (by linarith) (by linarith)) hv.1
    · intro i v hv b hb
      exact firstPrice_bayesNash_uniform hn hX hind hlaw i hv hb
  · intro h
    obtain ⟨i⟩ := ‹Nonempty (Fin n)›
    have hv : (1 : ℝ) ∈ Ioc 0 1 := ⟨by norm_num, le_rfl⟩
    exact (not_le_of_gt (firstPriceInterimPayoff_truthful_lt_half hX hind hlaw i hv))
      (h.2.2 i 1 ⟨hv.1.le, hv.2⟩ (1 / 2) (by norm_num))

end MathlibExt.GameTheory.MechanismDesign.QuasilinearMechanism
