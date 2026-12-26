/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.NoRegretDynamics
public import MathlibExt.GameTheory.ZeroSumBestResponse
public import MathlibExt.Probability.LearningTheory.NoRegretEquilibrium
public import Mathlib.Order.Filter.Extr

/-!
# Best responses to a history: cumulative scores versus empirical distributions

In the matrix game `A : Matrix (Fin m) (Fin n) ℝ`, with the conventions of
`MathlibExt.GameTheory.ZeroSumMinimax` (the row player receives
`p.weights ⬝ᵥ (A *ᵥ q.weights)` and maximizes), suppose the column player has played the pure
columns `h 0, …, h (T - 1)`. Two natural rules pick the row player's next action:

* maximize the *cumulative counterfactual payoff* `cumScore A h i = ∑ₜ A i (h t)`, the payoff
  row `i` would have collected against the whole history (the score vector of Robinson's
  Definition 1 with zero initial scores);
* best-respond to the *empirical distribution* of the column player's play, the time average
  `avgStrategy hT (fun t => single (h t))` of the point masses, whose weight on `j` is the
  fraction of rounds in which `j` was played.

For `T > 0` the two rules have the same maximizers, because the cumulative score is `T` times the
payoff against the empirical distribution. After no rounds the empirical distribution is not
defined (its weights would be `0 / 0`), while every row ties at cumulative score `0`: an empty
history needs an explicit tie-breaking convention, not a division by zero.

The maximizer sets are unchanged by positive rescaling and by adding a constant, and ties are
genuine: several rows can lead at once.

## Main results

* `single_payoff_single`: the payoff of the pure profile `(i, j)` is `A i j`.
* `payoff_eq_sum_rows`, `payoff_eq_sum_cols`: payoffs are weighted sums of pure payoffs.
* `empiricalStrategy_weights`: the empirical distribution puts weight `#{t | h t = j} / T` on `j`.
* `cumScore_eq_mul_payoff_empirical`: `cumScore A h i = T · u(i, empirical)`.
* `isBestResponse_empirical_iff_isMaxOn_cumScore`: for `T > 0`, row `i` is a best response
  against every mixed row strategy to the empirical distribution iff it maximizes the cumulative
  score.
* `exists_isMaxOn_cumScore`: a cumulative-score leader exists, from
  `ZeroSumBestResponse.exists_pure_best_response` for positive `T` and trivially at `T = 0`.
* `isMaxOn_cumScore_zero`: after no rounds every row is a leader.
* `isMaxOn_univ_smul_add_iff`: maximizers are invariant under `v ↦ c • v + d` for `c > 0`.
* `counterfactualCost_eq_mul_empirical`, `counterfactualCost_le_iff_empirical`,
  `regret_le_regret_iff`: the same bridge in a general finite game in cost form, with the
  counterfactual profiles `Function.update (play t) i a` of `NoRegretDynamics.regret`: the
  cumulative-cost leader is the best response to the empirical joint law of play and the fixed
  deviation with the largest regret.

## References

* J. Robinson, *An iterative method of solving a game*, Ann. of Math. (2) 54 (1951), 296–301,
  Definition 1.
* A. Blum and Y. Mansour, *Learning, regret minimization, and equilibria*, in N. Nisan et al.
  (eds.), *Algorithmic Game Theory*, Cambridge University Press (2007), Chapter 4, §4.2.
-/

@[expose] public section

namespace MathlibExt.GameTheory.CumulativeBestResponse

open Matrix Convexity Finset
open MathlibExt.Probability.LearningTheory.NoRegretEquilibrium

/-! ### Pure payoffs -/

/-- The payoff of the pure profile `(i, j)` is the matrix entry `A i j`. -/
theorem single_payoff_single {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    (StdSimplex.single (R := ℝ) i).weights ⬝ᵥ (A *ᵥ (StdSimplex.single (R := ℝ) j).weights) =
      A i j := by
  rw [ZeroSumBestResponse.single_weights_dotProduct]
  simp [StdSimplex.single, Finsupp.single_eq_pi_single]

/-- A payoff is the `x`-weighted sum of the payoffs of the pure rows. -/
theorem payoff_eq_sum_rows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : StdSimplex ℝ (Fin m))
    (v : Fin n → ℝ) :
    x.weights ⬝ᵥ (A *ᵥ v) =
      ∑ i, x.weights i * ((StdSimplex.single (R := ℝ) i).weights ⬝ᵥ (A *ᵥ v)) := by
  simp only [ZeroSumBestResponse.single_weights_dotProduct]
  rfl

/-- A payoff is the `y`-weighted sum of the payoffs against the pure columns. -/
theorem payoff_eq_sum_cols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin m → ℝ)
    (y : StdSimplex ℝ (Fin n)) :
    v ⬝ᵥ (A *ᵥ y.weights) =
      ∑ j, y.weights j * (v ⬝ᵥ (A *ᵥ (StdSimplex.single (R := ℝ) j).weights)) := by
  simp only [dotProduct_mulVec]
  rw [dotProduct_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [dotProduct_comm, ZeroSumBestResponse.single_weights_dotProduct]

/-- An `x`-weighted average of numbers that are all at most `ε` is at most `ε`. -/
theorem sum_weights_mul_le {k : ℕ} (x : StdSimplex ℝ (Fin k)) {c : Fin k → ℝ} {ε : ℝ}
    (h : ∀ i, c i ≤ ε) : ∑ i, x.weights i * c i ≤ ε := by
  calc ∑ i, x.weights i * c i ≤ ∑ i, x.weights i * ε :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (x.weights_nonneg i)
    _ = ε := by rw [← sum_mul, StdSimplex.total_of_fintype, one_mul]

/-- An `x`-weighted average of numbers that are all at least `ε` is at least `ε`. -/
theorem le_sum_weights_mul {k : ℕ} (x : StdSimplex ℝ (Fin k)) {c : Fin k → ℝ} {ε : ℝ}
    (h : ∀ i, ε ≤ c i) : ε ≤ ∑ i, x.weights i * c i := by
  calc ε = ∑ i, x.weights i * ε := by rw [← sum_mul, StdSimplex.total_of_fintype, one_mul]
    _ ≤ ∑ i, x.weights i * c i :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (x.weights_nonneg i)

/-! ### Maximizers -/

/-- Maximizers over all indices are unchanged by a positive rescaling followed by adding a
constant. -/
theorem isMaxOn_univ_smul_add_iff {k : ℕ} (v : Fin k → ℝ) (i : Fin k) {c : ℝ} (hc : 0 < c)
    (d : ℝ) : IsMaxOn (fun l => c * v l + d) Set.univ i ↔ IsMaxOn v Set.univ i := by
  simp only [isMaxOn_univ_iff]
  refine forall_congr' fun l => ?_
  constructor
  · intro h
    exact le_of_mul_le_mul_left (by linarith) hc
  · intro h
    nlinarith

/-! ### Cumulative scores and the empirical distribution -/

/-- The cumulative counterfactual payoff of row `i` against the column history `h`. -/
def cumScore {m n T : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (h : Fin T → Fin n) (i : Fin m) : ℝ :=
  ∑ t, A i (h t)

/-- The empirical distribution of the column history `h` of positive length: the time average of
the point masses at the played columns. -/
noncomputable def empiricalStrategy {n T : ℕ} (hT : 0 < T) (h : Fin T → Fin n) :
    StdSimplex ℝ (Fin n) :=
  avgStrategy hT fun t => StdSimplex.single (h t)

/-- The empirical distribution puts weight `#{t | h t = j} / T` on the column `j`. -/
theorem empiricalStrategy_weights {n T : ℕ} (hT : 0 < T) (h : Fin T → Fin n) (j : Fin n) :
    (empiricalStrategy hT h).weights j = (#{t | h t = j} : ℝ) / T := by
  rw [empiricalStrategy, avgStrategy_weights]
  congr 1
  simp [StdSimplex.single, Finsupp.single_apply, sum_boole, eq_comm]

/-- **Cumulative score bridge.** The cumulative score of row `i` is `T` times its payoff against the
empirical distribution of the column history. -/
theorem cumScore_eq_mul_payoff_empirical {m n T : ℕ} (hT : 0 < T) (A : Matrix (Fin m) (Fin n) ℝ)
    (h : Fin T → Fin n) (i : Fin m) :
    cumScore A h i =
      T * ((StdSimplex.single (R := ℝ) i).weights ⬝ᵥ (A *ᵥ (empiricalStrategy hT h).weights)) := by
  rw [empiricalStrategy, dotProduct_mulVec_avgStrategy_right]
  simp only [single_payoff_single]
  have : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  rw [cumScore]
  field_simp

/-- **Best response to the empirical distribution = cumulative-score leader.** For a history of
positive length, row `i` does at least as well against the empirical distribution as every mixed
row strategy iff it maximizes the cumulative score. -/
theorem isBestResponse_empirical_iff_isMaxOn_cumScore {m n T : ℕ} (hT : 0 < T)
    (A : Matrix (Fin m) (Fin n) ℝ) (h : Fin T → Fin n) (i : Fin m) :
    (∀ p : StdSimplex ℝ (Fin m),
        p.weights ⬝ᵥ (A *ᵥ (empiricalStrategy hT h).weights) ≤
          (StdSimplex.single (R := ℝ) i).weights ⬝ᵥ (A *ᵥ (empiricalStrategy hT h).weights)) ↔
      IsMaxOn (cumScore A h) Set.univ i := by
  rw [isMaxOn_univ_iff]
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  constructor
  · intro hbr l
    rw [cumScore_eq_mul_payoff_empirical hT, cumScore_eq_mul_payoff_empirical hT]
    exact mul_le_mul_of_nonneg_left (hbr _) hT'.le
  · intro hmax p
    rw [payoff_eq_sum_rows]
    refine sum_weights_mul_le p fun l => ?_
    have := hmax l
    rw [cumScore_eq_mul_payoff_empirical hT, cumScore_eq_mul_payoff_empirical hT] at this
    exact le_of_mul_le_mul_left this hT'

/-- After no rounds every cumulative score is `0`, so every row is a leader: the empty history
needs a tie-breaking convention. -/
theorem isMaxOn_cumScore_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (h : Fin 0 → Fin n)
    (i : Fin m) : IsMaxOn (cumScore A h) Set.univ i :=
  isMaxOn_univ_iff.2 fun l => by simp [cumScore]

/-- A cumulative-score leader exists. For a nonempty history it is a pure best response to the
empirical distribution, given by `ZeroSumBestResponse.exists_pure_best_response`. -/
theorem exists_isMaxOn_cumScore {m n T : ℕ} [Nonempty (Fin m)] (A : Matrix (Fin m) (Fin n) ℝ)
    (h : Fin T → Fin n) : ∃ i, IsMaxOn (cumScore A h) Set.univ i := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact ⟨Classical.arbitrary _, isMaxOn_cumScore_zero A h _⟩
  · obtain ⟨i, hi⟩ := ZeroSumBestResponse.exists_pure_best_response A (empiricalStrategy hT h)
    exact ⟨i, (isBestResponse_empirical_iff_isMaxOn_cumScore hT A h i).1 hi⟩

/-! ### The bridge in a general finite game -/

section General

open MathlibExt.GameTheory.NoRegretDynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
  [∀ i, DecidableEq (S i)]

/-- The cumulative counterfactual cost of player `i` had it played `a` in every round, the others
playing as they did. -/
def counterfactualCost (cost : ι → (∀ i, S i) → ℝ) {T : ℕ} (play : Fin T → ∀ i, S i) (i : ι)
    (a : S i) : ℝ :=
  ∑ t, cost i (Function.update (play t) i a)

omit [Fintype ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] in
/-- Regret against `a` is realized cost minus the counterfactual cost of `a`. -/
theorem regret_eq_sub_counterfactualCost (cost : ι → (∀ i, S i) → ℝ) {T : ℕ}
    (play : Fin T → ∀ i, S i) (i : ι) (a : S i) :
    regret cost play i a = ∑ t, cost i (play t) - counterfactualCost cost play i a :=
  rfl

/-- The counterfactual cost is `T` times the expected cost of deviating to `a` under the
empirical joint law of play. -/
theorem counterfactualCost_eq_mul_empirical (cost : ι → (∀ i, S i) → ℝ) {T : ℕ} [NeZero T]
    (play : Fin T → ∀ i, S i) (i : ι) (a : S i) :
    counterfactualCost cost play i a =
      T * ∑ s, empirical play s * cost i (Function.update s i a) := by
  have hT : (T : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne T
  rw [sum_empirical_mul play fun s => cost i (Function.update s i a), counterfactualCost]
  field_simp

/-- For a nonempty history, comparing counterfactual cumulative costs is comparing expected
deviation costs under the empirical joint law. -/
theorem counterfactualCost_le_iff_empirical (cost : ι → (∀ i, S i) → ℝ) {T : ℕ} [NeZero T]
    (play : Fin T → ∀ i, S i) (i : ι) (a b : S i) :
    counterfactualCost cost play i a ≤ counterfactualCost cost play i b ↔
      ∑ s, empirical play s * cost i (Function.update s i a) ≤
        ∑ s, empirical play s * cost i (Function.update s i b) := by
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  rw [counterfactualCost_eq_mul_empirical, counterfactualCost_eq_mul_empirical]
  exact mul_le_mul_iff_of_pos_left hT

omit [Fintype ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] in
/-- The fixed deviation with the largest regret is the cumulative-cost leader. -/
theorem regret_le_regret_iff (cost : ι → (∀ i, S i) → ℝ) {T : ℕ} (play : Fin T → ∀ i, S i)
    (i : ι) (a b : S i) :
    regret cost play i b ≤ regret cost play i a ↔
      counterfactualCost cost play i a ≤ counterfactualCost cost play i b := by
  rw [regret_eq_sub_counterfactualCost, regret_eq_sub_counterfactualCost]
  constructor <;> intro h <;> linarith

end General

end MathlibExt.GameTheory.CumulativeBestResponse

end
