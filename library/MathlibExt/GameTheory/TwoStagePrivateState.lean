/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LemkeHowson
public import MathlibExt.Analysis.Convex.StdSimplexWeights

/-!
# Two simultaneous rounds with one informed player

**Information arrives between rounds.** A fair bit selects the scoring cell and is shown to the
maximizer alone. Each round scores $r$ for the maximizer exactly when both players choose that
bit. Both learn the first pair of actions, but not its score, before playing again. In the
normal form, a pure action is a complete contingent plan. Mixing over plans therefore allows
correlated choices by one player at different histories without exposing the other player's
current move. The minimizer receives the negative of the total score.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
Authors’ version of 13 December 2016, §6.3.3, Example 6.3.4, pp. 127–128: the second pair of
matrices pays one at its selected cell, and the text gives a two-round value of $3/4$ with an
informed row player. The contingent-plan representation, linear payoff scaling and saddle claim
for nonnegative rewards are established here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.TwoStagePrivateState

open Convexity Finset LemkeHowsonWanted

/-- **Informed contingent plan.** The opening action depends on the private state $s$. The
continuation takes three bits: $s$, the public first row, and the public first column.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §6.3.3, Example 6.3.4, pp. 127–128; the normal-form
encoding of the informed player's decisions is defined here. -/
abbrev RowPlan := (Bool → Bool) × (Bool → Bool → Bool → Bool)

/-- **Uninformed contingent plan.** The opening column is a single bit. Its continuation sees
the first pair $(a,b)$, but neither the private state nor the second row.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §6.3.3, Example 6.3.4, pp. 127–128; the normal-form
encoding of the uninformed player's decisions is defined here. -/
abbrev ColumnPlan := Bool × (Bool → Bool → Bool)

/-- **Scoring event.** A round earns one unit precisely when its two actions both equal the
hidden state $s$.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §6.3.3, Example 6.3.4, p. 128, second matrix pair. -/
def hit (s a b : Bool) : ℝ := if a = s ∧ b = s then 1 else 0

/-- **Total score in normal form.** The entry for plans $x,y$ averages their two-round score
over the fair state. Each visit to the selected cell pays $r$; other visits pay zero.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §6.3.3, Example 6.3.4, pp. 127–128, second matrix pair;
the scaled normal-form matrix is defined here. -/
noncomputable def payoffMatrix (r : ℝ) (x : RowPlan) (y : ColumnPlan) : ℝ :=
  r / 2 * ∑ s : Bool, (hit s (x.1 s) y.1 + hit s (x.2 s (x.1 s) y.1) (y.2 (x.1 s) y.1))

/-- **Fair private randomization.** Each bit carries weight $1/2$ in the lotteries used to draw
the players' contingent plans.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
Authors’ version of 13 December 2016, §6.3.3, Example 6.3.4, p. 128, describes fair random choices
in the unit-reward strategies. The two-point probability vector used to sample complete plans is
defined here. -/
noncomputable def coin : StdSimplex ℝ Bool :=
  StdSimplex.ofWeights (fun _ => 1 / 2) (fun _ => by norm_num) (by norm_num [Fintype.sum_bool])

private def matchLast (a : Bool → Bool) : RowPlan := (a, fun s _ _ => s)

/-- **Pool, then match.** A private fair coin determines the first row independently of the
state $s$; the second row is $s$ at every public history.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
Authors’ version of 13 December 2016, §6.3.3, Example 6.3.4, p. 128, second pair of matrices. The
text gives the informed player a fair, state-independent opening and a second action selecting the
rewarding row. Its lottery on complete plans is defined here. -/
noncomputable def rowStrategy : StdSimplex ℝ RowPlan :=
  coin.map fun b => (fun _ => b, fun s _ _ => s)

/-- **Randomized response to the opening row.** Open with a fair bit. Independently, choose
with probability $1/2$ to oppose the observed first row in round two; otherwise use a fresh fair
bit. Sampling all three coins before play gives a lottery on legal contingent plans.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
Authors’ version of 13 December 2016, §6.3.3, Example 6.3.4, p. 128, second pair of matrices. The
text gives a fair opening and a second-round mixture of responding to the apparently greedy row
and playing fairly. Sampling the three coins in advance as a product law on plans is the encoding
here. -/
noncomputable def columnStrategy : StdSimplex ℝ ColumnPlan :=
  (coin.prod (coin.prod coin)).map fun bits =>
    (bits.1, fun a _ => if bits.2.1 then !a else bits.2.2)

private theorem sum_map_payoff {D P : Type*} [Fintype D] [Fintype P] (q : StdSimplex ℝ D)
    (draw : D → P) (f : P → ℝ) :
    ∑ x, (q.map draw).weights x * f x = ∑ d, q.weights d * f (draw d) := by
  classical
  rw [← Finsupp.sum_fintype _ (fun x a => a * f x) (by simp), StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul]), Finsupp.sum_fintype _ _ (by simp)]

private theorem row_against_plan (r : ℝ) (y : ColumnPlan) :
    ∑ x, rowStrategy.weights x * payoffMatrix r x y = 3 * r / 4 := by
  rw [rowStrategy, sum_map_payoff]
  obtain ⟨b, f⟩ := y
  cases b
  · cases h₀ : f false false <;> cases h₁ : f true false <;>
      simp [coin, payoffMatrix, hit, h₀, h₁] <;> ring
  · cases h₀ : f false true <;> cases h₁ : f true true <;>
      simp [coin, payoffMatrix, hit, h₀, h₁] <;> ring

/-- **The pooling strategy equalizes.** Against any lottery over full column plans, the
informed player's specified strategy has expected total payoff $3r/4$.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
Authors’ version of 13 December 2016, §6.3.3, Example 6.3.4, p. 128, gives the informed policy and
its guarantee for a unit reward. Exact equality against every opposing plan lottery and the
identity for all real reward multipliers are proved here. -/
theorem rowStrategy_equalizes (r : ℝ) (y : StdSimplex ℝ ColumnPlan) :
    bilinPayoff (payoffMatrix r) rowStrategy y = 3 * r / 4 := by
  rw [bilinPayoff_eq_right]
  simp_rw [row_against_plan, ← sum_mul, y.total_of_fintype, one_mul]

-- For a fixed opening rule, matching the state in the last round is never worse, even if
-- the original continuation used both publicly observed moves.
private theorem le_matchLast {r : ℝ} (hr : 0 ≤ r) (x : RowPlan) (y : ColumnPlan) :
    payoffMatrix r x y ≤ payoffMatrix r (matchLast x.1) y := by
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ r / 2)
  refine sum_le_sum fun s _ => add_le_add le_rfl ?_
  change hit s _ _ ≤ hit s s _
  unfold hit
  split_ifs <;> simp_all [matchLast]

private theorem column_against_matchLast (r : ℝ) (a : Bool → Bool) :
    ∑ y, columnStrategy.weights y * payoffMatrix r (matchLast a) y = 3 * r / 4 := by
  rw [columnStrategy, sum_map_payoff]
  cases h₀ : a false <;> cases h₁ : a true <;>
    simp [Fintype.sum_prod_type, StdSimplex.prod_apply, coin,
      payoffMatrix, matchLast, hit, h₀, h₁] <;> ring

/-- **The column strategy caps all deviations.** For $r\geq 0$, the informed player earns at
most $3r/4$ against the specified response lottery, even when randomizing over complete plans
with state-dependent opening moves and history-dependent continuations.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §6.3.3, Example 6.3.4, p. 128, for the unit-reward upper
bound; the nonnegative reward version is proved here. -/
theorem columnStrategy_caps {r : ℝ} (hr : 0 ≤ r) (x : StdSimplex ℝ RowPlan) :
    bilinPayoff (payoffMatrix r) x columnStrategy ≤ 3 * r / 4 := by
  rw [bilinPayoff_eq_left]
  calc _ ≤ ∑ a, x.weights a * (3 * r / 4) := by
          refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (x.weights_nonneg a)
          rw [← column_against_matchLast r a.1]
          exact sum_le_sum fun b _ => (mul_comm ..).le.trans
            (mul_le_mul_of_nonneg_left (le_matchLast hr a b) (columnStrategy.weights_nonneg b))
    _ = _ := by rw [← sum_mul, x.total_of_fintype, one_mul]

/-- **Two-round game value and optimal strategies.** For nonnegative reward $r$, the stated
lotteries form a Nash equilibrium in the zero-sum normal form and deliver $3r/4$ to the informed
player. Deviations range over every mixed contingent plan of the deviating player.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §6.3.3, Example 6.3.4, pp. 127–128, for the unit-reward
value and the two optimal strategies; the scaled saddle result is proved here. -/
theorem equilibrium_value {r : ℝ} (hr : 0 ≤ r) :
    IsBimatrixNash (payoffMatrix r) (fun a b => -payoffMatrix r a b) rowStrategy columnStrategy ∧
      bilinPayoff (payoffMatrix r) rowStrategy columnStrategy = 3 * r / 4 := by
  have neg (y : StdSimplex ℝ ColumnPlan) :
      bilinPayoff (fun a b => -payoffMatrix r a b) rowStrategy y =
        -bilinPayoff (payoffMatrix r) rowStrategy y := by
    simp [bilinPayoff, ← sum_neg_distrib]
  refine ⟨⟨fun x => (columnStrategy_caps hr x).trans_eq (rowStrategy_equalizes r _).symm,
    fun y => ?_⟩, rowStrategy_equalizes r _⟩
  rw [neg, neg, rowStrategy_equalizes, rowStrategy_equalizes]

/-- **The common security level.** The largest amount the informed player can guarantee and
the smallest cap the uninformed player can enforce are both $3r/4$ when $r\geq 0$. The guarantees
are against all opponent lotteries on complete contingent plans.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §6.3.3, Example 6.3.4, pp. 127–128, for the value at
unit reward; the attained security levels for general nonnegative rewards are proved here. -/
theorem security_value {r : ℝ} (hr : 0 ≤ r) :
    IsGreatest {v : ℝ | ∃ x, ∀ y, v ≤ bilinPayoff (payoffMatrix r) x y} (3 * r / 4) ∧
      IsLeast {v : ℝ | ∃ y, ∀ x, bilinPayoff (payoffMatrix r) x y ≤ v} (3 * r / 4) := by
  constructor
  · refine ⟨⟨rowStrategy, fun y => (rowStrategy_equalizes r y).ge⟩, ?_⟩
    rintro _ ⟨x, hx⟩
    exact (hx columnStrategy).trans (columnStrategy_caps hr x)
  · refine ⟨⟨columnStrategy, columnStrategy_caps hr⟩, ?_⟩
    rintro _ ⟨y, hy⟩
    exact (rowStrategy_equalizes r y).ge.trans (hy rowStrategy)

end MathlibExt.GameTheory.TwoStagePrivateState
