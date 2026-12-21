/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.TwoByTwo
public import MathlibExt.GameTheory.CorrelatedEquilibrium
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Aid and job search in the welfare game

The row player chooses whether to give aid and the column player chooses whether to try for a
job. These are actions taken with the same known payoff table, not reports about private types.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.11, p. 96, gives the two payoff matrices and
asks for Nash equilibria. The solution and the analysis with recommendations are proved here.
-/

@[expose] public noncomputable section

namespace MathlibExt.GameTheory.WelfareGame

open Convexity TwoByTwo LemkeHowsonWanted CorrelatedEquilibrium NoRegretDynamics

/-- **Net payoffs for the aid and search choices.**
The row actions are aid and no aid, in that order, and the column actions are try and do not
try. In each pair the agency's payoff is first. The aid row is $((3,2),(-1,3))$ and the no-aid
row is $((-1,1),(0,0))$. Both players maximize their own real-valued payoff.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.11, p. 96, displays these entries and asks
for Nash equilibria; the zero-based indexing convention is used here. -/
def table : Fin 2 → Fin 2 → ℝ × ℝ := ![![(3, 2), (-1, 3)], ![(-1, 1), (0, 0)]]

local notation "A" => (fun i j => Prod.fst (table i j))
local notation "B" => (fun i j => Prod.snd (table i j))

private lemma complement (x : StdSimplex ℝ (Fin 2)) : x.weights 1 = 1 - x.weights 0 := by
  linarith [x.total_fin_two]

/-- **Gains from changing the aid or search probability.**
For the welfare matrix with rows aid and no aid and columns try and do not try, let $p$ be
the probability of aid and $q$ the independent probability of trying. Replacing $p$ by any
$t\in[0,1]$ gains $(t-p)(5q-1)$ for the agency; replacing $q$ by any $t\in[0,1]$ gains
$(t-q)(1-2p)$ for the applicant. The pairs of payoffs in row order are $(3,2),(-1,3)$ and
$(-1,1),(0,0)$. The same expressions apply at the probability endpoints.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.11, p. 96, asks for Nash equilibria of the
displayed game. The mixed-deviation formulas are calculated here. -/
theorem deviation_gains (x y t : StdSimplex ℝ (Fin 2)) :
    bilinPayoff A t y - bilinPayoff A x y = (t.weights 0 - x.weights 0) * (5 * y.weights 0 - 1) ∧
    bilinPayoff B x t - bilinPayoff B x y =
      (t.weights 0 - y.weights 0) * (1 - 2 * x.weights 0) := by
  constructor <;> simp [bilinPayoff, Fin.sum_univ_two, complement, table] <;> ring

/-- **The unique independent Nash equilibrium in the welfare game.**
In the aid versus job-search matrix game the ordered payoffs, by rows, are $(3,2),(-1,3)$
and $(-1,1),(0,0)$. For any independent mixed choices, the players have no profitable
unilateral mixed change precisely when aid has probability $1/2$ and trying has probability
$1/5$. Thus neither a pure profile nor a profile with just one player randomizing is Nash.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.11, p. 96, asks for the Nash equilibria;
the probabilities, uniqueness and exclusion of boundary profiles are proved here. -/
theorem nash_iff (x y : StdSimplex ℝ (Fin 2)) : IsBimatrixNash A B x y ↔
    x.weights 0 = 1 / 2 ∧ y.weights 0 = 1 / 5 := by
  have h := isBimatrixNash_iff_of_crossing A B x y (by norm_num [rowGap, table])
    (by norm_num [colGap, table])
  norm_num [rowGap, colGap, table] at h ⊢
  exact h

/-- **Costs for the recommendation form of the welfare game.**
A pure profile specifies two actions indexed by zero or one: the agency's aid decision first,
then the applicant's search decision, with zero denoting aid or try respectively. For either
player, define cost as minus that player's displayed payoff. Thus the cost saved by switching
action equals the gain in that player's original payoff, without changing the other's action.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.11, p. 96, gives payoffs to maximize and
asks for Nash equilibria. The cost encoding for recommendations is defined here. -/
def cost (i : Fin 2) (s : Fin 2 → Fin 2) : ℝ :=
  if i = 0 then -(table (s 0) (s 1)).1 else -(table (s 0) (s 1)).2

private lemma four (f : (Fin 2 → Fin 2) → ℝ) : (∑ s, f s) =
    f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, piFinTwoEquiv_symm_apply]; rw [← add_assoc]; rfl

private def gain (d : (Fin 2 → Fin 2) → ℝ) (i j k : Fin 2) : ℝ :=
  ∑ s, d s * switchGain cost i j k s

private lemma eval_gain (d : (Fin 2 → Fin 2) → ℝ) (i j k : Fin 2) : gain d i j k =
    if j = k then 0 else if i = 0 then
      (if j = 0 then d ![0, 1] - 4 * d ![0, 0] else 4 * d ![1, 0] - d ![1, 1])
    else (if j = 0 then d ![0, 0] - d ![1, 0] else d ![1, 1] - d ![0, 1]) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [gain, four, switchGain, cost, table, Function.update] <;> ring

/-- **Obedience constraints on the four joint probabilities.**
Let $a,b,c,d$ be the real weights on (aid, try), (aid, idle), (no aid, try), (no aid, idle).
The payoffs are $(3,2)$ or $(-1,3)$ when aid is given, and $(-1,1)$ or $(0,0)$ otherwise.
The weights describe a correlated equilibrium exactly when they form a probability
distribution and satisfy $b\le4a$, $4c\le d$, $a\le c$, and $d\le b$. A player
observes only their recommended action. The constraints compare obeying it with switching,
and make no assumption that any given recommendation has positive probability.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.11, p. 96, asks for Nash equilibria, not for
correlated equilibria. The four obedience inequalities for its matrix are derived here. -/
theorem correlated_iff_obedience (d : (Fin 2 → Fin 2) → ℝ) : IsCorrelatedEq cost d 0 ↔
    IsDistribution d ∧ d ![0, 1] ≤ 4 * d ![0, 0] ∧ 4 * d ![1, 0] ≤ d ![1, 1] ∧
      d ![0, 0] ≤ d ![1, 0] ∧ d ![1, 1] ≤ d ![0, 1] := by
  change (IsDistribution d ∧ ∀ i j k, gain d i j k ≤ 0) ↔ _
  simp only [eval_gain, Fin.forall_fin_succ, Fin.isValue, Fin.succ_zero_eq_one]
  simp; tauto

/-- **Recommendations cannot change the welfare game's equilibrium law.**
Consider any real weights on the four action pairs of the two-player welfare game. Put aid
first in the row order and trying first in the column order. The agency and applicant receive
$(3,2),(-1,3)$ on the aid row and $(-1,1),(0,0)$ on the no-aid row. The weights form a correlated
equilibrium exactly when their rows are $(1/10,2/5)$ and $(1/10,2/5)$. This is the independent
law with aid probability $1/2$ and search probability $1/5$; no other joint law is obedient.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.11, p. 96, asks only for Nash equilibria.
The uniqueness result for unrestricted recommendation distributions is proved here. -/
theorem correlated_iff (d : (Fin 2 → Fin 2) → ℝ) : IsCorrelatedEq cost d 0 ↔
    d ![0, 0] = 1 / 10 ∧ d ![0, 1] = 2 / 5 ∧ d ![1, 0] = 1 / 10 ∧ d ![1, 1] = 2 / 5 := by
  rw [correlated_iff_obedience]
  constructor
  · rintro ⟨dist, h₁, h₂, h₃, h₄⟩
    have sum := dist.2; rw [four] at sum
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨ha, hb, hc, hd⟩
    have hpos (s : Fin 2 → Fin 2) : 0 ≤ d s := by
      have eq : s = ![s 0, s 1] := by funext i; fin_cases i <;> rfl
      rw [eq]; generalize s 0 = i; generalize s 1 = j
      fin_cases i <;> fin_cases j <;> norm_num [ha, hb, hc, hd]
    exact ⟨⟨hpos, by rw [four, ha, hb, hc, hd]; norm_num⟩, by rw [ha, hb]; norm_num,
      by rw [hc, hd]; norm_num, by rw [ha, hc], by rw [hd, hb]⟩

/-- **Expected payoffs under obedient recommendations.**
In the welfare game the payoff pairs for aid are $(3,2)$ on trying and $(-1,3)$ on idling;
without aid they are $(-1,1)$ and $(0,0)$. Under any correlated equilibrium, including the
independent Nash equilibrium, the agency's expected payoff is $-1/5$ and the applicant's is
$3/2$. These are separate payoffs, not transfers required to sum to zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.11, p. 96, asks for Nash equilibria using its
payoff table. Both expected values and their validity under recommendations are proved here. -/
theorem obedient_payoffs {d : (Fin 2 → Fin 2) → ℝ} (h : IsCorrelatedEq cost d 0) :
    (∑ s, d s * (table (s 0) (s 1)).1) = -(1 / 5) ∧
    (∑ s, d s * (table (s 0) (s 1)).2) = 3 / 2 := by
  obtain ⟨ha, hb, hc, hd⟩ := (correlated_iff d).mp h
  constructor <;> rw [four] <;> norm_num [table, ha, hb, hc, hd]

/-- **Unrestricted joint payoff optimum in the welfare game.**
For any probability law on the aid and search action pairs, add the payoffs and take their
expectation. Aid with search yields five points in total, aid alone yields two, and both
no-aid outcomes yield zero. The expected total is at most five and equals five exactly when aid
and trying occur together with probability one. This compares all laws, without requiring
players to obey recommendations; an obedient law instead gives a total of $13/10$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.11, p. 96, gives the payoff table and asks
for Nash equilibria. The sum-of-payoffs objective and its maximizing law are analyzed here. -/
theorem total_optimum {d : (Fin 2 → Fin 2) → ℝ} (h : IsDistribution d) :
    let W := ∑ s, d s * ((table (s 0) (s 1)).1 + (table (s 0) (s 1)).2)
    W ≤ 5 ∧ (W = 5 ↔ d ![0, 0] = 1) ∧ (IsCorrelatedEq cost d 0 → W = 13 / 10) := by
  dsimp only
  rw [four]
  norm_num [table]
  have sum := h.2; rw [four] at sum
  have b := h.1 ![0, 1]; have c := h.1 ![1, 0]; have e := h.1 ![1, 1]
  refine ⟨by linarith, ⟨fun _ => by linarith, fun _ => by linarith⟩, fun ce => ?_⟩
  obtain ⟨ha, hb, _, _⟩ := (correlated_iff d).mp ce
  rw [ha, hb]; norm_num

end MathlibExt.GameTheory.WelfareGame
