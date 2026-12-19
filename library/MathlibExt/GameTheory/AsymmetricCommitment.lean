/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.StackelbergCommitment
public import MathlibExt.GameTheory.TwoByTwo
import Mathlib.Tactic

/-!
# Who commits in the asymmetric two-by-two game?

The follower observes the leader's lottery, not the realized action. At indifference, choosing
a reply favorable to the leader and guaranteeing a payoff against every best reply are different.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.6, p. 95, asks for a unique mixed equilibrium
and a comparison of the followers' returns. Appendix D, p. 351, solves the simultaneous game
and considers strict perturbations of the commitments. The two exact tie conventions, optima
and nonattainment statements are proved here.

At the optimistic commitments the follower's returns, $10/21$ and $2$, are its simultaneous Nash
payoffs (`nash`, `best_response_bounds`); along the strict perturbations the follower does
strictly better than these (`perturbations`); and the favorable-tie maxima $86/21$ and $10/3$
(`optimistic`) are the suprema of the pessimistic guarantee sets (`pessimistic`).
-/

@[expose] public section

namespace MathlibExt.GameTheory.AsymmetricCommitment

open Convexity LemkeHowsonWanted TwoByTwo Set

/-- **Payoffs in the asymmetric commitment exercise.**
The players have two actions each. The first index selects the row $A$ or $B$ and the second
the column $C$ or $D$, in that order. In row $A$ the two possible payoff pairs are $(6,-10)$
and $(0,10)$; in row $B$ they are $(4,1)$ and $(1,0)$. A true flag gives the row payoff, a
false flag the column payoff. Both players maximize their own payoff.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.6, p. 95, and its solution in Appendix D, p. 351, give the two
payoffs for each pure profile. The flag and zero-based action indices are notation used here. -/
def matrix (row : Bool) : Fin 2 → Fin 2 → ℝ :=
  if row then ![![6, 0], ![4, 1]] else ![![-10, 10], ![1, 0]]

private abbrev Mix := StdSimplex ℝ (Fin 2)
private abbrev A := matrix true
private abbrev B := matrix false
private abbrev p (x : Mix) := x.weights 0
private noncomputable abbrev U := bilinPayoff A
private noncomputable abbrev V := bilinPayoff B
private abbrev rowBest (x y : Mix) := ∀ z : Mix, U z y ≤ U x y
private abbrev colBest (x y : Mix) := ∀ z : Mix, V x z ≤ V x y
private noncomputable def mix (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) := firstProbEquiv.symm ⟨v, hv⟩
private theorem first (v : ℝ) (hv) : p (mix v hv) = v := by simp [mix, p]
private theorem lo (x : Mix) : 0 ≤ p x := x.nonneg 0
private theorem hi (x : Mix) : p x ≤ 1 := x.weights_apply_le_one 0

private theorem forms (x y : Mix) : U x y = 1 + 3 * p y - p x + 3 * p x * p y ∧
    V x y = 10 * p x + p y - 21 * p x * p y := by
  have sec (z : Mix) : z.weights 1 = 1 - p z := by linarith [z.total_fin_two]
  simp [U, V, bilinPayoff, A, B, matrix, Fin.sum_univ_two, sec, p]; constructor <;> ring

private theorem linear_best (f : Mix → ℝ) (x : Mix) (s : ℝ)
    (h : ∀ z, f z - f x = (p z - p x) * s) :
    (∀ z, f z ≤ f x) ↔ (0 < s → p x = 1) ∧ (s < 0 → p x = 0) := by
  constructor
  · intro H; constructor
    · intro hs; by_contra hn
      let z := mix 1 (by constructor <;> norm_num)
      have hz : p z = 1 := first ..
      have he := h z; have hw := H z; rw [hz] at he
      linarith only [he, hw, mul_pos (sub_pos.mpr (lt_of_le_of_ne (hi x) hn)) hs]
    · intro hs; by_contra hn
      let z := mix 0 (by constructor <;> norm_num)
      have hz : p z = 0 := first ..
      have he := h z; have hw := H z; rw [hz] at he
      have hp := lt_of_le_of_ne (lo x) (Ne.symm hn)
      nlinarith only [he, hw, mul_pos hp (neg_pos.mpr hs)]
  · rintro ⟨hl, hr⟩ z; apply sub_nonpos.mp; rw [h]
    rcases lt_trichotomy s 0 with h | rfl | h
    · rw [hr h, sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos (lo z) h.le
    · simp
    · rw [hl h]; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hi z)) h.le

private theorem row_br (x y : Mix) : rowBest x y ↔
    (1 / 3 < p y → p x = 1) ∧ (p y < 1 / 3 → p x = 0) := by
  have h := linear_best (fun z => U z y) x (3 * p y - 1) (fun z => by
    rw [(forms ..).1, (forms ..).1]; ring)
  exact h.trans (by constructor <;> rintro ⟨a, b⟩ <;>
    exact ⟨fun hh => a (by linarith), fun hh => b (by linarith)⟩)

private theorem col_br (x y : Mix) : colBest x y ↔
    (p x < 1 / 21 → p y = 1) ∧ (1 / 21 < p x → p y = 0) := by
  have h := linear_best (V x) y (1 - 21 * p x) (fun z => by rw [(forms ..).2, (forms ..).2]; ring)
  exact h.trans (by constructor <;> rintro ⟨a, b⟩ <;>
    exact ⟨fun hh => a (by linarith), fun hh => b (by linarith)⟩)

/-- **Follower choices at and away from indifference.**
For independent lotteries in the specified asymmetric game, let $p$ be the row probability of
$A$ and $q$ the column probability of $C$. Following a column commitment, row best responds
over all lotteries exactly when it plays $A$ surely for $q>1/3$ and $B$ surely for $q<1/3$.
Following a row commitment, column best responds exactly when it plays $C$ surely for $p<1/21$
and $D$ surely for $p>1/21$. At either threshold all corresponding follower lotteries qualify.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.6, p. 95, asks for the Nash and commitment comparisons. Appendix D,
p. 351, gives the two expected-payoff expressions, identifies the mixed equilibrium and uses
one strict perturbation in each role. The full best-response correspondences are proved here. -/
theorem follower_iff (x y : StdSimplex ℝ (Fin 2)) :
    ((∀ z, bilinPayoff (matrix true) z y ≤ bilinPayoff (matrix true) x y) ↔
      (1 / 3 < y.weights 0 → x.weights 0 = 1) ∧ (y.weights 0 < 1 / 3 → x.weights 0 = 0)) ∧
    ((∀ z, bilinPayoff (matrix false) x z ≤ bilinPayoff (matrix false) x y) ↔
      (x.weights 0 < 1 / 21 → y.weights 0 = 1) ∧ (1 / 21 < x.weights 0 → y.weights 0 = 0)) :=
  ⟨row_br x y, col_br x y⟩

/-- **Unique independent equilibrium and its two payoffs.**
Let $p$ be the row player's probability of $A$, and $q$ the column player's probability of
$C$, under independent real lotteries in the specified asymmetric game. A Nash equilibrium
requires and suffices that $p=1/21$ and $q=1/3$. At those probabilities the returns are
$2$ to row and $10/21$ to column; no pure profile is Nash.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.6, p. 95, asks to show that the game has a unique mixed Nash
equilibrium and no pure one; the solution in Appendix D, p. 351, gives both probabilities and
both payoffs. -/
theorem nash (x y : StdSimplex ℝ (Fin 2)) :
    (IsBimatrixNash (matrix true) (matrix false) x y ↔ x.weights 0 = 1 / 21 ∧ y.weights 0 = 1 / 3) ∧
    (IsBimatrixNash (matrix true) (matrix false) x y →
      bilinPayoff (matrix true) x y = 2 ∧ bilinPayoff (matrix false) x y = 10 / 21) := by
  have eq : IsBimatrixNash A B x y ↔ p x = 1 / 21 ∧ p y = 1 / 3 := by
    have h := isBimatrixNash_iff_of_crossing A B x y
    norm_num [A, B, matrix, rowGap, colGap, p] at h ⊢; exact h
  refine ⟨eq, fun hn => ?_⟩
  obtain ⟨hx, hy⟩ := eq.mp hn
  change U x y = 2 ∧ V x y = 10 / 21
  rw [(forms ..).1, (forms ..).2, hx, hy]; norm_num

private theorem row_bound {x y : Mix} (h : colBest x y) :
    U x y ≤ 86 / 21 ∧ (U x y = 86 / 21 ↔ p x = 1 / 21 ∧ p y = 1) := by
  have br := (col_br ..).mp h; rw [(forms ..).1]
  rcases lt_trichotomy (p x) (1 / 21) with hp | hp | hp
  · rw [br.1 hp]; exact ⟨by linarith, by constructor <;> intro he <;> grind⟩
  · rw [hp]; have := hi y; exact ⟨by grind, by constructor <;> intro he <;> grind⟩
  · rw [br.2 hp]; have := lo x; exact ⟨by grind, by constructor <;> intro he <;> grind⟩

private theorem col_bound {x y : Mix} (h : rowBest x y) :
    V x y ≤ 10 / 3 ∧ (V x y = 10 / 3 ↔ p y = 1 / 3 ∧ p x = 1) := by
  have br := (row_br ..).mp h; rw [(forms ..).2]
  rcases lt_trichotomy (p y) (1 / 3) with hq | hq | hq
  · rw [br.2 hq]; have := hi y; exact ⟨by grind, by constructor <;> intro he <;> grind⟩
  · rw [hq]; have := hi x; exact ⟨by grind, by constructor <;> intro he <;> grind⟩
  · rw [br.1 hq]; exact ⟨by grind, by constructor <;> intro he <;> grind⟩

/-- **Exactly which best-response pairs attain the optimistic values.**
In the exercise game let $p,q$ be the independent probabilities of $A,C$. If row publicly
commits and column maximizes its own return over all mixed replies, row receives at most
$86/21$, with equality exactly at $(p,q)=(1/21,1)$. If column commits and row best responds,
column receives at most $10/3$, with equality exactly at $(p,q)=(1,1/3)$. At each maximizing
pair the follower gets $10/21$ and $2$ respectively.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.6, p. 95, asks to show that in both commitment pairs the player
who did not commit still gets its Nash payoff. Appendix D, p. 351, gives the Nash payoffs and
perturbs the leader's probabilities to force pure replies. The exact bounds $86/21$ and $10/3$
and their equality cases are derived here. -/
theorem best_response_bounds (x y : StdSimplex ℝ (Fin 2)) :
    ((∀ z, bilinPayoff (matrix false) x z ≤ bilinPayoff (matrix false) x y) →
      bilinPayoff (matrix true) x y ≤ 86 / 21 ∧
      (bilinPayoff (matrix true) x y = 86 / 21 ↔ x.weights 0 = 1 / 21 ∧ y.weights 0 = 1) ∧
      (bilinPayoff (matrix true) x y = 86 / 21 → bilinPayoff (matrix false) x y = 10 / 21)) ∧
    ((∀ z, bilinPayoff (matrix true) z y ≤ bilinPayoff (matrix true) x y) →
      bilinPayoff (matrix false) x y ≤ 10 / 3 ∧
      (bilinPayoff (matrix false) x y = 10 / 3 ↔ y.weights 0 = 1 / 3 ∧ x.weights 0 = 1) ∧
      (bilinPayoff (matrix false) x y = 10 / 3 → bilinPayoff (matrix true) x y = 2)) := by
  constructor
  · intro h; obtain ⟨hb, he⟩ := row_bound h
    exact ⟨hb, he, fun eq => by
      obtain ⟨hp, hq⟩ := he.mp eq; change V x y = _
      rw [(forms x y).2, hp, hq]; norm_num⟩
  · intro h; obtain ⟨hb, he⟩ := col_bound h
    exact ⟨hb, he, fun eq => by
      obtain ⟨hq, hp⟩ := he.mp eq; change U x y = _
      rw [(forms x y).1, hp, hq]; norm_num⟩

private theorem pure_reply (D : Fin 2 → Fin 2 → ℝ) (x : Mix) (j : Fin 2) :
    j ∈ bestResponses₂ D x ↔ ∀ z : Mix, bilinPayoff D x z ≤ bilinPayoff D x (.single j) := by
  simp only [bestResponses₂, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro H z; rw [bilinPayoff_single_right, bilinPayoff_eq_right]
    calc _ ≤ ∑ k, z.weights k * (∑ i, x.weights i * D i j) :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (H k) (z.nonneg k)
         _ = _ := by rw [← Finset.sum_mul, z.total_of_fintype, one_mul]
  · intro H k; simpa only [bilinPayoff_single_right] using H (.single k)

private theorem transpose_pay (D : Fin 2 → Fin 2 → ℝ) (x y : Mix) :
    bilinPayoff (Function.swap D) y x = bilinPayoff D x y := by
  simp only [bilinPayoff, Function.swap, Fin.sum_univ_two]; ring

/-- **Attained commitment maxima with favorable tie-breaking.**
Either player may commit publicly to a lottery in the specified two-by-two game. The follower
sees the lottery, not its sampled action, and chooses a pure best response. With ties resolved
in the leader's favor the greatest feasible leader payoff is $86/21$ for row and $10/3$ for
column. The latter calculation interchanges the roles of the players, not their payoffs.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.6, p. 95, asks about each player's commitment and the other
player's return. Appendix D, p. 351, uses strictly displaced probabilities. Both attained
maxima over best replies under favorable tie-breaking are proved here. -/
theorem optimistic : IsGreatest (commitmentPayoffs (matrix true) (matrix false)) (86 / 21) ∧
    IsGreatest (commitmentPayoffs (Function.swap (matrix false)) (Function.swap (matrix true)))
      (10 / 3) := by
  have hs : p (.single 0) = 1 := by simp [p, StdSimplex.weights_single]
  constructor
  · let x := mix (1 / 21) (by constructor <;> norm_num)
    have hx : p x = 1 / 21 := first ..
    have hb : colBest x (.single 0) := (col_br ..).mpr (by rw [hx]; norm_num)
    exact ⟨⟨x, 0, (pure_reply ..).mpr hb, (row_bound hb).2.mpr ⟨hx, hs⟩⟩,
      fun v ⟨w, j, hj, he⟩ => he ▸ (row_bound ((pure_reply ..).mp hj)).1⟩
  · let y := mix (1 / 3) (by constructor <;> norm_num)
    have hy : p y = 1 / 3 := first ..
    have hb : rowBest (.single 0) y := (row_br ..).mpr (by rw [hy]; norm_num)
    constructor
    · refine ⟨y, 0, (pure_reply ..).mpr ?_, ?_⟩
      · simpa only [transpose_pay] using hb
      · rw [transpose_pay]; exact (col_bound hb).2.mpr ⟨hy, hs⟩
    · rintro v ⟨w, j, hj, rfl⟩; have hh := (pure_reply ..).mp hj
      simp only [transpose_pay] at hh ⊢; exact (col_bound hh).1

/-- **Leader guarantees when ties may go against the leader.**
In the specified two-player game, for a Boolean role flag (true for row) this set contains a
real number $v$ precisely when one public leader lottery secures at least $v$ against every
mixed best response of the other player. Best responses compare the follower's own expected
payoff with every other follower lottery. The follower does not observe a sampled action.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.6, p. 95, asks for the commitment comparison and Appendix D,
p. 351, gives perturbations forcing a reply. This all-best-replies guarantee set is defined
here, not supplied as a tie convention in the exercise. -/
def guarantees (rowLeads : Bool) : Set ℝ := if rowLeads then
  {v | ∃ x : StdSimplex ℝ (Fin 2), ∀ y, (∀ z, bilinPayoff (matrix false) x z ≤
    bilinPayoff (matrix false) x y) → v ≤ bilinPayoff (matrix true) x y}
  else {v | ∃ y : StdSimplex ℝ (Fin 2), ∀ x, (∀ z, bilinPayoff (matrix true) z y ≤
    bilinPayoff (matrix true) x y) → v ≤ bilinPayoff (matrix false) x y}

/-- **Exact payoffs along the strict commitment perturbations.**
Write $p,q$ for the probabilities of $A,C$ in the row and column lotteries. If row commits
to $p=1/21-e$ with $e>0$ and column best responds, then $q=1$ and the row and column returns
are $86/21-2e$ and $10/21+11e$. If column commits to $q=1/3+e$ with $e>0$ and row best responds,
then $p=1$ and the returns in row-column order are $2+6e$ and $10/3-20e$. Each assertion is
conditional on the committed probability belonging to a lottery. Since $e>0$, the follower's
return exceeds $10/21$, respectively $2$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.6, p. 95, and Appendix D, p. 351. The sketch gives these directions
of perturbation, the induced pure replies, and strict follower gains. The first path
and the second path’s row return are given there; the exact identities, in particular the
column leader’s own coefficient, are checked here from the matrix. -/
theorem perturbations (x y : StdSimplex ℝ (Fin 2)) (e : ℝ) (he : 0 < e) :
    (x.weights 0 = 1 / 21 - e →
      (∀ z, bilinPayoff (matrix false) x z ≤ bilinPayoff (matrix false) x y) →
      y.weights 0 = 1 ∧ bilinPayoff (matrix true) x y = 86 / 21 - 2 * e ∧
      bilinPayoff (matrix false) x y = 10 / 21 + 11 * e) ∧
    (y.weights 0 = 1 / 3 + e →
      (∀ z, bilinPayoff (matrix true) z y ≤ bilinPayoff (matrix true) x y) →
      x.weights 0 = 1 ∧ bilinPayoff (matrix true) x y = 2 + 6 * e ∧
      bilinPayoff (matrix false) x y = 10 / 3 - 20 * e) := by
  constructor
  · intro hp h; change p x = _ at hp
    have hq := ((col_br ..).mp h).1 (by linarith : p x < 1 / 21)
    refine ⟨hq, ?_⟩; change U x y = _ ∧ V x y = _
    rw [(forms ..).1, (forms ..).2, hp, hq]; constructor <;> ring
  · intro hq h; change p y = _ at hq
    have hp := ((row_br ..).mp h).1 (by linarith : 1 / 3 < p y)
    refine ⟨hp, ?_⟩; change U x y = _ ∧ V x y = _
    rw [(forms ..).1, (forms ..).2, hp, hq]; constructor <;> ring

/-- **Both pessimistic commitment suprema are unattained.**
For the exercise game, the set of real returns that row can guarantee against every mixed
best reply to its commitment is the open ray below $86/21$. With column committing, it is the
open ray below $10/3$. So $86/21$ and $10/3$ are the least upper bounds of these sets and are
not attained. All smaller bounds, including negative ones, are guaranteed by some lottery.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.6, p. 95, asks about follower returns, and Appendix D, p. 351,
illustrates strict commitments near the Nash probabilities. The open rays, their exact suprema,
and nonattainment under adverse ties are proved here. -/
theorem pessimistic : guarantees true = Iio (86 / 21) ∧ guarantees false = Iio (10 / 3) := by
  let z := mix 0 (by constructor <;> norm_num)
  let w := mix 1 (by constructor <;> norm_num)
  have hz : p z = 0 := first ..
  have hw : p w = 1 := first ..
  constructor
  · ext v; change (∃ x : Mix, ∀ y, colBest x y → v ≤ U x y) ↔ v < 86 / 21
    constructor
    · rintro ⟨x, h⟩; by_cases hx : p x < 1 / 21
      · have hb : colBest x w := (col_br ..).mpr ⟨fun _ => hw, fun hh => by linarith⟩
        have hh := h w hb; rw [(forms ..).1, hw] at hh; linarith
      · have hb : colBest x z := (col_br ..).mpr ⟨fun hh => (hx hh).elim, fun _ => hz⟩
        have hh := h z hb; rw [(forms ..).1, hz] at hh; linarith [lo x]
    · intro hv; let e := min (1 / 42 : ℝ) ((86 / 21 - v) / 4)
      have he : 0 < e := lt_min (by norm_num) (by linarith)
      have h₁ : e ≤ 1 / 42 := min_le_left ..
      have h₂ : e ≤ (86 / 21 - v) / 4 := min_le_right ..
      let x := mix (1 / 21 - e) (by constructor <;> linarith)
      have hx : p x = 1 / 21 - e := first ..
      refine ⟨x, fun y h => ?_⟩; have hp := ((perturbations x y e he).1 hx h).2.1
      change _ ≤ bilinPayoff (matrix true) x y; linarith
  · ext v; change (∃ y : Mix, ∀ x, rowBest x y → v ≤ V x y) ↔ v < 10 / 3
    constructor
    · rintro ⟨y, h⟩; by_cases hy : 1 / 3 < p y
      · have hb : rowBest w y := (row_br ..).mpr ⟨fun _ => hw, fun hh => by linarith⟩
        have hh := h w hb; rw [(forms ..).2, hw] at hh; linarith
      · have hb : rowBest z y := (row_br ..).mpr ⟨fun hh => (hy hh).elim, fun _ => hz⟩
        have hh := h z hb; rw [(forms ..).2, hz] at hh; linarith [hi y]
    · intro hv; let e := min (1 / 3 : ℝ) ((10 / 3 - v) / 40)
      have he : 0 < e := lt_min (by norm_num) (by linarith)
      have h₁ : e ≤ 1 / 3 := min_le_left ..
      have h₂ : e ≤ (10 / 3 - v) / 40 := min_le_right ..
      let y := mix (1 / 3 + e) (by constructor <;> linarith)
      have hy : p y = 1 / 3 + e := first ..
      refine ⟨y, fun x h => ?_⟩; have hp := ((perturbations x y e he).2 hy h).2.2
      change _ ≤ bilinPayoff (matrix false) x y; linarith

end MathlibExt.GameTheory.AsymmetricCommitment
