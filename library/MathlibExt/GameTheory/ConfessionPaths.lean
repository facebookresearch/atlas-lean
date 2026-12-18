/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FiniteRepeatedPrisonersDilemma
public import MathlibExt.GameTheory.NormalForm
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Equilibrium paths and dominance in a finite prisoner's dilemma

An action chosen in one simultaneous round and a plan prescribing an action after each public
history have different deviation tests. In particular an opponent can condition tomorrow's
action on today's observed play.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Example 4.1.1, pp. 74–75, and Exercise 4.4, p. 95.
The exercise asks for dominance of confessing each round under a finite sum of payoffs. The
public-history counterexample, pure Nash path theorem and off-path distinction are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.ConfessionPaths

open FiniteRepetition EvolutionaryGame RepeatedPrisonersDilemma

private abbrev H := History (fun _ : Fin 2 => Bool)
private abbrev P := Profile (fun _ : Fin 2 => Bool)
private abbrev D : Fin 2 → Bool := fun _ => false
private abbrev G (g : Payoffs) := symmetricGame g.stage

/-- **Executed sequence of joint actions.**
For two players with Boolean actions, a pure plan prescribes an action after each public history.
Given a pair of plans, an initial history $h$ (newest joint move first) and a natural number $n$
of rounds still to play, record the next $n$ joint moves in chronological order. Each joint move
is observed before the next round. False denotes confession and true denotes silence.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.4, p. 95, asks about finite repetition; §6.4, p. 129, describes
publicly revealed joint actions. The chronological trace for contingent plans is defined here. -/
def trace (σ : Profile (fun _ : Fin 2 => Bool)) : ℕ → History (fun _ : Fin 2 => Bool) →
    List (Fin 2 → Bool)
  | 0, _ => []
  | n + 1, h => play σ h :: trace σ n (play σ h :: h)

private abbrev OptimalFrom (g : Payoffs) (σ : P) (n : ℕ) (h : H) :=
  ∀ (i : Fin 2) (τ : H → Bool), contPayoff (G g) (Function.update σ i τ) i n h ≤
    contPayoff (G g) σ i n h

-- Any deviation at the successor can be spliced after the very same first joint move.
private theorem reached {g : Payoffs} {σ : P} {n : ℕ} {h : H} (hn : OptimalFrom g σ (n + 1) h) :
    OptimalFrom g σ n (play σ h :: h) := by
  intro i τ
  let ψ : H → Bool := fun k => if k.length = h.length then σ i h else τ k
  have same : play (Function.update σ i ψ) h = play σ h := by
    have hψ : ψ h = (play σ h) i := by simp [ψ, play]
    rw [play_update, hψ, Function.update_eq_self]
  have he := hn i ψ
  rw [contPayoff_succ, contPayoff_succ, same] at he
  refine le_trans (le_of_eq ?_) (le_of_add_le_add_left he)
  apply contPayoff_congr; intro k hk
  have hne : k.length ≠ h.length := by simp only [List.length_cons] at hk; omega
  simp only [play_update, ψ, ite_eq_right hne]

private theorem stage_pay (g : Payoffs) (a : Fin 2 → Bool) (i : Fin 2) :
    (G g).payoff i a = g.stage (a i) (a (1 - i)) := by fin_cases i <;> rfl

private theorem after_defect (g : Payoffs) (hPT : g.punishment ≤ g.temptation)
    (σ : P) (i : Fin 2) (n : ℕ) (h : H) : (n : ℝ) * g.punishment ≤
    contPayoff (G g) (Function.update σ i (fun _ => false)) i n h := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    rw [contPayoff_succ, Nat.cast_succ, add_mul, one_mul, add_comm]
    apply add_le_add _ (ih _); rw [play_update]
    rw [stage_pay, Function.update_self]
    cases (Function.update (play σ h) i false) (1 - i)
    · exact le_rfl
    · exact hPT

private theorem path_and_pay (g : Payoffs) (hRT : g.reward < g.temptation)
    (hSP : g.sucker < g.punishment) (hPT : g.punishment ≤ g.temptation)
    (σ : P) (n : ℕ) (h : H) (hn : OptimalFrom g σ n h) :
    trace σ n h = List.replicate n D ∧ ∀ i, contPayoff (G g) σ i n h = n * g.punishment := by
  induction n generalizing h with
  | zero => simp [trace]
  | succ n ih =>
    obtain ⟨ht, hp⟩ := ih _ (reached hn)
    have hall (i : Fin 2) : σ i h = false := by
      by_contra hc
      have diff := g.isStrictlyDominant_false hRT hSP i (play σ h) (σ i h) hc
      change (G g).payoff i (Function.update (play σ h) i ((play σ h) i)) < _ at diff
      rw [Function.update_eq_self] at diff
      have dev := hn i (fun _ => false)
      rw [contPayoff_succ, contPayoff_succ, hp] at dev
      have floor := after_defect g hPT σ i n (play (Function.update σ i (fun _ => false)) h :: h)
      rw [play_update] at dev floor
      linarith
    have curr : play σ h = D := funext hall
    refine ⟨by rw [trace, ht, curr, List.replicate_succ], fun i => ?_⟩
    rw [contPayoff_succ, hp, curr, Nat.cast_succ, add_mul, one_mul]
    have stage : (G g).payoff i D = g.punishment := by fin_cases i <;> rfl
    rw [stage, add_comm]

/-- **Every pure Nash path consists of mutual defection.**
Two players repeat a symmetric prisoner's dilemma for a known finite horizon $N$, including
zero. Let $T,R,P,S$ be their real temptation, reward, punishment and sucker payoffs. Assume
$R<T$, $S<P$ and $P\le T$. The players choose simultaneous actions after every public history
and sum their round payoffs. If neither can gain at the root by changing its entire pure plan,
the realized trace has $N$ mutual defections, and each player's total payoff is $NP$. No Nash
condition is imposed after histories outside this path.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.4, p. 95, asks about confession in the numerical game of Example
4.1.1; §6.4, p. 129, discusses defection with a known horizon and public monitoring. The
root-Nash path result for these real payoffs and contingent pure deviations is proved here. -/
theorem nash_path (g : Payoffs) (hRT : g.reward < g.temptation) (hSP : g.sucker < g.punishment)
    (hPT : g.punishment ≤ g.temptation) (N : ℕ) (σ : Profile (fun _ : Fin 2 => Bool))
    (hn : (subgame (symmetricGame g.stage) N []).IsNash σ) :
    trace σ N [] = List.replicate N (fun _ => false) ∧
      ∀ i, contPayoff (symmetricGame g.stage) σ i N [] = N * g.punishment := by
  exact path_and_pay g hRT hSP hPT σ N [] (by simpa using (subgame_isNash_iff ..).mp hn)

/-- **Negative sentence payoffs of the confession game.**
The payoffs are zero to a lone confessor and minus ten to the silent opponent, minus one to
each when both remain silent, and minus eight to each when both confess. Confession is the
Boolean action false. Players maximize these payoffs, rather than maximizing sentence length.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 4.1.1, pp. 74–75, gives the prison sentences and their negative
payoffs; Exercise 4.4, p. 95, asks about finite sums for this game. The stage-game encoding
here uses the original payoffs, not the later numerical table in §6.4. -/
def sentences : Payoffs := ⟨0, -1, -8, -10⟩

/-- **Conditional second-round reward.**
In a finite two-player repetition with the most recent public move recorded first, this pure
plan for player one stays silent in round two if player zero was silent in round one. It
confesses at every other decision. The test uses only past moves, not the current choice.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.4, p. 95, asks about the repeated confession game of Example 4.1.1.
This history-dependent opponent for testing the dominance claim is defined here. -/
def secondReward : History (fun _ : Fin 2 => Bool) → Bool
  | [a] => a 0
  | _ => false

/-- **Silence only at the opening.**
In the public-history repetition of the two-player sentence game, this pure plan stays silent
at the empty history and confesses after every nonempty history.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.4, p. 95, asks about dominance under finite sums. This alternative
plan for the comparison is defined here, not supplied by the exercise. -/
def once (h : History (fun _ : Fin 2 => Bool)) : Bool := h.isEmpty

private theorem tail_sum (σ : P) (n : ℕ) (h : H)
    (hall : ∀ k : H, 2 ≤ k.length → play σ k = D) (hl : 2 ≤ h.length) :
    contPayoff (G sentences) σ 0 n h = n * (-8 : ℝ) := by
  exact contPayoff_eq_of_play_eq 0 n h (fun k hk _ => hall k (hl.trans hk))

/-- **The always-confess plan fails weak dominance from two rounds onward.**
For every natural $n$, repeat the sentence game for $n+2$ rounds, with joint moves public
and payoffs summed. Mutual silence pays $-1$, mutual confession $-8$, and a lone confessor
earns zero while the silent opponent earns $-10$. The opponent is silent in round two exactly
if player zero was silent in round one, and confesses in every other round. Against this plan,
always confessing returns $-16-8n$ to player zero. Staying silent only in the first round
instead returns $-10-8n$. Hence the always-confess plan is not
weakly dominant among full pure plans at any such horizon, despite strict stage dominance.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.4, p. 95, asks to establish finite-repetition dominance for the
payoffs of Example 4.1.1, pp. 74–75. The counterexample for public history-dependent plans,
its two payoff totals and the distinction from stage dominance are proved here. -/
theorem not_dominant (n : ℕ) :
    let root := subgame (symmetricGame sentences.stage) (n + 2) []
    root.payoff 0 ![fun _ => false, secondReward] = -16 - 8 * n ∧
    root.payoff 0 ![once, secondReward] = -10 - 8 * n ∧
    ¬ root.IsWeaklyDominant 0 (fun _ => false) := by
  dsimp only; let σ : P := ![fun _ => false, secondReward]; let σ' : P := ![once, secondReward]
  have common (h : H) (hl : 2 ≤ h.length) : secondReward h = false := by
    cases h with
    | nil => rfl
    | cons a t => cases t with | nil => simp at hl | cons => rfl
  have off (k : H) (hk : 2 ≤ k.length) : once k = false := by cases k <;> simp_all [once]
  have hσ (k : H) (hk : 2 ≤ k.length) : play σ k = D := by
    funext i; fin_cases i <;> simp [σ, play, D, common k hk]
  have hσ' (k : H) (hk : 2 ≤ k.length) : play σ' k = D := by
    funext i; fin_cases i <;> simp [σ', play, D, off k hk, common k hk]
  let root := subgame (G sentences) (n + 2) []
  have h₁ : root.payoff 0 σ = -16 - 8 * n := by
    simp only [root, subgame, pastPayoff, List.length_nil, Nat.sub_zero, zero_add, contPayoff_succ]
    change -8 + (-8 + contPayoff (G sentences) σ 0 n _) = _
    rw [tail_sum σ n _ hσ (by decide)]; ring
  have h₂ : root.payoff 0 σ' = -10 - 8 * n := by
    simp only [root, subgame, pastPayoff, List.length_nil, Nat.sub_zero, zero_add, contPayoff_succ]
    change -10 + (0 + contPayoff (G sentences) σ' 0 n _) = _
    rw [tail_sum σ' n _ hσ' (by decide)]; ring
  refine ⟨h₁, h₂, fun hd => ?_⟩
  have h := hd σ once
  have e₁ : Function.update σ 0 once = σ' := by
    funext i; fin_cases i <;> simp [σ, σ', Function.update]
  have e₂ : Function.update σ 0 (fun _ => false) = σ := Function.update_eq_self 0 σ
  change root.payoff 0 _ ≤ root.payoff 0 _ at h
  rw [e₁, e₂, h₁, h₂] at h; linarith

/-- **Exact horizon for weak dominance of always confessing.**
For the two-player sentence game with public actions and additive payoffs, a lone confessor
earns zero and the silent opponent $-10$; mutual silence pays $-1$ and mutual confession $-8$.
Player zero's plan of confessing at every public history is weakly dominant among full pure
plans exactly when the known number $N$ of rounds is zero or one. At horizon zero all plans
pay zero. Weak dominance compares against every opposing plan, not just equilibrium play.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 4.1.1, pp. 74–75, gives one-round dominance; Exercise 4.4, p. 95,
asks for dominance under finite repetition. The exact horizon cutoff for public-history
plans with the original payoffs is proved here. -/
theorem weaklyDominant_iff (N : ℕ) :
    (subgame (symmetricGame sentences.stage) N []).IsWeaklyDominant 0 (fun _ => false) ↔ N ≤ 1 := by
  cases N with
  | zero => simp [StrategicGame.IsWeaklyDominant, subgame, pastPayoff]
  | succ n =>
    cases n with
    | zero =>
      refine ⟨fun _ => le_rfl, fun _ σ τ => ?_⟩
      simp only [subgame, List.length_nil, Nat.sub_zero, pastPayoff, zero_add,
        contPayoff_succ, contPayoff_zero, add_zero, play_update]
      by_cases h : τ [] = false
      · simp only [h]; exact le_rfl
      · exact (sentences.isStrictlyDominant_false (by norm_num [sentences])
          (by norm_num [sentences]) 0 (play σ []) (τ []) h).le
    | succ n => exact ⟨fun hd => ((not_dominant n).2.2 hd).elim, fun h => by omega⟩

private def together : H → Bool
  | [] => false
  | a :: _ => a 0 && a 1

private abbrev conditional : P := fun _ => together

-- Under a unilateral deviation, the nondeviator never initiates mutual silence.
private theorem conditional_cap (g : Payoffs) (hSP : g.sucker ≤ g.punishment)
    (i : Fin 2) (τ : H → Bool) (n : ℕ) (h : H) (hq : together h = false) :
    contPayoff (G g) (Function.update conditional i τ) i n h ≤ (n : ℝ) * g.punishment := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    let a := play (Function.update conditional i τ) h
    have other : a (1 - i) = false := by
      have hi : 1 - i ≠ i := by fin_cases i <;> decide
      simpa [a, play, conditional, Function.update_of_ne hi] using hq
    have hnext : together (a :: h) = false := by
      change (a 0 && a 1) = false
      fin_cases i <;> first | change a 1 = false at other; simp [other]
                            | change a 0 = false at other; simp [other]
    have hs : (G g).payoff i a ≤ g.punishment := by
      rw [stage_pay, other]; cases a i <;> first | exact le_rfl | exact hSP
    rw [contPayoff_succ, Nat.cast_succ, add_mul, one_mul, add_comm (↑n * g.punishment)]
    exact add_le_add hs (ih _ hnext)

private theorem conditional_path (g : Payoffs) (n : ℕ) (h : H) (hq : together h = false) :
    ∀ i, contPayoff (G g) conditional i n h = n * g.punishment := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    intro i
    have hd : play conditional h = D := funext fun _ => hq
    rw [contPayoff_succ, hd, ih (D :: h) rfl, Nat.cast_succ, add_mul, one_mul]
    have hs : (G g).payoff i D = g.punishment := by fin_cases i <;> rfl
    rw [hs, add_comm]

/-- **Root Nash does not determine the off-path plans.**
Repeat the symmetric dilemma with public simultaneous moves, natural horizon $n+2$ and
undiscounted real stage payoffs. Write $T$ for unilateral defection, $S$ for cooperation against
a defector, $R$ for mutual cooperation and $P$ for mutual defection. Assume $R<T$, $S<P$ and
$P\le T$. There is a pure Nash profile at the root whose path is mutual defection throughout, yet
both players cooperate after the one-round history of mutual cooperation. It is not subgame
perfect. Thus uniqueness of the equilibrium path does not imply uniqueness of the full plan.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.4, p. 95, asks about the finite confession game. Section 6.4,
p. 129, discusses defection with public monitoring and a fixed horizon. The off-path witness
and its separation of Nash from subgame perfection for these stage payoffs are proved here. -/
theorem exists_nash_not_subgamePerfect (g : Payoffs) (hRT : g.reward < g.temptation)
    (hSP : g.sucker < g.punishment) (hPT : g.punishment ≤ g.temptation) (n : ℕ) :
    ∃ σ : Profile (fun _ : Fin 2 => Bool), (subgame (symmetricGame g.stage) (n + 2) []).IsNash σ ∧
      trace σ (n + 2) [] = List.replicate (n + 2) (fun _ => false) ∧
      (∀ i, σ i [fun _ => true] = true) ∧ ¬ IsSubgamePerfect (symmetricGame g.stage) (n + 2) σ := by
  have he : (subgame (G g) (n + 2) []).IsNash conditional := by
    rw [subgame_isNash_iff]; intro i τ
    simp only [List.length_nil, Nat.sub_zero, conditional_path g _ [] rfl i]
    exact conditional_cap g hSP.le i τ _ [] rfl
  refine ⟨conditional, he, (nash_path g hRT hSP hPT _ _ he).1, fun _ => rfl, fun h => ?_⟩
  have no := (g.finite_isSubgamePerfect_iff hRT hSP _ _).mp h [fun _ => true] (by simp) 0
  exact Bool.noConfusion (show true = false from no)

end MathlibExt.GameTheory.ConfessionPaths
