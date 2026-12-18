/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SubgamePerfectEquilibrium
import Mathlib.Tactic

/-!
# Finite centipede games with a growing pot

Players alternate. Taking ends the game; passing adds one unit to the pot. The mover's share
when taking is $\lfloor(p+b)/2\rfloor$, where $p$ is the current pot and $b$ the advantage
parameter. Passing at every turn divides the final pot equally. A profile specifies moves
throughout the tree, not only up to the first take.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, Example 6.1.6, p. 116, and Figure 6.4, p. 118, for the case $b=4$ with
initial pot $4$ and final pot $100$. The variable-pot, variable-advantage, finite-horizon
family and its general equilibrium theorem are developed here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Centipede

open PerfectInfoGame

/-- **Stopping allocation.** For an integer pot $p$ and advantage $b≤p$, the mover $i$ takes
$\lfloor(p+b)/2\rfloor$ and the other player receives the remainder.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, Example 6.1.6, p. 116, for $b=4$. The parameter $b$ is a generalization
here. -/
def takePayoff (b p : ℕ) (i j : Bool) : ℝ :=
  if j = i then ((p + b) / 2 : ℕ) else (p - (p + b) / 2 : ℕ)

/-- **Finite growing-pot centipede.** At pot $p$ with $n$ decisions left, action $0$ takes
according to `takePayoff` and action $1$ passes to the other player with pot $p+1$. If no turns
remain, each player receives half the pot. The intended range is $b≤p$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, Example 6.1.6 and Figure 6.4, pp. 116–118, for the game starting at $4$
and ending at $100$, with $b=4$. The parameterized family is defined here. -/
noncomputable def game (b : ℕ) : (n p : ℕ) → Bool → PerfectInfoGame Bool
  | 0, p, _ => .leaf fun _ => (p : ℝ) / 2
  | n + 1, p, i => .node i (n := 1) <| Fin.cases (.leaf (takePayoff b p i))
      (fun _ => game b n (p + 1) (!i))

/-- **Pass then take.** The complete pure profile that passes for the first $k$ decisions
(or until the horizon) and takes at all later decisions, including unreached ones. In
particular $k=0$ prescribes taking at every turn.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, Example 6.1.6 and Figure 6.4, pp. 116–118, for the concrete all-take
and all-pass plays. The arbitrary stopping schedules for this family are defined here. -/
noncomputable def waitThenTake (b : ℕ) : (n p : ℕ) → (i : Bool) → ℕ → (game b n p i).Profile
  | 0, _, _, _ => .leaf _
  | n + 1, p, i, k => .node i _ (if k = 0 then 0 else 1)
      (Fin.cases (.leaf _) (fun _ => waitThenTake b n (p + 1) (!i) (k - 1)))

/-- **Payoff at every stopping time.** After $k<n$ passes the mover has alternated $k$ times
and takes from pot $p+k$. After all $n$ passes both players receive $(p+n)/2$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, Example 6.1.6 and Figure 6.4, pp. 116–118, for the concrete game. The
formula for the general family is proved here. -/
theorem outcome_waitThenTake (b n p : ℕ) (i : Bool) (k : ℕ) :
    (waitThenTake b n p i k).outcome = if k < n then takePayoff b (p + k) (Bool.not^[k] i)
      else fun _ => ((p + n : ℕ) : ℝ) / 2 := by
  induction n generalizing p i k with
  | zero => simp [waitThenTake, Profile.outcome]
  | succ n ih =>
    cases k with
    | zero =>
      change takePayoff b p i = _
      simp
    | succ k =>
      change (waitThenTake b n (p + 1) (!i) k).outcome = _
      rw [ih]
      simp only [Nat.succ_lt_succ_iff, Function.iterate_succ_apply,
        show p + 1 + k = p + (k + 1) by omega, show p + 1 + n = p + (n + 1) by omega]

private theorem take_strictly_better (b n p : ℕ) (i : Bool) (hb : 3 ≤ b) (hp : b ≤ p) :
    (waitThenTake b n (p + 1) (!i) 0).outcome i < takePayoff b p i i := by
  cases n with
  | zero =>
    change ((p + 1 : ℕ) : ℝ) / 2 < _
    simp only [takePayoff, ↓reduceIte]
    rw [div_lt_iff₀ (by norm_num)]
    exact_mod_cast (show p + 1 < (p + b) / 2 * 2 by omega)
  | succ n =>
    change takePayoff b (p + 1) (!i) i < takePayoff b p i i
    have hne : i ≠ !i := by cases i <;> decide
    simp only [takePayoff, hne, ↓reduceIte, Nat.cast_lt]
    omega

private theorem leaf_profile_eq (v : Bool → ℝ) (s : (PerfectInfoGame.leaf v).Profile) :
    s = Profile.leaf v := by cases s; rfl

/-- **Realized payoffs of arbitrary pure plans.** Every complete profile, regardless of its
actions off the realized path, yields the allocation at some stopping time $k≤n$: the taker's
allocation at pot $p+k$ if $k<n$, or equal shares of $p+n$ if everyone passes.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, Example 6.1.6 and Figure 6.4, pp. 116–118, for the concrete game.
The characterization for arbitrary parameters is derived here. -/
theorem exists_stopping_payoff (b n p : ℕ) (i : Bool) (s : (game b n p i).Profile) :
    ∃ k ≤ n, s.outcome = if k < n then takePayoff b (p + k) (Bool.not^[k] i)
      else fun _ => ((p + n : ℕ) : ℝ) / 2 := by
  suffices h : ∃ k ≤ n, s.outcome = (waitThenTake b n p i k).outcome by
    simpa only [outcome_waitThenTake] using h
  induction n generalizing p i with
  | zero => exact ⟨0, le_rfl, congrArg Profile.outcome (leaf_profile_eq _ s)⟩
  | succ n ih =>
    cases s with
    | node _ _ a sub =>
      fin_cases a
      · refine ⟨0, Nat.zero_le _, ?_⟩
        change (sub 0).outcome = takePayoff b p i
        rw [leaf_profile_eq _ (sub 0)]
        rfl
      · obtain ⟨k, hk, he⟩ := ih (p + 1) (!i) (sub 1)
        exact ⟨k + 1, Nat.succ_le_succ hk, he⟩

private theorem eq_take_of_backwardInduction (b n p : ℕ) (i : Bool) (hb : 3 ≤ b) (hp : b ≤ p)
    (s : (game b n p i).Profile) (hs : s.IsBackwardInduction) : s = waitThenTake b n p i 0 := by
  induction n generalizing p i with
  | zero => exact leaf_profile_eq _ s
  | succ n ih =>
    cases s with
    | node _ child a sub =>
      cases hs with
      | node hopt hsub =>
        have h0 := leaf_profile_eq _ (sub 0)
        have h1 := ih (p + 1) (!i) (by omega) (sub 1) (hsub 1)
        have ha : a = 0 := by
          by_contra h
          have ha1 : a = 1 := by
            fin_cases a
            · exact (h rfl).elim
            · rfl
          have hle := hopt 0
          rw [ha1, h0, h1] at hle
          exact (take_strictly_better b n p i hb hp).not_ge hle
        subst a
        congr 1
        funext k
        fin_cases k
        · exact h0
        · exact h1

/-- **Unique pure subgame-perfect play in a finite centipede.** At any pot $p≥b≥3$, with either
player to move and any finite number of decisions left, a profile is subgame perfect exactly
when it takes at every decision, including those after a hypothetical pass.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, Example 6.1.6 and Figure 6.4, pp. 116–118, for the concrete case with
$b=p=4$ and $96$ decisions. The general theorem stated here is our extension. -/
theorem isSubgamePerfect_iff (b n p : ℕ) (i : Bool) (hb : 3 ≤ b) (hp : b ≤ p)
    (s : (game b n p i).Profile) : s.IsSubgamePerfect ↔ s = waitThenTake b n p i 0 := by
  have uniq := eq_take_of_backwardInduction b n p i hb hp
  obtain ⟨t, ht⟩ := Profile.exists_isBackwardInduction (game b n p i)
  exact ⟨fun hs => uniq s (s.isSubgamePerfect_iff_isBackwardInduction.mp hs),
    fun he => he ▸ uniq t ht ▸ ht.isSubgamePerfect⟩

/-- **The growing-dollar centipede.** Starting with four dollars, the mover can take
$\lfloor(p+4)/2\rfloor$ from pot $p$ or pass to add one dollar. The $96$th pass completes the
pot of $100$, split equally. Taking everywhere is the unique pure subgame-perfect profile;
its payoff is $4$ for player I (`false`) and $0$ for player II (`true`).

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, Example 6.1.6, p. 116, and Figure 6.4, p. 118. -/
theorem growingDollar_equilibrium :
    (∀ s : (game 4 96 4 false).Profile, s.IsSubgamePerfect ↔ s = waitThenTake 4 96 4 false 0) ∧
    (waitThenTake 4 96 4 false 0).outcome = (fun j => if j = false then 4 else 0) ∧
    (waitThenTake 4 96 4 false 96).outcome = (fun _ => 50) := by
  refine ⟨isSubgamePerfect_iff 4 96 4 false (by decide) le_rfl, ?_, ?_⟩
  · rw [outcome_waitThenTake]
    funext j
    cases j <;> norm_num [takePayoff]
  · rw [outcome_waitThenTake]
    norm_num

end MathlibExt.GameTheory.Centipede
