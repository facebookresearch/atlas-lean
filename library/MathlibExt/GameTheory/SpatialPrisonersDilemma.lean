/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Insert
import Mathlib.Tactic

/-!
# Imitating the best neighbor in the Prisoner's Dilemma on a line

Players sit at the integers, and each one cooperates or defects. Every player plays the Prisoner's
Dilemma against itself and its two neighbors, with the payoffs $1$ to a cooperator against a
cooperator, $b$ to a defector against a cooperator and $0$ against a defector, and its score is the
sum of these three payoffs. Then every player copies the strategy of the highest scorer among itself
and its two neighbors; a tie between a cooperator and a defector goes to the defector. The theorems
follow blocks of cooperators among defectors and blocks of defectors among cooperators, each for a
range of $b$. For $b < 2$ a block of at least two cooperators grows by one player at each end; for
$2 < b < 3$ blocks of at least three cooperators and of at least two defectors stay as they are; for
$b > 3$ defectors spread and a block of $k$ cooperators disappears after exactly $\lceil k/2 \rceil$
steps. A single defector stays alone for $1 < b < 3/2$, alternates with period $2$ for
$3/2 < b < 2$, and becomes a block of three for $b > 3/2$.

* `stage`, `score`, `next`: the payoffs, the scores and the step of imitation.
* `cBlock`, `dBlock`: a block of cooperators among defectors and a block of defectors among
  cooperators.
* `next_cBlock_grow`, `next_cBlock_single`, `next_cBlock_pair`, `next_cBlock_frozen`,
  `next_cBlock_shrink`, `next_iterate_cBlock`: blocks of cooperators.
* `next_dBlock_single_stay`, `next_dBlock_single_spread`, `next_dBlock_alternate`,
  `next_dBlock_frozen`, `next_dBlock_grow`: blocks of defectors.

## References

* M. A. Nowak and R. M. May, *Evolutionary games and spatial chaos*, Nature 359 (1992), 826–829.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SpatialPrisonersDilemma

/-- **The payoff of one game.** For a real $b$, the payoff of a player with strategy $u$ against a
player with strategy $v$, where true is to cooperate and false to defect: $1$ for a cooperator
against a cooperator, $b$ for a defector against a cooperator, and $0$ against a defector; these are
the payoffs of Nowak and May, for $b > 1$.

Source: in substance, the model of M. A. Nowak and R. M. May, *Evolutionary games and spatial
chaos*, Nature 359 (1992), 826–829, on the line. -/
def stage (b : ℝ) (u v : Bool) : ℝ := if v then (if u then 1 else b) else 0

/-- **The score of a player.** For a real $b$ and strategies $s$ of the players at the integers, the
score of player $i$ is the sum of three payoffs: against itself and against its two neighbors
$i - 1$ and $i + 1$.

Source: in substance, the model of M. A. Nowak and R. M. May, *Evolutionary games and spatial
chaos*, Nature 359 (1992), 826–829, on the line. -/
def score (b : ℝ) (s : ℤ → Bool) (i : ℤ) : ℝ :=
  stage b (s i) (s (i - 1)) + stage b (s i) (s i) + stage b (s i) (s (i + 1))

/-- **Imitating the best.** For a real $b$ and strategies $s$ of the players at the integers, every
player $i$ copies the strategy of the highest scorer among itself and its two neighbors; a tie
between a cooperator and a defector goes to the defector. So $i$ cooperates next exactly when some
cooperator among $i - 1$, $i$, $i + 1$ has a score larger than every defector among them.

Source: in substance, the model of M. A. Nowak and R. M. May, *Evolutionary games and spatial
chaos*, Nature 359 (1992), 826–829, on the line. -/
noncomputable def next (b : ℝ) (s : ℤ → Bool) (i : ℤ) : Bool :=
  decide (∃ j ∈ ({i - 1, i, i + 1} : Finset ℤ), s j = true ∧
    ∀ k ∈ ({i - 1, i, i + 1} : Finset ℤ), s k = false → score b s k < score b s j)

/-- **A block of cooperators.** For integers $l$ and $r$, the strategies in which the players
$l, \dots, r$ cooperate and all others defect; when $r < l$ everyone defects.

Source: in substance, the model of M. A. Nowak and R. M. May, *Evolutionary games and spatial
chaos*, Nature 359 (1992), 826–829, on the line. -/
def cBlock (l r : ℤ) (i : ℤ) : Bool := decide (l ≤ i ∧ i ≤ r)

/-- **A block of defectors.** For integers $l$ and $r$, the strategies in which the players
$l, \dots, r$ defect and all others cooperate; when $r < l$ everyone cooperates.

Source: in substance, the model of M. A. Nowak and R. M. May, *Evolutionary games and spatial
chaos*, Nature 359 (1992), 826–829, on the line. -/
def dBlock (l r : ℤ) (i : ℤ) : Bool := !decide (l ≤ i ∧ i ≤ r)

-- The score of the middle one of three consecutive players with strategies `x`, `y`, `z`.
private def wscore (b : ℝ) (x y z : Bool) : ℝ := stage b y x + stage b y y + stage b y z

-- A cooperator between two cooperators scores 3.
private theorem wscore_ttt (b : ℝ) : wscore b true true true = 3 := by norm_num [wscore, stage]

-- A cooperator between a cooperator and a defector scores 2.
private theorem wscore_ttf (b : ℝ) : wscore b true true false = 2 := by norm_num [wscore, stage]

-- A cooperator between a defector and a cooperator scores 2.
private theorem wscore_ftt (b : ℝ) : wscore b false true true = 2 := by norm_num [wscore, stage]

-- A cooperator between two defectors scores 1.
private theorem wscore_ftf (b : ℝ) : wscore b false true false = 1 := by norm_num [wscore, stage]

-- A defector between two cooperators scores 2 * b.
private theorem wscore_tft (b : ℝ) : wscore b true false true = 2 * b := by
  norm_num [wscore, stage]; ring

-- A defector between a cooperator and a defector scores b.
private theorem wscore_tff (b : ℝ) : wscore b true false false = b := by norm_num [wscore, stage]

-- A defector between a defector and a cooperator scores b.
private theorem wscore_fft (b : ℝ) : wscore b false false true = b := by norm_num [wscore, stage]

-- A defector between two defectors scores 0.
private theorem wscore_fff (b : ℝ) : wscore b false false false = 0 := by norm_num [wscore, stage]

-- The rule of imitation on a window of five players, for the middle one.
private noncomputable def rule (b : ℝ) (x₀ x₁ x₂ x₃ x₄ : Bool) : Bool :=
  decide ((x₁ = true ∧ (x₁ = false → wscore b x₀ x₁ x₂ < wscore b x₀ x₁ x₂) ∧
      (x₂ = false → wscore b x₁ x₂ x₃ < wscore b x₀ x₁ x₂) ∧
      (x₃ = false → wscore b x₂ x₃ x₄ < wscore b x₀ x₁ x₂)) ∨
    (x₂ = true ∧ (x₁ = false → wscore b x₀ x₁ x₂ < wscore b x₁ x₂ x₃) ∧
      (x₂ = false → wscore b x₁ x₂ x₃ < wscore b x₁ x₂ x₃) ∧
      (x₃ = false → wscore b x₂ x₃ x₄ < wscore b x₁ x₂ x₃)) ∨
    (x₃ = true ∧ (x₁ = false → wscore b x₀ x₁ x₂ < wscore b x₂ x₃ x₄) ∧
      (x₂ = false → wscore b x₁ x₂ x₃ < wscore b x₂ x₃ x₄) ∧
      (x₃ = false → wscore b x₂ x₃ x₄ < wscore b x₂ x₃ x₄)))

-- The next strategy of a player depends only on the five players around it.
private theorem next_eq (b : ℝ) (s : ℤ → Bool) (i : ℤ) :
    next b s i = rule b (s (i - 2)) (s (i - 1)) (s i) (s (i + 1)) (s (i + 2)) := by
  have h1 : score b s (i - 1) = wscore b (s (i - 2)) (s (i - 1)) (s i) := by
    simp only [score, wscore]
    rw [show i - 1 - 1 = i - 2 by ring, show i - 1 + 1 = i by ring]
  have h2 : score b s i = wscore b (s (i - 1)) (s i) (s (i + 1)) := rfl
  have h3 : score b s (i + 1) = wscore b (s i) (s (i + 1)) (s (i + 2)) := by
    simp only [score, wscore]
    rw [show i + 1 - 1 = i by ring, show i + 1 + 1 = i + 2 by ring]
  unfold next rule
  apply decide_eq_decide.2
  simp only [Finset.exists_mem_insert, Finset.mem_singleton, exists_eq_left,
    Finset.forall_mem_insert, forall_eq, h1, h2, h3]

-- The players of a block of cooperators cooperate.
private theorem cBlock_of_mem {l r j : ℤ} (h : l ≤ j ∧ j ≤ r) : cBlock l r j = true := by
  simp [cBlock, h]

-- The players to the left of a block of cooperators defect.
private theorem cBlock_of_lt {l r j : ℤ} (h : j < l) : cBlock l r j = false := by
  simp only [cBlock, decide_eq_false_iff_not, not_and]; omega

-- The players to the right of a block of cooperators defect.
private theorem cBlock_of_gt {l r j : ℤ} (h : r < j) : cBlock l r j = false := by
  simp only [cBlock, decide_eq_false_iff_not, not_and]; omega

-- The players of a block of defectors defect.
private theorem dBlock_of_mem {l r j : ℤ} (h : l ≤ j ∧ j ≤ r) : dBlock l r j = false := by
  simp [dBlock, h]

-- The players to the left of a block of defectors cooperate.
private theorem dBlock_of_lt {l r j : ℤ} (h : j < l) : dBlock l r j = true := by
  simp only [dBlock, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_and]; omega

-- The players to the right of a block of defectors cooperate.
private theorem dBlock_of_gt {l r j : ℤ} (h : r < j) : dBlock l r j = true := by
  simp only [dBlock, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_and]; omega

local syntax "close_real" : tactic
local macro_rules
  | `(tactic| close_real) => `(tactic| first
      | linarith
      | (exfalso; linarith)
      | (apply And.intro <;> close_real)
      | (intro; close_real)
      | (left; close_real)
      | (right; close_real))

local macro "window_cases" l:term:max r:term:max i:term:max : tactic => `(tactic| (
  rcases (by omega : $i ≤ $l - 3 ∨ $i = $l - 2 ∨ $i = $l - 1 ∨ $i = $l ∨ $i = $l + 1 ∨
    $l + 2 ≤ $i) with h | h | h | h | h | h <;>
  rcases (by omega : $r + 3 ≤ $i ∨ $i = $r + 2 ∨ $i = $r + 1 ∨ $i = $r ∨ $i = $r - 1 ∨
    $i ≤ $r - 2) with h' | h' | h' | h' | h' | h'))

local macro "close_case" : tactic => `(tactic| first
  | (exfalso; omega)
  | (simp (disch := omega) only [cBlock_of_mem, cBlock_of_lt, cBlock_of_gt, dBlock_of_mem,
        dBlock_of_lt, dBlock_of_gt, rule, wscore_ttt, wscore_ttf, wscore_ftt, wscore_ftf,
        wscore_tft, wscore_tff, wscore_fft, wscore_fff, Bool.true_eq_false, Bool.false_eq_true,
        false_imp_iff, true_implies, true_and, and_true, false_and, and_false, false_or, or_false,
        lt_self_iff_false, imp_false, not_true_eq_false, not_false_eq_true, decide_eq_true_eq,
        decide_eq_false_iff_not, decide_true, decide_false, not_or, not_and]
     <;> norm_num <;> close_real))

variable {b : ℝ} {l r : ℤ}

/-- **For $b < 2$, a block of at least two cooperators grows by one player at each end.** For
players at the integers who play the Prisoner's Dilemma with the payoff $b$ for defecting against a
cooperator and imitate the best scorer among themselves and their two neighbors, a block
$l, \dots, r$ of cooperators with $l < r$ becomes the block $l - 1, \dots, r + 1$ after one step.

Source: derived here, for the model of M. A. Nowak and R. M. May, *Evolutionary games and spatial
chaos*, Nature 359 (1992), 826–829 on the line. -/
theorem next_cBlock_grow (hb2 : b < 2) (hlr : l < r) :
    next b (cBlock l r) = cBlock (l - 1) (r + 1) := by
  funext i
  rw [next_eq]
  window_cases l r i <;> close_case

/-- **For $b > 1$, a single cooperator disappears.** For players at the integers who play the
Prisoner's Dilemma with the payoff $b$ for defecting against a cooperator and imitate the best
scorer among themselves and their two neighbors, a single cooperator among defectors leaves only
defectors after one step.

Source: derived here, for the model of M. A. Nowak and R. M. May, *Evolutionary games and spatial
chaos*, Nature 359 (1992), 826–829 on the line. -/
theorem next_cBlock_single (hb1 : 1 < b) : next b (cBlock l l) = fun _ => false := by
  funext i
  rw [next_eq]
  window_cases l l i <;> close_case

/-- **For $b > 2$, a pair of cooperators disappears.** For players at the integers who play the
Prisoner's Dilemma with the payoff $b$ for defecting against a cooperator and imitate the best
scorer among themselves and their two neighbors, two neighboring cooperators among defectors leave
only defectors after one step.

Source: derived here, for the model of M. A. Nowak and R. M. May, *Evolutionary games and spatial
chaos*, Nature 359 (1992), 826–829 on the line. -/
theorem next_cBlock_pair (hb2 : 2 < b) : next b (cBlock l (l + 1)) = fun _ => false := by
  funext i
  rw [next_eq]
  window_cases l (l + 1) i <;> close_case

/-- **For $2 < b < 3$, a block of at least three cooperators stays as it is.** For players at the
integers who play the Prisoner's Dilemma with the payoff $b$ for defecting against a cooperator and
imitate the best scorer among themselves and their two neighbors, a block $l, \dots, r$ of
cooperators with $r \ge l + 2$ is unchanged by one step.

Source: derived here, for the model of M. A. Nowak and R. M. May, *Evolutionary games and spatial
chaos*, Nature 359 (1992), 826–829 on the line. -/
theorem next_cBlock_frozen (hb2 : 2 < b) (hb3 : b < 3) (hlr : l + 2 ≤ r) :
    next b (cBlock l r) = cBlock l r := by
  funext i
  rw [next_eq]
  window_cases l r i <;> close_case

/-- **For $b > 3$, a block of at least three cooperators loses one player at each end.** For players
at the integers who play the Prisoner's Dilemma with the payoff $b$ for defecting against a
cooperator and imitate the best scorer among themselves and their two neighbors, a block
$l, \dots, r$ of cooperators with $r \ge l + 2$ becomes the block $l + 1, \dots, r - 1$ after one
step.

Source: derived here, for the model of M. A. Nowak and R. M. May, *Evolutionary games and spatial
chaos*, Nature 359 (1992), 826–829 on the line. -/
theorem next_cBlock_shrink (hb3 : 3 < b) (hlr : l + 2 ≤ r) :
    next b (cBlock l r) = cBlock (l + 1) (r - 1) := by
  funext i
  rw [next_eq]
  window_cases l r i <;> close_case

/-- **For $1 < b < 3/2$, a single defector stays alone.** For players at the integers who play the
Prisoner's Dilemma with the payoff $b$ for defecting against a cooperator and imitate the best
scorer among themselves and their two neighbors, a single defector among cooperators is unchanged by
one step.

Source: derived here, for the model of M. A. Nowak and R. M. May, *Evolutionary games and spatial
chaos*, Nature 359 (1992), 826–829 on the line. -/
theorem next_dBlock_single_stay (hb1 : 1 < b) (hb : b < 3 / 2) :
    next b (dBlock l l) = dBlock l l := by
  funext i
  rw [next_eq]
  window_cases l l i <;> close_case

/-- **For $b > 3/2$, a single defector becomes a block of three.** For players at the integers who
play the Prisoner's Dilemma with the payoff $b$ for defecting against a cooperator and imitate the
best scorer among themselves and their two neighbors, a single defector at $l$ among cooperators
becomes the block $l - 1, l, l + 1$ of defectors after one step.

Source: derived here, for the model of M. A. Nowak and R. M. May, *Evolutionary games and spatial
chaos*, Nature 359 (1992), 826–829 on the line. -/
theorem next_dBlock_single_spread (hb : 3 / 2 < b) :
    next b (dBlock l l) = dBlock (l - 1) (l + 1) := by
  funext i
  rw [next_eq]
  window_cases l l i <;> close_case

-- Three defectors among cooperators go back to one for 3/2 < b < 2.
private theorem next_dBlock_three (hb : 3 / 2 < b) (hb2 : b < 2) :
    next b (dBlock (l - 1) (l + 1)) = dBlock l l := by
  funext i
  rw [next_eq]
  window_cases (l - 1) (l + 1) i <;> close_case

/-- **For $3/2 < b < 2$, a single defector alternates with period $2$.** For players at the integers
who play the Prisoner's Dilemma with the payoff $b$ for defecting against a cooperator and imitate
the best scorer among themselves and their two neighbors, a single defector at $l$ among cooperators
becomes the block $l - 1, l, l + 1$ of defectors, and this block becomes the single defector at $l$
again.

Source: derived here, for the model of M. A. Nowak and R. M. May, *Evolutionary games and spatial
chaos*, Nature 359 (1992), 826–829 on the line. -/
theorem next_dBlock_alternate (hb : 3 / 2 < b) (hb2 : b < 2) :
    next b (dBlock l l) = dBlock (l - 1) (l + 1) ∧ next b (dBlock (l - 1) (l + 1)) = dBlock l l :=
  ⟨next_dBlock_single_spread hb, next_dBlock_three hb hb2⟩

/-- **For $2 < b < 3$, a block of at least two defectors stays as it is.** For players at the
integers who play the Prisoner's Dilemma with the payoff $b$ for defecting against a cooperator and
imitate the best scorer among themselves and their two neighbors, a block $l, \dots, r$ of defectors
with $l < r$ is unchanged by one step.

Source: derived here, for the model of M. A. Nowak and R. M. May, *Evolutionary games and spatial
chaos*, Nature 359 (1992), 826–829 on the line. -/
theorem next_dBlock_frozen (hb2 : 2 < b) (hb3 : b < 3) (hlr : l < r) :
    next b (dBlock l r) = dBlock l r := by
  funext i
  rw [next_eq]
  window_cases l r i <;> close_case

/-- **For $b > 3$, a block of defectors grows by one player at each end.** For players at the
integers who play the Prisoner's Dilemma with the payoff $b$ for defecting against a cooperator and
imitate the best scorer among themselves and their two neighbors, a block $l, \dots, r$ of defectors
with $l \le r$ becomes the block $l - 1, \dots, r + 1$ after one step.

Source: derived here, for the model of M. A. Nowak and R. M. May, *Evolutionary games and spatial
chaos*, Nature 359 (1992), 826–829 on the line. -/
theorem next_dBlock_grow (hb3 : 3 < b) (hlr : l ≤ r) :
    next b (dBlock l r) = dBlock (l - 1) (r + 1) := by
  funext i
  rw [next_eq]
  window_cases l r i <;> close_case

-- A block of cooperators is not the population of defectors only.
private theorem cBlock_ne {l r : ℤ} (h : l ≤ r) : cBlock l r ≠ fun _ => false := by
  intro he
  have := congrFun he l
  rw [cBlock_of_mem ⟨le_rfl, h⟩] at this
  exact absurd this (by simp)

-- After `j` steps with `2 j ≤ k - 1`, a block of `k` cooperators has lost `j` players at each end.
private theorem iterate_cBlock_shrink (hb3 : 3 < b) (k : ℕ) :
    ∀ j : ℕ, 2 * j + 1 ≤ k →
      (next b)^[j] (cBlock l (l + k - 1)) = cBlock (l + j) (l + k - 1 - j) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega), next_cBlock_shrink hb3 (by omega)]
    congr 1 <;> push_cast <;> ring

/-- **For $b > 3$, a block of $k \ge 1$ cooperators disappears after exactly $\lceil k/2 \rceil$
steps.** For players at the integers who play the Prisoner's Dilemma with the payoff $b$ for
defecting against a cooperator and imitate the best scorer among themselves and their two neighbors,
a block of $k \ge 1$ cooperators among defectors leaves only defectors after
$\lceil k/2 \rceil = \lfloor (k + 1)/2 \rfloor$ steps, and some cooperator is left after every
smaller number of steps.

Source: derived here, for the model of M. A. Nowak and R. M. May, *Evolutionary games and spatial
chaos*, Nature 359 (1992), 826–829 on the line. -/
theorem next_iterate_cBlock (hb3 : 3 < b) (k : ℕ) (hk : 1 ≤ k) :
    (next b)^[(k + 1) / 2] (cBlock l (l + k - 1)) = (fun _ => false) ∧
      ∀ j < (k + 1) / 2, (next b)^[j] (cBlock l (l + k - 1)) ≠ fun _ => false := by
  refine ⟨?_, fun j hj => ?_⟩
  · obtain ⟨m, hm⟩ : ∃ m, (k + 1) / 2 = m + 1 := ⟨(k + 1) / 2 - 1, by omega⟩
    rw [hm, Function.iterate_succ_apply', iterate_cBlock_shrink hb3 k m (by omega)]
    rcases (by omega : k = 2 * m + 1 ∨ k = 2 * m + 2) with hk' | hk'
    · rw [show l + (k : ℤ) - 1 - m = l + m by rw [hk']; push_cast; ring]
      exact next_cBlock_single (by linarith)
    · rw [show l + (k : ℤ) - 1 - m = l + m + 1 by rw [hk']; push_cast; ring]
      exact next_cBlock_pair (by linarith)
  · rw [iterate_cBlock_shrink hb3 k j (by omega)]
    exact cBlock_ne (by omega)

end MathlibExt.GameTheory.SpatialPrisonersDilemma
