/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.FollowTheLeader
public import MathlibExt.GameTheory.MatrixGameCycling
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Fictitious play in matching pennies: how close the average strategies come to equilibrium

In matching pennies two players each choose one of the actions $0$ and $1$, and the row player wins
$1$ from the column player when the actions agree and loses $1$ when they differ. In fictitious play
each player plays, in every round, an action with the largest total payoff against all earlier
actions of the other player, a tie between the two actions being broken in any way. How far from
equilibrium are the average strategies after $T$ rounds, by their duality gap, and how much does the
rule for ties matter?

* `two_div_le_dualityGap`: for every fictitious play and every $T \ge 1$, the duality gap of the
  average strategies after $T$ rounds is at least $2 / T$.
* `dualityGap_le`: it is at most $2k / T$ for every natural number $k$ with $T \le k^2 + k$, and at
  most $(2\sqrt{T} + 1) / T$.
* `tieRulePlay`: the plays that start with action $0$ for both players and in which a tied player
  repeats (`true`) or switches (`false`) its previous action; besides the actions, the value records
  the differences $x$ and $y$ of the counts of the actions played before.
* `isFictitiousPlay_tieRulePlay`: both are fictitious plays, $x$ and $y$ are these differences, and
  the totals of the row (column) player tie exactly when $x = 0$ ($y = 0$).
* `tieRulePlay_false_add_eight`: with switching, the actions of rounds $t$ and $t + 8$ agree for
  every $t \ge 1$.
* `dualityGap_tieRulePlay_false`: with switching, the duality gap after $T \ge 1$ rounds is exactly
  $2 / T$.
* `dualityGap_tieRulePlay_true`: with repetition, the duality gap after $T \ge 1$ rounds is $2k / T$
  for every natural number $k$ with $k^2 - k + 1 \le T \le k^2 + k$, and such a $k$ exists.

**Reading.** Both bounds of the first two theorems are attained at every $T \ge 1$: switching gives
exactly $2 / T$, and repetition gives $2k / T$ with $k^2 - k + 1 \le T \le k^2 + k$; since the upper
bound holds for every $k'$ with $T \le k'^2 + k'$, no smaller $k'$ satisfies it. After $7$ rounds,
for example, every fictitious play has a duality gap between $2 / 7$ and $6 / 7$, and the two plays
attain the two ends. After $T = k^2 + k$ rounds, for $k \ge 1$, the gap is $2 / (k + 1)$ with
repetition and $2 / (k^2 + k)$ with switching: two fictitious plays of the same game, which differ
only in the rule for ties, approach equilibrium at different speeds.

Nothing is claimed for games other than matching pennies.

## References

* G. W. Brown, *Iterative solution of games by fictitious play*, in T. C. Koopmans (ed.),
  *Activity Analysis of Production and Allocation*, Wiley (1951).
* S. Karlin, *Mathematical Methods and Theory in Games, Programming, and Economics*,
  Addison-Wesley (1959).
* C. Daskalakis and Q. Pan, *A counter-example to Karlin's strong conjecture for fictitious play*,
  55th IEEE Symposium on Foundations of Computer Science (FOCS 2014).
* J. Abernethy, K. A. Lai and A. Wibisono, *Fast convergence of fictitious play for diagonal payoff
  matrices*, ACM-SIAM Symposium on Discrete Algorithms (SODA 2021).
-/

@[expose] public section

namespace Cslib.MachineLearning.FictitiousPlayMatchingPennies

open Finset Matrix Convexity
open Cslib.MachineLearning.FollowTheLeader (IsFictitiousPlay IsRowFPStep IsColFPStep)
open MathlibExt.GameTheory.MatrixGameCycling (dualityGap realMatrix_matchingPenniesA_apply)
open MathlibExt.GameTheory.CumulativeBestResponse (empiricalStrategy
  cumScore_eq_mul_payoff_empirical single_payoff_single cumScore)
open MathlibExt.Probability.LearningTheory.NoRegretEquilibrium
  (dotProduct_mulVec_avgStrategy_left)
open MathlibExt.GameTheory.SupportEnumeration (realMatrix matchingPenniesA)

-- The matrix of matching pennies with real entries.
local notation "MP" => Matrix.of (realMatrix matchingPenniesA)

/-- **The play of fictitious play in matching pennies in which both players play $0$ in round $0$
and a tied player repeats, or switches, its previous action.** For a Boolean $b$ and a round $t$,
the value is $((x_t, y_t), (i_t, j_t))$: $i_t$ and $j_t$ are the actions of the row and the column
player in round $t$; $x_t$ is the number of rounds $s < t$ with $j_s = 0$ minus the number with
$j_s = 1$, and $y_t$ the same difference for the actions $i_s$ of the row player. In round $0$ both
players play $0$, and $x_0 = y_0 = 0$. In round $t \ge 1$ the row player plays $0$ if $x_t > 0$ and
$1$ if $x_t < 0$; the column player plays $1$ if $y_t > 0$ and $0$ if $y_t < 0$; a player whose
difference is $0$ repeats its action of round $t - 1$ if $b$ is true and plays the other action if
$b$ is false.

Source: fictitious play is that of G. W. Brown, *Iterative solution of games by fictitious play*, in
T. C. Koopmans (ed.), *Activity Analysis of Production and Allocation*, Wiley (1951); written here
for matching pennies, with these two rules for ties. -/
def tieRulePlay (keep : Bool) : ℕ → (ℤ × ℤ) × (Fin 2 × Fin 2)
  | 0 => ((0, 0), (0, 0))
  | t + 1 =>
    match tieRulePlay keep t with
    | ((x, y), (r, c)) =>
      ((x + if c = 0 then 1 else -1, y + if r = 0 then 1 else -1),
        (if 0 < x + (if c = 0 then 1 else -1) then 0
          else if x + (if c = 0 then 1 else -1) < 0 then 1
          else if keep then r else Fin.rev r,
         if y + (if r = 0 then 1 else -1) < 0 then 0
          else if 0 < y + (if r = 0 then 1 else -1) then 1
          else if keep then c else Fin.rev c))

/-! ### Signs and differences of counts -/

-- The sign of an action: `1` for action `0` and `-1` for action `1`.
private def sgn (i : Fin 2) : ℤ := if i = 0 then 1 else -1

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma sgn_zero : sgn 0 = 1 := rfl

private lemma sgn_one : sgn 1 = -1 := rfl

private lemma sgn_cases (i : Fin 2) : sgn i = 1 ∨ sgn i = -1 := by
  rcases fin_two_cases i with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

-- An entry of matching pennies is the product of the signs of the two actions.
private lemma mp_apply (i j : Fin 2) : MP i j = (sgn i : ℝ) * sgn j := by
  rw [Matrix.of_apply, realMatrix_matchingPenniesA_apply]
  rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
    norm_num [sgn]

-- The number of rounds before `T` in which `a` plays `0` minus the number in which it plays `1`.
private def diff (a : ℕ → Fin 2) (T : ℕ) : ℤ := ∑ s ∈ range T, sgn (a s)

private lemma diff_zero (a : ℕ → Fin 2) : diff a 0 = 0 := by simp [diff]

private lemma diff_succ (a : ℕ → Fin 2) (T : ℕ) : diff a (T + 1) = diff a T + sgn (a T) := by
  simp [diff, sum_range_succ]

-- The total payoff of row `i` against the columns `col` of the rounds before `T`.
private lemma sum_mp_row (col : ℕ → Fin 2) (T : ℕ) (i : Fin 2) :
    ∑ s ∈ range T, MP i (col s) = sgn i * (diff col T : ℝ) := by
  simp only [mp_apply, diff, Int.cast_sum, mul_sum]

-- The total payoff of column `j` against the rows `row` of the rounds before `T`.
private lemma sum_mp_col (row : ℕ → Fin 2) (T : ℕ) (j : Fin 2) :
    ∑ s ∈ range T, MP (row s) j = sgn j * (diff row T : ℝ) := by
  simp only [mp_apply, diff, Int.cast_sum, mul_sum]
  exact sum_congr rfl fun s _ => mul_comm _ _

-- The two rows tie exactly when the difference of the column counts is `0`.
private lemma tie_row_iff (col : ℕ → Fin 2) (T : ℕ) :
    (∑ s ∈ range T, MP 0 (col s) = ∑ s ∈ range T, MP 1 (col s)) ↔ diff col T = 0 := by
  rw [sum_mp_row, sum_mp_row, sgn_zero, sgn_one]
  constructor
  · intro h
    have : (diff col T : ℝ) = 0 := by push_cast at h; linarith
    exact_mod_cast this
  · intro h
    rw [h]
    simp

-- The two columns tie exactly when the difference of the row counts is `0`.
private lemma tie_col_iff (row : ℕ → Fin 2) (T : ℕ) :
    (∑ s ∈ range T, MP (row s) 0 = ∑ s ∈ range T, MP (row s) 1) ↔ diff row T = 0 := by
  rw [sum_mp_col, sum_mp_col, sgn_zero, sgn_one]
  constructor
  · intro h
    have : (diff row T : ℝ) = 0 := by push_cast at h; linarith
    exact_mod_cast this
  · intro h
    rw [h]
    simp

-- A move of fictitious play is forced away from ties.
private lemma row_forced {row col : ℕ → Fin 2} {T : ℕ} (h : IsRowFPStep MP row col T) :
    (0 < diff col T → row T = 0) ∧ (diff col T < 0 → row T = 1) := by
  have h0 := h 0
  have h1 := h 1
  rw [sum_mp_row, sum_mp_row, sgn_zero] at h0
  rw [sum_mp_row, sum_mp_row, sgn_one] at h1
  push_cast at h0 h1
  constructor
  · intro hd
    have hd' : (0 : ℝ) < diff col T := by exact_mod_cast hd
    rcases fin_two_cases (row T) with hr | hr
    · exact hr
    · rw [hr, sgn_one] at h0
      push_cast at h0 h1
      linarith
  · intro hd
    have hd' : (diff col T : ℝ) < 0 := by exact_mod_cast hd
    rcases fin_two_cases (row T) with hr | hr
    · rw [hr, sgn_zero] at h1
      push_cast at h0 h1
      linarith
    · exact hr

private lemma col_forced {row col : ℕ → Fin 2} {T : ℕ} (h : IsColFPStep MP row col T) :
    (0 < diff row T → col T = 1) ∧ (diff row T < 0 → col T = 0) := by
  have h0 := h 0
  have h1 := h 1
  rw [sum_mp_col, sum_mp_col, sgn_zero] at h0
  rw [sum_mp_col, sum_mp_col, sgn_one] at h1
  push_cast at h0 h1
  constructor
  · intro hd
    have hd' : (0 : ℝ) < diff row T := by exact_mod_cast hd
    rcases fin_two_cases (col T) with hc | hc
    · rw [hc, sgn_zero] at h1
      push_cast at h0 h1
      linarith
    · exact hc
  · intro hd
    have hd' : (diff row T : ℝ) < 0 := by exact_mod_cast hd
    rcases fin_two_cases (col T) with hc | hc
    · exact hc
    · rw [hc, sgn_one] at h0
      push_cast at h0 h1
      linarith

-- Moves that follow the signs are moves of fictitious play.
private lemma isRowFPStep_of {row col : ℕ → Fin 2} {T : ℕ} (h1 : 0 < diff col T → row T = 0)
    (h2 : diff col T < 0 → row T = 1) : IsRowFPStep MP row col T := by
  intro k
  rw [sum_mp_row, sum_mp_row]
  rcases lt_trichotomy (diff col T) 0 with hd | hd | hd
  · have hd' : (diff col T : ℝ) < 0 := by exact_mod_cast hd
    rw [h2 hd, sgn_one]
    rcases fin_two_cases k with rfl | rfl
    · rw [sgn_zero]; push_cast; linarith
    · rw [sgn_one]
  · rw [hd]
    simp
  · have hd' : (0 : ℝ) < diff col T := by exact_mod_cast hd
    rw [h1 hd, sgn_zero]
    rcases fin_two_cases k with rfl | rfl
    · rw [sgn_zero]
    · rw [sgn_one]; push_cast; linarith

private lemma isColFPStep_of {row col : ℕ → Fin 2} {T : ℕ} (h1 : 0 < diff row T → col T = 1)
    (h2 : diff row T < 0 → col T = 0) : IsColFPStep MP row col T := by
  intro l
  rw [sum_mp_col, sum_mp_col]
  rcases lt_trichotomy (diff row T) 0 with hd | hd | hd
  · have hd' : (diff row T : ℝ) < 0 := by exact_mod_cast hd
    rw [h2 hd, sgn_zero]
    rcases fin_two_cases l with rfl | rfl
    · rw [sgn_zero]
    · rw [sgn_one]; push_cast; linarith
  · rw [hd]
    simp
  · have hd' : (0 : ℝ) < diff row T := by exact_mod_cast hd
    rw [h1 hd, sgn_one]
    rcases fin_two_cases l with rfl | rfl
    · rw [sgn_zero]; push_cast; linarith
    · rw [sgn_one]

/-! ### The duality gap of the average strategies -/

private lemma sup'_fin_two (f : Fin 2 → ℝ) : univ.sup' univ_nonempty f = max (f 0) (f 1) := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i _ => by
      rcases fin_two_cases i with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
  · exact max_le (le_sup' f (mem_univ 0)) (le_sup' f (mem_univ 1))

private lemma inf'_fin_two (f : Fin 2 → ℝ) : univ.inf' univ_nonempty f = min (f 0) (f 1) := by
  apply le_antisymm
  · exact le_min (inf'_le f (mem_univ 0)) (inf'_le f (mem_univ 1))
  · exact Finset.le_inf' _ _ fun i _ => by
      rcases fin_two_cases i with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _

-- The gap of the average strategies is `(|x| + |y|) / T` for the two differences of counts.
private lemma dualityGap_eq (row col : ℕ → Fin 2) {T : ℕ} (hT : 0 < T) :
    dualityGap MP (empiricalStrategy hT fun s : Fin T => row s)
        (empiricalStrategy hT fun s : Fin T => col s) =
      ((|diff col T| + |diff row T| : ℤ) : ℝ) / T := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hrow : ∀ i : Fin 2, (StdSimplex.single (R := ℝ) i).weights ⬝ᵥ
      (MP *ᵥ (empiricalStrategy hT fun s : Fin T => col s).weights) = sgn i * diff col T / T := by
    intro i
    have h := cumScore_eq_mul_payoff_empirical hT MP (fun s : Fin T => col s) i
    rw [cumScore, Fin.sum_univ_eq_sum_range (fun s => MP i (col s)), sum_mp_row] at h
    field_simp
    linarith
  have hcol : ∀ j : Fin 2, (empiricalStrategy hT fun s : Fin T => row s).weights ⬝ᵥ
      (MP *ᵥ (StdSimplex.single (R := ℝ) j).weights) = sgn j * diff row T / T := by
    intro j
    rw [empiricalStrategy, dotProduct_mulVec_avgStrategy_left]
    simp only [single_payoff_single]
    rw [Fin.sum_univ_eq_sum_range (fun s => MP (row s) j), sum_mp_col]
  rw [dualityGap, sup'_fin_two, inf'_fin_two, hrow, hrow, hcol, hcol, sgn_zero, sgn_one]
  push_cast
  set a : ℝ := (diff col T : ℝ)
  set b : ℝ := (diff row T : ℝ)
  have ha : max (1 * a / T) (-1 * a / T) = |a| / T := by
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h, max_eq_left]
      · ring
      · apply div_le_div_of_nonneg_right _ hT'.le; linarith
    · rw [abs_of_nonpos h, max_eq_right]
      · ring
      · apply div_le_div_of_nonneg_right _ hT'.le; linarith
  have hb : min (1 * b / T) (-1 * b / T) = -(|b| / T) := by
    rcases le_total 0 b with h | h
    · rw [abs_of_nonneg h, min_eq_right]
      · ring
      · apply div_le_div_of_nonneg_right _ hT'.le; linarith
    · rw [abs_of_nonpos h, min_eq_left]
      · ring
      · apply div_le_div_of_nonneg_right _ hT'.le; linarith
  rw [ha, hb]
  ring

/-! ### One round of the play of the differences -/

-- The progress along the current side of the square `|x| + |y| = d`.
private def prog (x y : ℤ) : ℤ :=
  if (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0) then |y|
  else if (0 < x ∧ y < 0) ∨ (x < 0 ∧ 0 < y) then |x| else |x| + |y|

private lemma prog_cases (x y : ℤ) :
    ((0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)) ∧ prog x y = |y| ∨
      ((0 < x ∧ y < 0) ∨ (x < 0 ∧ 0 < y)) ∧ prog x y = |x| ∨
        (x = 0 ∨ y = 0) ∧ prog x y = |x| + |y| := by
  unfold prog
  split_ifs with h1 h2
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr (Or.inl ⟨h2, rfl⟩)
  · refine Or.inr (Or.inr ⟨?_, rfl⟩)
    omega

-- The potential `d ^ 2 - 2 d + 4 p` of the distance `d = |x| + |y|` and the progress `p`.
private def pot (x y : ℤ) : ℤ := (|x| + |y|) ^ 2 - 2 * (|x| + |y|) + 4 * prog x y

-- One round from `(x, y)`, with the steps `u` of the column and `v` of the row forced away from
-- ties: the distance stays or grows by `2`, and it grows only from a point of an axis.
private lemma step {x y u v : ℤ} (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1)
    (h1 : 0 < x → v = 1) (h2 : x < 0 → v = -1) (h3 : 0 < y → u = -1) (h4 : y < 0 → u = 1) :
    (|x + u| + |y + v| = |x| + |y| ∧ prog (x + u) (y + v) ≤ prog x y + 1) ∨
      (|x + u| + |y + v| = |x| + |y| + 2 ∧ prog x y = |x| + |y| ∧
        prog (x + u) (y + v) ≤ 1) := by
  have A := prog_cases x y
  have B := prog_cases (x + u) (y + v)
  generalize prog x y = p at A ⊢
  generalize prog (x + u) (y + v) = q at B ⊢
  simp only [Int.abs_eq_natAbs] at A B ⊢
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    rcases lt_trichotomy x 0 with hx | hx | hx <;> rcases lt_trichotomy y 0 with hy | hy | hy <;>
    omega

-- The same round when the steps at a point of an axis make the distance grow: the progress
-- grows by exactly one, or the distance grows by `2` from the end of a side.
private lemma step_exact {x y u v : ℤ} (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1)
    (h1 : 0 < x → v = 1) (h2 : x < 0 → v = -1) (h3 : 0 < y → u = -1) (h4 : y < 0 → u = 1)
    (g1 : x = 0 → 0 < y → v = 1) (g2 : x = 0 → y < 0 → v = -1)
    (g3 : y = 0 → 0 < x → u = 1) (g4 : y = 0 → x < 0 → u = -1) (h0 : x ≠ 0 ∨ y ≠ 0) :
    (|x + u| + |y + v| = |x| + |y| ∧ prog (x + u) (y + v) = prog x y + 1) ∨
      (|x + u| + |y + v| = |x| + |y| + 2 ∧ prog x y = |x| + |y| ∧
        prog (x + u) (y + v) = 1) := by
  have A := prog_cases x y
  have B := prog_cases (x + u) (y + v)
  generalize prog x y = p at A ⊢
  generalize prog (x + u) (y + v) = q at B ⊢
  simp only [Int.abs_eq_natAbs] at A B ⊢
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
  · obtain rfl := h2 hx; obtain rfl := h4 hy; clear h1 h3 g1 g2 g3 g4 hu hv; omega
  · obtain rfl := h2 hx; obtain rfl := g4 rfl hx; clear h1 h3 h4 g1 g2 g3 hu hv; omega
  · obtain rfl := h2 hx; obtain rfl := h3 hy; clear h1 h4 g1 g2 g3 g4 hu hv; omega
  · obtain rfl := g2 rfl hy; obtain rfl := h4 hy; clear h1 h2 h3 g1 g3 g4 hu hv; omega
  · omega
  · obtain rfl := g1 rfl hy; obtain rfl := h3 hy; clear h1 h2 h4 g2 g3 g4 hu hv; omega
  · obtain rfl := h1 hx; obtain rfl := h4 hy; clear h2 h3 g1 g2 g3 g4 hu hv; omega
  · obtain rfl := h1 hx; obtain rfl := g3 rfl hx; clear h2 h3 h4 g1 g2 g4 hu hv; omega
  · obtain rfl := h1 hx; obtain rfl := h3 hy; clear h2 h4 g1 g2 g3 g4 hu hv; omega

-- The growing steps at the axes persist when a tied player repeats its last step.
private lemma step_growth {x y u v u' v' : ℤ} (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1)
    (h1 : 0 < x → v = 1) (h2 : x < 0 → v = -1) (h3 : 0 < y → u = -1) (h4 : y < 0 → u = 1)
    (g1 : x = 0 → 0 < y → v = 1) (g2 : x = 0 → y < 0 → v = -1)
    (g3 : y = 0 → 0 < x → u = 1) (g4 : y = 0 → x < 0 → u = -1)
    (k1 : x + u = 0 → v' = v) (k2 : y + v = 0 → u' = u) :
    (x + u = 0 → 0 < y + v → v' = 1) ∧ (x + u = 0 → y + v < 0 → v' = -1) ∧
      (y + v = 0 → 0 < x + u → u' = 1) ∧ (y + v = 0 → x + u < 0 → u' = -1) ∧
        (x + u ≠ 0 ∨ y + v ≠ 0) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    rcases lt_trichotomy x 0 with hx | hx | hx <;> rcases lt_trichotomy y 0 with hy | hy | hy <;>
    omega

private lemma pot_le {x y u v : ℤ}
    (h : (|x + u| + |y + v| = |x| + |y| ∧ prog (x + u) (y + v) ≤ prog x y + 1) ∨
      (|x + u| + |y + v| = |x| + |y| + 2 ∧ prog x y = |x| + |y| ∧
        prog (x + u) (y + v) ≤ 1)) :
    pot (x + u) (y + v) ≤ pot x y + 4 := by
  unfold pot
  rcases h with ⟨hd, hp⟩ | ⟨hd, hp, hq⟩
  · rw [hd]; linarith
  · rw [hd, hp]; nlinarith

private lemma pot_eq {x y u v : ℤ}
    (h : (|x + u| + |y + v| = |x| + |y| ∧ prog (x + u) (y + v) = prog x y + 1) ∨
      (|x + u| + |y + v| = |x| + |y| + 2 ∧ prog x y = |x| + |y| ∧
        prog (x + u) (y + v) = 1)) :
    pot (x + u) (y + v) = pot x y + 4 := by
  unfold pot
  rcases h with ⟨hd, hp⟩ | ⟨hd, hp, hq⟩
  · rw [hd, hp]; ring
  · rw [hd, hp, hq]; ring

private lemma one_le_prog {x y : ℤ} (h : x ≠ 0 ∨ y ≠ 0) : 1 ≤ prog x y := by
  have A := prog_cases x y
  generalize prog x y = p at A
  simp only [Int.abs_eq_natAbs] at A
  omega

private lemma prog_le (x y : ℤ) : prog x y ≤ |x| + |y| := by
  have A := prog_cases x y
  generalize prog x y = p at A
  simp only [Int.abs_eq_natAbs] at A ⊢
  omega

/-! ### Every fictitious play -/

-- The invariant of every fictitious play of matching pennies.
private lemma fp_invariant {row col : ℕ → Fin 2} (h : IsFictitiousPlay MP row col) (T : ℕ) :
    pot (diff col T) (diff row T) ≤ 4 * T ∧ (diff col T + diff row T) % 2 = 0 ∧
      (0 < T → 2 ≤ |diff col T| + |diff row T|) := by
  induction T with
  | zero => simp [diff_zero, pot, prog]
  | succ T ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    obtain ⟨hr1, hr2⟩ := row_forced (h T).1
    obtain ⟨hc1, hc2⟩ := col_forced (h T).2
    have core := step (sgn_cases (col T)) (sgn_cases (row T))
      (fun hx => by rw [hr1 hx]; rfl) (fun hx => by rw [hr2 hx]; rfl)
      (fun hy => by rw [hc1 hy]; rfl) (fun hy => by rw [hc2 hy]; rfl)
    have hu := sgn_cases (col T)
    have hv := sgn_cases (row T)
    rw [diff_succ, diff_succ]
    refine ⟨?_, ?_, fun _ => ?_⟩
    · have := pot_le core
      push_cast
      linarith
    · rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] <;> omega
    · rcases Nat.eq_zero_or_pos T with rfl | hT
      · rw [diff_zero, diff_zero]
        rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] <;> norm_num
      · have := ih3 hT
        rcases core with ⟨hd, -⟩ | ⟨hd, -⟩ <;> rw [hd] <;> omega

-- The distance after `T ≥ 1` rounds of every fictitious play is at most `2 k` when
-- `T ≤ k ^ 2 + k`.
private lemma distance_le {row col : ℕ → Fin 2} (h : IsFictitiousPlay MP row col) {T k : ℕ}
    (hT : 0 < T) (hk : T ≤ k ^ 2 + k) : |diff col T| + |diff row T| ≤ 2 * k := by
  obtain ⟨h1, h2, h3⟩ := fp_invariant h T
  have hd := h3 hT
  have hp := one_le_prog (x := diff col T) (y := diff row T) (by
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at hd
    norm_num at hd)
  obtain ⟨j, hj⟩ : ∃ j : ℤ, |diff col T| + |diff row T| = 2 * j := by
    refine ⟨(|diff col T| + |diff row T|) / 2, ?_⟩
    simp only [Int.abs_eq_natAbs]
    omega
  unfold pot at h1
  rw [hj] at h1 hd ⊢
  have hk' : (T : ℤ) ≤ (k : ℤ) ^ 2 + k := by exact_mod_cast hk
  by_contra hc
  push Not at hc
  have hjk : (k : ℤ) + 1 ≤ j := by omega
  nlinarith

/-! ### The two plays -/

private lemma play_succ (keep : Bool) (t : ℕ) :
    (tieRulePlay keep (t + 1)).1.1 = (tieRulePlay keep t).1.1 + sgn (tieRulePlay keep t).2.2 ∧
      (tieRulePlay keep (t + 1)).1.2 =
        (tieRulePlay keep t).1.2 + sgn (tieRulePlay keep t).2.1 ∧
      (tieRulePlay keep (t + 1)).2.1 =
        (if 0 < (tieRulePlay keep (t + 1)).1.1 then 0
          else if (tieRulePlay keep (t + 1)).1.1 < 0 then 1
          else if keep then (tieRulePlay keep t).2.1 else Fin.rev (tieRulePlay keep t).2.1) ∧
      (tieRulePlay keep (t + 1)).2.2 =
        (if (tieRulePlay keep (t + 1)).1.2 < 0 then 0
          else if 0 < (tieRulePlay keep (t + 1)).1.2 then 1
          else if keep then (tieRulePlay keep t).2.2 else Fin.rev (tieRulePlay keep t).2.2) := by
  rcases hp : tieRulePlay keep t with ⟨⟨x, y⟩, ⟨r, c⟩⟩
  rw [tieRulePlay.eq_2, hp]
  exact ⟨rfl, rfl, rfl, rfl⟩

-- The first two components are the differences of the counts of the actions played before.
private lemma play_fst (keep : Bool) (t : ℕ) :
    (tieRulePlay keep t).1.1 = diff (fun s => (tieRulePlay keep s).2.2) t ∧
      (tieRulePlay keep t).1.2 = diff (fun s => (tieRulePlay keep s).2.1) t := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    obtain ⟨e1, e2, -, -⟩ := play_succ keep t
    rw [e1, e2, diff_succ, diff_succ, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

-- The actions of the two plays follow the signs of the differences.
private lemma play_forced (keep : Bool) (t : ℕ) :
    (0 < (tieRulePlay keep t).1.1 → (tieRulePlay keep t).2.1 = 0) ∧
      ((tieRulePlay keep t).1.1 < 0 → (tieRulePlay keep t).2.1 = 1) ∧
      (0 < (tieRulePlay keep t).1.2 → (tieRulePlay keep t).2.2 = 1) ∧
      ((tieRulePlay keep t).1.2 < 0 → (tieRulePlay keep t).2.2 = 0) := by
  rcases t with _ | t
  · simp [tieRulePlay]
  · obtain ⟨-, -, e3, e4⟩ := play_succ keep t
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [e3, ite_eq_left h]
    · rw [e3, ite_eq_right (by omega), ite_eq_left h]
    · rw [e4, ite_eq_right (by omega), ite_eq_left h]
    · rw [e4, ite_eq_left h]

private lemma play_succ_congr {keep : Bool} {s t : ℕ}
    (h : tieRulePlay keep s = tieRulePlay keep t) :
    tieRulePlay keep (s + 1) = tieRulePlay keep (t + 1) := by
  rw [tieRulePlay.eq_2, tieRulePlay.eq_2, h]

/-! ### Documented results -/

/-- **In matching pennies, after $T \ge 1$ rounds of every fictitious play, with ties broken in any
way, the average strategies have duality gap at least $2 / T$.** Let $A$ be the matrix of matching
pennies on the actions $\{0, 1\}$: $A_{ij} = 1$ if $i = j$ and $A_{ij} = -1$ if $i \ne j$, the
amount that the column player pays to the row player. Let $i_0, i_1, \dots$ and $j_0, j_1, \dots$ be
the actions of the row and the column player in a fictitious play: in every round $t$, $i_t$
maximizes $\sum_{s < t} A_{i j_s}$ over $i$ and $j_t$ minimizes $\sum_{s < t} A_{i_s j}$ over $j$,
ties being broken in any way. For $T \ge 1$ let $\bar p$ and $\bar q$ be the average strategies
after $T$ rounds, the empirical distributions of $i_0, \dots, i_{T-1}$ and of $j_0, \dots, j_{T-1}$,
and let $G_T = \max_i (A \bar q)_i - \min_j (\bar p^\top A)_j$ be their duality gap. Then
$G_T \ge 2 / T$.

Source: derived here. The general question, how fast fictitious play approaches the value of a
zero-sum game, is in substance that of S. Karlin, *Mathematical Methods and Theory in Games,
Programming, and Economics*, Addison-Wesley (1959), and of C. Daskalakis and Q. Pan, *A
counter-example to Karlin's strong conjecture for fictitious play*, 55th IEEE Symposium on
Foundations of Computer Science (FOCS 2014). -/
theorem two_div_le_dualityGap {row col : ℕ → Fin 2} (h : IsFictitiousPlay MP row col) {T : ℕ}
    (hT : 0 < T) :
    2 / (T : ℝ) ≤ dualityGap MP (empiricalStrategy hT fun s : Fin T => row s)
      (empiricalStrategy hT fun s : Fin T => col s) := by
  rw [dualityGap_eq row col hT]
  have hd := (fp_invariant h T).2.2 hT
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  apply div_le_div_of_nonneg_right _ hT'.le
  exact_mod_cast hd

/-- **In matching pennies, after $T \ge 1$ rounds of every fictitious play, with ties broken in any
way, the average strategies have duality gap at most $2k / T$ for every natural number $k$ with
$T \le k^2 + k$, in particular for the least one, and at most $(2\sqrt{T} + 1) / T$.** Let $A$ be
the matrix of matching pennies on the actions $\{0, 1\}$: $A_{ij} = 1$ if $i = j$ and $A_{ij} = -1$
if $i \ne j$, the amount that the column player pays to the row player. Let $i_0, i_1, \dots$ and
$j_0, j_1, \dots$ be the actions of the row and the column player in a fictitious play: in every
round $t$, $i_t$ maximizes $\sum_{s < t} A_{i j_s}$ over $i$ and $j_t$ minimizes
$\sum_{s < t} A_{i_s j}$ over $j$, ties being broken in any way. For $T \ge 1$ let $\bar p$ and
$\bar q$ be the average strategies after $T$ rounds, the empirical distributions of
$i_0, \dots, i_{T-1}$ and of $j_0, \dots, j_{T-1}$, and let
$G_T = \max_i (A \bar q)_i - \min_j (\bar p^\top A)_j$ be their duality gap. Then $G_T \le 2k / T$
for every natural number $k$ with $T \le k^2 + k$, and $G_T \le (2 \sqrt{T} + 1) / T$.

Source: in substance, a gap of order $1/\sqrt{T}$ for games with diagonal payoff matrices, of which
matching pennies is one up to adding a constant and scaling, with ties broken lexicographically, is
in J. Abernethy, K. A. Lai and A. Wibisono, *Fast convergence of fictitious play for diagonal payoff
matrices*, ACM-SIAM Symposium on Discrete Algorithms (SODA 2021). Derived here: the bound $2k/T$ for
every rule for ties, with its proof. The general question, how fast fictitious play approaches the
value of a zero-sum game, is in substance that of S. Karlin, *Mathematical Methods and Theory in
Games, Programming, and Economics*, Addison-Wesley (1959), and of C. Daskalakis and Q. Pan, *A
counter-example to Karlin's strong conjecture for fictitious play*, 55th IEEE Symposium on
Foundations of Computer Science (FOCS 2014). -/
theorem dualityGap_le {row col : ℕ → Fin 2} (h : IsFictitiousPlay MP row col) {T : ℕ}
    (hT : 0 < T) :
    (∀ k : ℕ, T ≤ k ^ 2 + k → dualityGap MP (empiricalStrategy hT fun s : Fin T => row s)
      (empiricalStrategy hT fun s : Fin T => col s) ≤ 2 * k / T) ∧
    dualityGap MP (empiricalStrategy hT fun s : Fin T => row s)
      (empiricalStrategy hT fun s : Fin T => col s) ≤ (2 * √T + 1) / T := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hk : ∀ k : ℕ, T ≤ k ^ 2 + k → dualityGap MP (empiricalStrategy hT fun s : Fin T => row s)
      (empiricalStrategy hT fun s : Fin T => col s) ≤ 2 * k / T := by
    intro k hk
    rw [dualityGap_eq row col hT]
    apply div_le_div_of_nonneg_right _ hT'.le
    exact_mod_cast distance_le h hT hk
  refine ⟨hk, ?_⟩
  have hex : ∃ k : ℕ, T ≤ k ^ 2 + k := ⟨T, by nlinarith⟩
  obtain ⟨k, hk1, hkmin⟩ : ∃ k : ℕ, T ≤ k ^ 2 + k ∧ ∀ j < k, ¬ T ≤ j ^ 2 + j :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  rcases k with _ | m
  · omega
  have hm : ¬ T ≤ m ^ 2 + m := hkmin m (by omega)
  have hm' : (m : ℝ) ^ 2 + m + 1 ≤ T := by
    have : m ^ 2 + m + 1 ≤ T := by omega
    exact_mod_cast this
  have hsq : (m : ℝ) + 1 / 2 ≤ √T := Real.le_sqrt_of_sq_le (by nlinarith)
  calc _ ≤ 2 * ((m + 1 : ℕ) : ℝ) / T := hk _ hk1
    _ ≤ (2 * √T + 1) / T := by
        apply div_le_div_of_nonneg_right _ hT'.le
        push_cast
        linarith

/-- **The plays of matching pennies that break ties by repeating or by switching are fictitious
plays; their differences are the numbers of rounds before with action $0$ minus those with action
$1$, and the totals of the row (column) player tie exactly when $x_t = 0$ ($y_t = 0$).** Let $A$ be
the matrix of matching pennies on the actions $\{0, 1\}$: $A_{ij} = 1$ if $i = j$ and $A_{ij} = -1$
if $i \ne j$. For a Boolean $b$, let $i_t, j_t$ be the actions and $x_t, y_t$ the differences of
round $t$ of the play of matching pennies in which both players play $0$ in round $0$, with
$x_0 = y_0 = 0$; $x_{t+1}$ is $x_t + 1$ if $j_t = 0$ and $x_t - 1$ if $j_t = 1$, and $y_{t+1}$ is
$y_t + 1$ if $i_t = 0$ and $y_t - 1$ if $i_t = 1$; in round $t \ge 1$ the row player plays $0$ if
$x_t > 0$ and $1$ if $x_t < 0$, the column player plays $1$ if $y_t > 0$ and $0$ if $y_t < 0$, and a
player whose difference is $0$ repeats its action of round $t - 1$ if $b$ is true and plays the
other action if $b$ is false. Then, for every round $t$, $i_t$ maximizes $\sum_{s < t} A_{i j_s}$
over $i$ and $j_t$ minimizes $\sum_{s < t} A_{i_s j}$ over $j$; $x_t$ is the number of rounds
$s < t$ with $j_s = 0$ minus the number with $j_s = 1$, and $y_t$ the same difference for the
actions $i_s$; and $\sum_{s < t} A_{0 j_s} = \sum_{s < t} A_{1 j_s}$ exactly when $x_t = 0$, and
$\sum_{s < t} A_{i_s 0} = \sum_{s < t} A_{i_s 1}$ exactly when $y_t = 0$.

Source: derived here, for the fictitious play of G. W. Brown, *Iterative solution of games by
fictitious play*, in T. C. Koopmans (ed.), *Activity Analysis of Production and Allocation*, Wiley
(1951). -/
theorem isFictitiousPlay_tieRulePlay (keep : Bool) :
    IsFictitiousPlay MP (fun t => (tieRulePlay keep t).2.1) (fun t => (tieRulePlay keep t).2.2) ∧
      (∀ t, (tieRulePlay keep t).1.1 =
          ∑ s ∈ range t, if (tieRulePlay keep s).2.2 = 0 then 1 else -1) ∧
      (∀ t, (tieRulePlay keep t).1.2 =
          ∑ s ∈ range t, if (tieRulePlay keep s).2.1 = 0 then 1 else -1) ∧
      ∀ t, ((∑ s ∈ range t, MP 0 (tieRulePlay keep s).2.2 =
          ∑ s ∈ range t, MP 1 (tieRulePlay keep s).2.2) ↔ (tieRulePlay keep t).1.1 = 0) ∧
        ((∑ s ∈ range t, MP (tieRulePlay keep s).2.1 0 =
          ∑ s ∈ range t, MP (tieRulePlay keep s).2.1 1) ↔ (tieRulePlay keep t).1.2 = 0) := by
  refine ⟨fun t => ?_, fun t => (play_fst keep t).1, fun t => (play_fst keep t).2, fun t => ?_⟩
  · obtain ⟨f1, f2, f3, f4⟩ := play_forced keep t
    rw [(play_fst keep t).1] at f1 f2
    rw [(play_fst keep t).2] at f3 f4
    exact ⟨isRowFPStep_of f1 f2, isColFPStep_of f3 f4⟩
  · rw [tie_row_iff (fun s => (tieRulePlay keep s).2.2), tie_col_iff
      (fun s => (tieRulePlay keep s).2.1), (play_fst keep t).1, (play_fst keep t).2]
    exact ⟨Iff.rfl, Iff.rfl⟩

-- The whole state of the play with switching repeats with period `8` from round `1` on.
private lemma tieRulePlay_false_period {t : ℕ} (ht : 1 ≤ t) :
    tieRulePlay false (t + 8) = tieRulePlay false t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t _ ih => exact play_succ_congr ih

/-- **In the play of matching pennies in which both players play $0$ in round $0$ and a tied player
switches its action, the actions of round $t + 8$ are those of round $t$ for every $t \ge 1$.** Let
$i_t, j_t$ be the actions and $x_t, y_t$ the differences of round $t$ of the play of matching
pennies in which both players play $0$ in round $0$, with $x_0 = y_0 = 0$; $x_{t+1}$ is $x_t + 1$ if
$j_t = 0$ and $x_t - 1$ if $j_t = 1$, and $y_{t+1}$ is $y_t + 1$ if $i_t = 0$ and $y_t - 1$ if
$i_t = 1$; in round $t \ge 1$ the row player plays $0$ if $x_t > 0$ and $1$ if $x_t < 0$, the column
player plays $1$ if $y_t > 0$ and $0$ if $y_t < 0$, and a player whose difference is $0$ plays the
action that it did not play in round $t - 1$. Then $(i_{t+8}, j_{t+8}) = (i_t, j_t)$ for every
$t \ge 1$.

Source: derived here. -/
theorem tieRulePlay_false_add_eight {t : ℕ} (ht : 1 ≤ t) :
    (tieRulePlay false (t + 8)).2 = (tieRulePlay false t).2 := by
  rw [tieRulePlay_false_period ht]

-- With switching, the distance is `2` from round `1` on.
private lemma tieRulePlay_false_distance {t : ℕ} (ht : 1 ≤ t) :
    |(tieRulePlay false t).1.1| + |(tieRulePlay false t).1.2| = 2 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.lt_or_ge t 9 with h9 | h9
    · interval_cases t <;> decide
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 8 := ⟨t - 8, by omega⟩
      rw [tieRulePlay_false_period (by omega)]
      exact ih s (by omega) (by omega)

/-- **In the play of matching pennies in which both players play $0$ in round $0$ and a tied player
switches its action, the average strategies have duality gap exactly $2 / T$ after every $T \ge 1$
rounds.** Let $A$ be the matrix of matching pennies on the actions $\{0, 1\}$: $A_{ij} = 1$ if
$i = j$ and $A_{ij} = -1$ if $i \ne j$. Let $i_t, j_t$ be the actions and $x_t, y_t$ the differences
of round $t$ of the play of matching pennies in which both players play $0$ in round $0$, with
$x_0 = y_0 = 0$; $x_{t+1}$ is $x_t + 1$ if $j_t = 0$ and $x_t - 1$ if $j_t = 1$, and $y_{t+1}$ is
$y_t + 1$ if $i_t = 0$ and $y_t - 1$ if $i_t = 1$; in round $t \ge 1$ the row player plays $0$ if
$x_t > 0$ and $1$ if $x_t < 0$, the column player plays $1$ if $y_t > 0$ and $0$ if $y_t < 0$, and a
player whose difference is $0$ plays the action that it did not play in round $t - 1$. For $T \ge 1$
let $\bar p$ and $\bar q$ be the empirical distributions of $i_0, \dots, i_{T-1}$ and of
$j_0, \dots, j_{T-1}$. Then $\max_i (A \bar q)_i - \min_j (\bar p^\top A)_j = 2 / T$.

Source: derived here. The general question, how fast fictitious play approaches the value of a
zero-sum game, is in substance that of S. Karlin, *Mathematical Methods and Theory in Games,
Programming, and Economics*, Addison-Wesley (1959), and of C. Daskalakis and Q. Pan, *A
counter-example to Karlin's strong conjecture for fictitious play*, 55th IEEE Symposium on
Foundations of Computer Science (FOCS 2014). -/
theorem dualityGap_tieRulePlay_false {T : ℕ} (hT : 0 < T) :
    dualityGap MP (empiricalStrategy hT fun s : Fin T => (tieRulePlay false s).2.1)
      (empiricalStrategy hT fun s : Fin T => (tieRulePlay false s).2.2) = 2 / T := by
  rw [dualityGap_eq (fun s => (tieRulePlay false s).2.1) (fun s => (tieRulePlay false s).2.2) hT,
    ← (play_fst false T).1, ← (play_fst false T).2, tieRulePlay_false_distance hT]
  norm_num

-- The invariant of the play with repetition: the potential after `t` rounds is `4 t`, the
-- steps at the axes make the distance grow, and the point is not the origin.
private def GrowInv (p : (ℤ × ℤ) × (Fin 2 × Fin 2)) (t : ℕ) : Prop :=
  pot p.1.1 p.1.2 = 4 * t ∧ (p.1.1 = 0 → 0 < p.1.2 → sgn p.2.1 = 1) ∧
    (p.1.1 = 0 → p.1.2 < 0 → sgn p.2.1 = -1) ∧ (p.1.2 = 0 → 0 < p.1.1 → sgn p.2.2 = 1) ∧
    (p.1.2 = 0 → p.1.1 < 0 → sgn p.2.2 = -1) ∧ (p.1.1 ≠ 0 ∨ p.1.2 ≠ 0)

private lemma tieRulePlay_true_invariant {t : ℕ} (ht : 1 ≤ t) :
    GrowInv (tieRulePlay true t) t := by
  induction t, ht using Nat.le_induction with
  | base => unfold GrowInv; decide
  | succ t ht ih =>
    obtain ⟨i1, g1, g2, g3, g4, h0⟩ := ih
    obtain ⟨f1, f2, f3, f4⟩ := play_forced true t
    obtain ⟨e1, e2, e3, e4⟩ := play_succ true t
    have hu := sgn_cases (tieRulePlay true t).2.2
    have hv := sgn_cases (tieRulePlay true t).2.1
    have h1 : 0 < (tieRulePlay true t).1.1 → sgn (tieRulePlay true t).2.1 = 1 :=
      fun hx => by rw [f1 hx]; rfl
    have h2 : (tieRulePlay true t).1.1 < 0 → sgn (tieRulePlay true t).2.1 = -1 :=
      fun hx => by rw [f2 hx]; rfl
    have h3 : 0 < (tieRulePlay true t).1.2 → sgn (tieRulePlay true t).2.2 = -1 :=
      fun hy => by rw [f3 hy]; rfl
    have h4 : (tieRulePlay true t).1.2 < 0 → sgn (tieRulePlay true t).2.2 = 1 :=
      fun hy => by rw [f4 hy]; rfl
    have k1 : (tieRulePlay true t).1.1 + sgn (tieRulePlay true t).2.2 = 0 →
        sgn (tieRulePlay true (t + 1)).2.1 = sgn (tieRulePlay true t).2.1 := by
      intro hx
      rw [← e1] at hx
      rw [e3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    have k2 : (tieRulePlay true t).1.2 + sgn (tieRulePlay true t).2.1 = 0 →
        sgn (tieRulePlay true (t + 1)).2.2 = sgn (tieRulePlay true t).2.2 := by
      intro hy
      rw [← e2] at hy
      rw [e4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    have ex := step_exact hu hv h1 h2 h3 h4 g1 g2 g3 g4 h0
    have gr := step_growth hu hv h1 h2 h3 h4 g1 g2 g3 g4 k1 k2
    unfold GrowInv
    rw [e1, e2]
    refine ⟨?_, gr⟩
    rw [pot_eq ex, i1]
    push_cast
    ring

/-- **In the play of matching pennies in which both players play $0$ in round $0$ and a tied player
repeats its action, the average strategies after $T \ge 1$ rounds have duality gap $2k / T$ for
every natural number $k$ with $k^2 - k + 1 \le T \le k^2 + k$, and such a $k$ exists.** Let $A$ be
the matrix of matching pennies on the actions $\{0, 1\}$: $A_{ij} = 1$ if $i = j$ and $A_{ij} = -1$
if $i \ne j$. Let $i_t, j_t$ be the actions and $x_t, y_t$ the differences of round $t$ of the play
of matching pennies in which both players play $0$ in round $0$, with $x_0 = y_0 = 0$; $x_{t+1}$ is
$x_t + 1$ if $j_t = 0$ and $x_t - 1$ if $j_t = 1$, and $y_{t+1}$ is $y_t + 1$ if $i_t = 0$ and
$y_t - 1$ if $i_t = 1$; in round $t \ge 1$ the row player plays $0$ if $x_t > 0$ and $1$ if
$x_t < 0$, the column player plays $1$ if $y_t > 0$ and $0$ if $y_t < 0$, and a player whose
difference is $0$ repeats its action of round $t - 1$. For $T \ge 1$ let $\bar p$ and $\bar q$ be
the empirical distributions of $i_0, \dots, i_{T-1}$ and of $j_0, \dots, j_{T-1}$. Then
$\max_i (A \bar q)_i - \min_j (\bar p^\top A)_j = 2k / T$ for every natural number $k$ with
$k^2 - k + 1 \le T \le k^2 + k$, and there is such a $k$.

Source: derived here. The general question, how fast fictitious play approaches the value of a
zero-sum game, is in substance that of S. Karlin, *Mathematical Methods and Theory in Games,
Programming, and Economics*, Addison-Wesley (1959), and of C. Daskalakis and Q. Pan, *A
counter-example to Karlin's strong conjecture for fictitious play*, 55th IEEE Symposium on
Foundations of Computer Science (FOCS 2014). -/
theorem dualityGap_tieRulePlay_true {T : ℕ} (hT : 0 < T) :
    (∀ k : ℕ, k ^ 2 - k + 1 ≤ T → T ≤ k ^ 2 + k →
      dualityGap MP (empiricalStrategy hT fun s : Fin T => (tieRulePlay true s).2.1)
        (empiricalStrategy hT fun s : Fin T => (tieRulePlay true s).2.2) = 2 * k / T) ∧
      ∃ k : ℕ, k ^ 2 - k + 1 ≤ T ∧ T ≤ k ^ 2 + k := by
  obtain ⟨i1, -, -, -, -, h0⟩ := tieRulePlay_true_invariant hT
  have hpar := (fp_invariant (isFictitiousPlay_tieRulePlay true).1 T).2.1
  rw [← (play_fst true T).1, ← (play_fst true T).2] at hpar
  set x := (tieRulePlay true T).1.1
  set y := (tieRulePlay true T).1.2
  have hp1 := one_le_prog h0
  have hp2 := prog_le x y
  obtain ⟨j, hj⟩ : ∃ j : ℤ, |x| + |y| = 2 * j := by
    refine ⟨(|x| + |y|) / 2, ?_⟩
    simp only [Int.abs_eq_natAbs]
    omega
  unfold pot at i1
  rw [hj] at i1 hp2
  have hj0 : 0 ≤ j := by nlinarith
  have hlo : 4 * j ^ 2 - 4 * j + 4 ≤ 4 * (T : ℤ) := by nlinarith
  have hhi : 4 * (T : ℤ) ≤ 4 * j ^ 2 + 4 * j := by nlinarith
  refine ⟨fun k hk1 hk2 => ?_, ⟨j.toNat, ?_, ?_⟩⟩
  · have hk1' : (k : ℤ) ^ 2 - k + 1 ≤ T := by
      have : k ≤ k ^ 2 := by nlinarith
      have h' : ((k ^ 2 - k + 1 : ℕ) : ℤ) ≤ T := by exact_mod_cast hk1
      push_cast [this] at h'
      linarith
    have hk2' : (T : ℤ) ≤ (k : ℤ) ^ 2 + k := by exact_mod_cast hk2
    have hjk : j = k := by
      apply le_antisymm
      · by_contra hc
        push Not at hc
        have : (k : ℤ) + 1 ≤ j := by omega
        nlinarith
      · by_contra hc
        push Not at hc
        have : j + 1 ≤ (k : ℤ) := by omega
        nlinarith
    rw [dualityGap_eq (fun s => (tieRulePlay true s).2.1) (fun s => (tieRulePlay true s).2.2) hT,
      ← (play_fst true T).1, ← (play_fst true T).2]
    change (((|x| + |y| : ℤ)) : ℝ) / T = _
    rw [hj, hjk]
    push_cast
    ring
  · have : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj0
    have h' : ((j.toNat : ℤ)) ^ 2 - j.toNat + 1 ≤ T := by rw [this]; linarith
    have hle : j.toNat ≤ j.toNat ^ 2 := by nlinarith
    have : ((j.toNat ^ 2 - j.toNat + 1 : ℕ) : ℤ) ≤ T := by push_cast [hle]; linarith
    exact_mod_cast this
  · have : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj0
    have : (T : ℤ) ≤ (j.toNat : ℤ) ^ 2 + j.toNat := by rw [this]; linarith
    exact_mod_cast this

end Cslib.MachineLearning.FictitiousPlayMatchingPennies

end
