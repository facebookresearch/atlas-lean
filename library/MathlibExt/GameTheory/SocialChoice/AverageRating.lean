/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.StrategicGame
public import Mathlib.Topology.UnitInterval
public import MathlibExt.Probability.FiniteProbability
import MathlibExt.Probability.MarkovChain.FiniteJumpObservables
import Mathlib.Tactic

/-!
# Pure Nash equilibria when raters report scores and the average decides

Raters report numbers in $[0, 1]$ and the outcome is their average: $n \ge 1$ raters have scores
$t_1, \dots, t_n$, in $[0, 1]$ or any reals, report $r_1, \dots, r_n$ in $[0, 1]$, and rater $i$ has
the payoff $-|x - t_i|$, where $x = (r_1 + \dots + r_n)/n$. The reports form a pure Nash equilibrium
if and only if every rater whose score is above the outcome reports $1$ and every rater whose score
is below it reports $0$; raters whose scores equal $x$ have no further condition, provided that the
reports still average $x$. Every pure Nash equilibrium has the same outcome, the unique $x$ with
$\#\{i : t_i > x\} \le n x \le \#\{i : t_i \ge x\}$, and a pure Nash equilibrium exists.

* `outcome`, `game`: the average of the reports, and the rating game with payoffs $-|x - t_i|$.
* `isNash_iff`: when $n \ge 1$ raters with scores $t_1, \dots, t_n$, in $[0, 1]$ or any reals,
  report numbers in $[0, 1]$, the outcome $x$ is their average and rater $i$ has the payoff
  $-|x - t_i|$, the reports form a pure Nash equilibrium if and only if the raters above the outcome
  report $1$ and the raters below it report $0$.
* `count_of_isNash`: when $n \ge 1$ raters with scores $t_1, \dots, t_n$, in $[0, 1]$ or any reals,
  report numbers in $[0, 1]$, the outcome $x$ is their average and rater $i$ has the payoff
  $-|x - t_i|$, the outcome $x$ of every pure Nash equilibrium is the unique real with
  $\#\{i : t_i > x\} \le n x \le \#\{i : t_i \ge x\}$.
* `outcome_eq_of_isNash`: when $n \ge 1$ raters with scores $t_1, \dots, t_n$, in $[0, 1]$ or any
  reals, report numbers in $[0, 1]$, the outcome $x$ is their average and rater $i$ has the payoff
  $-|x - t_i|$, all pure Nash equilibria have the same outcome.
* `exists_isNash`: when $n \ge 1$ raters with scores $t_1, \dots, t_n$, in $[0, 1]$ or any reals,
  report numbers in $[0, 1]$, the outcome $x$ is their average and rater $i$ has the payoff
  $-|x - t_i|$, a pure Nash equilibrium exists.

**Reading.** Raters with the scores $0.1$, $0.2$ and $0.9$ would average $0.4$ by reporting their
scores, which is not a pure Nash equilibrium; in every pure Nash equilibrium the outcome is $1/3$,
reached when the first two report $0$ and the third reports $1$. One rater of score $1$ against
three of score $0$ moves the outcome to $1/4$ (tests).

## References

* R. Renault and A. Trannoy, *Protecting minorities through the average voting rule*, Journal of
  Public Economic Theory 7 (2005).
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.AverageRating

open Finset
open scoped unitInterval

variable {n : ℕ}

/-- **The average of the reports.** For $n$ raters with reports $r_1, \dots, r_n$ in $[0, 1]$, the
value $(r_1 + \dots + r_n)/n$; it is $0$ when $n = 0$, by Lean's $x/0 = 0$.

Source: introduced here, as notation; in substance, the average rule of R. Renault and A. Trannoy,
*Protecting minorities through the average voting rule*, Journal of Public Economic Theory 7 (2005).
-/
noncomputable def outcome (r : Fin n → I) : ℝ :=
  MathlibExt.Probability.FiniteProbability.sampleMean fun i => (r i : ℝ)

/-- **The rating game of the average rule.** For scores $t_1, \dots, t_n$, real numbers, the game
whose players are $n$ raters, whose strategies are reports in $[0, 1]$, and in which the payoff of
rater $i$ is $-|x - t_i|$, where $x$ is the average of the reports.

Source: introduced here, as notation; in substance, the average rule with strategic voters of R.
Renault and A. Trannoy, *Protecting minorities through the average voting rule*, Journal of Public
Economic Theory 7 (2005). -/
noncomputable def game (t : Fin n → ℝ) : StrategicGame (Fin n) (fun _ => I) where
  payoff i r := -|outcome r - t i|
  strategy_nonempty _ := inferInstance

-- The outcome is the sum of the reports divided by `n`.
private lemma outcome_eq (r : Fin n → I) : outcome r = (∑ i, (r i : ℝ)) / n := by
  rw [outcome, MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div, Fintype.card_fin]

-- `n` times the outcome is the sum of the reports.
private lemma mul_outcome (r : Fin n → I) : n * outcome r = ∑ i, (r i : ℝ) := by
  have h := MathlibExt.Probability.FiniteProbability.card_mul_sampleMean fun i => (r i : ℝ)
  rwa [Fintype.card_fin] at h

-- Moving the report of rater `i` from `r i` to `s` moves the average by `(s - r i) / n`.
private lemma outcome_update (hn : 0 < n) (r : Fin n → I) (i : Fin n) (s : I) :
    outcome (Function.update r i s) = outcome r + ((s : ℝ) - r i) / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h := FiniteJump.weighted_sum_update (fun _ => (1 : ℝ)) (fun u : I => (u : ℝ)) r i s
  simp only [one_mul] at h
  rw [outcome_eq, outcome_eq, show ∑ y, ((Function.update r i s y : I) : ℝ) =
    ∑ y, (r y : ℝ) + ((s : ℝ) - r i) by linarith]
  field_simp

/-- **When $n \ge 1$ raters with scores $t_1, \dots, t_n$, in $[0, 1]$ or any reals, report numbers
in $[0, 1]$, the outcome $x$ is their average and rater $i$ has the payoff $-|x - t_i|$, the reports
form a pure Nash equilibrium if and only if every rater whose score is above the outcome reports $1$
and every rater whose score is below it reports $0$.** Let $n \ge 1$ raters have scores
$t_1, \dots, t_n$, in $[0, 1]$ or any reals, and report numbers $r_1, \dots, r_n$ in $[0, 1]$; the
outcome is the average $x = (r_1 + \dots + r_n)/n$, and rater $i$ has the payoff $-|x - t_i|$. The
reports form a pure Nash equilibrium if and only if $r_i = 1$ whenever $x < t_i$ and $r_i = 0$
whenever $t_i < x$. Raters whose scores equal $x$ have no further condition, provided that the
reports still average $x$.

Source: in substance, R. Renault and A. Trannoy, *Protecting minorities through the average voting
rule*, Journal of Public Economic Theory 7 (2005). -/
theorem isNash_iff (hn : 0 < n) (t : Fin n → ℝ) (r : Fin n → I) :
    (game t).IsNash r ↔
      ∀ i, (outcome r < t i → (r i : ℝ) = 1) ∧ (t i < outcome r → (r i : ℝ) = 0) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [StrategicGame.isNash_iff_update_le]
  simp only [game, outcome_update hn]
  constructor
  · intro h i
    refine ⟨fun hlt => ?_, fun hlt => ?_⟩
    · by_contra hne
      have hr : (r i : ℝ) < 1 := lt_of_le_of_ne (r i).2.2 hne
      have hδ : 0 < min (1 - (r i : ℝ)) (n * (t i - outcome r)) :=
        lt_min (by linarith) (mul_pos hn' (by linarith))
      have hδ1 := min_le_left (1 - (r i : ℝ)) (n * (t i - outcome r))
      have hδ2 := min_le_right (1 - (r i : ℝ)) (n * (t i - outcome r))
      have hs : (r i : ℝ) + min (1 - (r i : ℝ)) (n * (t i - outcome r)) ∈ I :=
        ⟨by linarith [(r i).2.1], by linarith⟩
      have h' := h i ⟨_, hs⟩
      simp only [add_sub_cancel_left] at h'
      have hd : min (1 - (r i : ℝ)) (n * (t i - outcome r)) / n ≤ t i - outcome r := by
        rw [div_le_iff₀ hn']; linarith
      have hd0 := div_pos hδ hn'
      rw [abs_of_nonpos (by linarith), abs_of_neg (by linarith)] at h'
      linarith
    · by_contra hne
      have hr : 0 < (r i : ℝ) := lt_of_le_of_ne (r i).2.1 (Ne.symm hne)
      have hδ : 0 < min (r i : ℝ) (n * (outcome r - t i)) :=
        lt_min hr (mul_pos hn' (by linarith))
      have hδ1 := min_le_left (r i : ℝ) (n * (outcome r - t i))
      have hδ2 := min_le_right (r i : ℝ) (n * (outcome r - t i))
      have hs : (r i : ℝ) - min (r i : ℝ) (n * (outcome r - t i)) ∈ I :=
        ⟨by linarith, by linarith [(r i).2.2]⟩
      have h' := h i ⟨_, hs⟩
      simp only [sub_sub_cancel_left] at h'
      have hd : min (r i : ℝ) (n * (outcome r - t i)) / n ≤ outcome r - t i := by
        rw [div_le_iff₀ hn']; linarith
      have hd0 := div_pos hδ hn'
      rw [neg_div, abs_of_nonneg (by linarith), abs_of_pos (by linarith)] at h'
      linarith
  · intro h i s
    obtain ⟨h1, h0⟩ := h i
    rcases lt_trichotomy (outcome r) (t i) with hlt | heq | hgt
    · rw [h1 hlt]
      have : ((s : ℝ) - 1) / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [s.2.2]) hn'.le
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
      linarith
    · rw [heq, sub_self, abs_zero, neg_zero, neg_nonpos]
      exact abs_nonneg _
    · rw [h0 hgt]
      have : 0 ≤ ((s : ℝ) - 0) / n := div_nonneg (by linarith [s.2.1]) hn'.le
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      linarith

-- At most one `x` satisfies the counting condition: for `x < x'` the scores at least `x'` are among
-- the scores above `x`.
private lemma eq_of_count (hn : 0 < n) (t : Fin n → ℝ) {x x' : ℝ}
    (hx : (#{i | x < t i} : ℝ) ≤ n * x ∧ n * x ≤ #{i | x ≤ t i})
    (hx' : (#{i | x' < t i} : ℝ) ≤ n * x' ∧ n * x' ≤ #{i | x' ≤ t i}) : x = x' := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ {a b : ℝ}, a < b → (#{i | b ≤ t i} : ℝ) ≤ #{i | a < t i} := fun hab => by
    exact_mod_cast card_le_card fun i hi => by
      simp only [mem_filter, mem_univ, true_and] at hi ⊢; linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := mul_lt_mul_of_pos_left h hn'
    linarith [key h, hx.1, hx'.2]
  · have := mul_lt_mul_of_pos_left h hn'
    linarith [key h, hx'.1, hx.2]

/-- **When $n \ge 1$ raters with scores $t_1, \dots, t_n$, in $[0, 1]$ or any reals, report numbers
in $[0, 1]$, the outcome $x$ is their average and rater $i$ has the payoff $-|x - t_i|$, the outcome
$x$ of every pure Nash equilibrium is the unique real with
$\#\{i : t_i > x\} \le n x \le \#\{i : t_i \ge x\}$.** Let $n \ge 1$ raters have scores
$t_1, \dots, t_n$, in $[0, 1]$ or any reals, and report numbers $r_1, \dots, r_n$ in $[0, 1]$; the
outcome is the average $x = (r_1 + \dots + r_n)/n$, and rater $i$ has the payoff $-|x - t_i|$. If
the reports form a pure Nash equilibrium, then $\#\{i : t_i > x\} \le n x \le \#\{i : t_i \ge x\}$,
and every real $y$ with $\#\{i : t_i > y\} \le n y \le \#\{i : t_i \ge y\}$ is equal to $x$.

Source: in substance, R. Renault and A. Trannoy, *Protecting minorities through the average voting
rule*, Journal of Public Economic Theory 7 (2005). -/
theorem count_of_isNash (hn : 0 < n) (t : Fin n → ℝ) (r : Fin n → I) (h : (game t).IsNash r) :
    (#{i | outcome r < t i} : ℝ) ≤ n * outcome r ∧ n * outcome r ≤ #{i | outcome r ≤ t i} ∧
      ∀ x : ℝ, (#{i | x < t i} : ℝ) ≤ n * x → n * x ≤ #{i | x ≤ t i} → x = outcome r := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsum : n * outcome r = ∑ i, (r i : ℝ) := mul_outcome r
  have hc := (isNash_iff hn t r).1 h
  have h1 : (#{i | outcome r < t i} : ℝ) ≤ n * outcome r := by
    rw [hsum, natCast_card_filter]
    refine sum_le_sum fun i _ => ?_
    split_ifs with hi
    · rw [(hc i).1 hi]
    · exact (r i).2.1
  have h2 : n * outcome r ≤ #{i | outcome r ≤ t i} := by
    rw [hsum, natCast_card_filter]
    refine sum_le_sum fun i _ => ?_
    split_ifs with hi
    · exact (r i).2.2
    · rw [(hc i).2 (lt_of_not_ge hi)]
  exact ⟨h1, h2, fun x hx1 hx2 => eq_of_count hn t ⟨hx1, hx2⟩ ⟨h1, h2⟩⟩

/-- **When $n \ge 1$ raters with scores $t_1, \dots, t_n$, in $[0, 1]$ or any reals, report numbers
in $[0, 1]$, the outcome $x$ is their average and rater $i$ has the payoff $-|x - t_i|$, all pure
Nash equilibria have the same outcome.** Let $n \ge 1$ raters have scores $t_1, \dots, t_n$, in
$[0, 1]$ or any reals, and report numbers $r_1, \dots, r_n$ in $[0, 1]$; the outcome is the average
$x = (r_1 + \dots + r_n)/n$, and rater $i$ has the payoff $-|x - t_i|$. Any two profiles of reports
that are pure Nash equilibria have the same average.

Source: in substance, R. Renault and A. Trannoy, *Protecting minorities through the average voting
rule*, Journal of Public Economic Theory 7 (2005). -/
theorem outcome_eq_of_isNash (hn : 0 < n) (t : Fin n → ℝ) {r r' : Fin n → I}
    (h : (game t).IsNash r) (h' : (game t).IsNash r') : outcome r = outcome r' := by
  obtain ⟨h1, h2, -⟩ := count_of_isNash hn t r h
  exact (count_of_isNash hn t r' h').2.2 _ h1 h2

-- Some `x ∈ [0, 1]` satisfies the counting condition: the least upper bound of the points `y` of
-- `[0, 1]` with `n y ≤ #{y ≤ t i}`.
private lemma exists_count (hn : 0 < n) (t : Fin n → ℝ) : ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧
    (#{i | x < t i} : ℝ) ≤ n * x ∧ n * x ≤ #{i | x ≤ t i} := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let A : Set ℝ := {y | (0 ≤ y ∧ y ≤ 1) ∧ n * y ≤ #{i | y ≤ t i}}
  have hA0 : (0 : ℝ) ∈ A := ⟨⟨le_rfl, zero_le_one⟩, by simp⟩
  have hAb : BddAbove A := ⟨1, fun y hy => hy.1.2⟩
  have hx0 : 0 ≤ sSup A := le_csSup hAb hA0
  have hx1 : sSup A ≤ 1 := csSup_le ⟨0, hA0⟩ fun y hy => hy.1.2
  refine ⟨sSup A, hx0, hx1, ?_, ?_⟩
  · by_contra hcon
    replace hcon := lt_of_not_ge hcon
    have hk : (#{i | sSup A < t i} : ℝ) ≤ n := by
      exact_mod_cast (card_filter_le _ _).trans (by simp)
    let G : Finset ℝ := insert 1 (insert ((#{i | sSup A < t i} : ℝ) / n)
      ((univ.filter fun i => sSup A < t i).image t))
    have hG : G.Nonempty := insert_nonempty _ _
    have hgt : sSup A < G.min' hG := by
      rcases mem_insert.1 (G.min'_mem hG) with h | h
      · rw [h]
        by_contra h1
        replace h1 := le_of_not_gt h1
        nlinarith
      rcases mem_insert.1 h with h | h
      · rw [h, lt_div_iff₀ hn']; linarith
      · obtain ⟨i, hi, hti⟩ := mem_image.1 h
        simp only [mem_filter, mem_univ, true_and] at hi
        rw [← hti]; exact hi
    have hmem : G.min' hG ∈ A := by
      refine ⟨⟨by linarith, G.min'_le _ (mem_insert_self _ _)⟩, ?_⟩
      have hsub : (#{i | sSup A < t i} : ℝ) ≤ #{i | G.min' hG ≤ t i} := by
        exact_mod_cast card_le_card fun i hi => by
          simp only [mem_filter, mem_univ, true_and] at hi ⊢
          exact G.min'_le _ (mem_insert_of_mem (mem_insert_of_mem
            (mem_image.2 ⟨i, by simp [hi], rfl⟩)))
      have h2 : G.min' hG ≤ (#{i | sSup A < t i} : ℝ) / n :=
        G.min'_le _ (mem_insert_of_mem (mem_insert_self _ _))
      rw [le_div_iff₀ hn'] at h2
      linarith
    have := le_csSup hAb hmem
    linarith
  · by_contra hcon
    replace hcon := lt_of_not_ge hcon
    let F : Finset ℝ := insert ((#{i | sSup A ≤ t i} : ℝ) / n)
      ((univ.filter fun i => t i < sSup A).image t)
    have hF : F.Nonempty := insert_nonempty _ _
    have hlt : F.max' hF < sSup A := by
      rcases mem_insert.1 (F.max'_mem hF) with h | h
      · rw [h, div_lt_iff₀ hn']; linarith
      · obtain ⟨i, hi, hti⟩ := mem_image.1 h
        simp only [mem_filter, mem_univ, true_and] at hi
        rw [← hti]; exact hi
    obtain ⟨y, hyA, hy⟩ := exists_lt_of_lt_csSup ⟨0, hA0⟩ hlt
    have hyx : y ≤ sSup A := le_csSup hAb hyA
    have hcount : (#{i | y ≤ t i} : ℝ) = #{i | sSup A ≤ t i} := by
      congr 2
      ext i
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hyi
        by_contra hlt'
        replace hlt' := lt_of_not_ge hlt'
        have := F.le_max' _ (mem_insert_of_mem (mem_image.2 ⟨i, by simp [hlt'], rfl⟩))
        linarith
      · intro h; linarith
    have h1 := hyA.2
    rw [hcount] at h1
    have h2 := F.le_max' _ (mem_insert_self _ _)
    have h3 : y ≤ (#{i | sSup A ≤ t i} : ℝ) / n := by rw [le_div_iff₀ hn']; linarith
    linarith

/-- **When $n \ge 1$ raters with scores $t_1, \dots, t_n$, in $[0, 1]$ or any reals, report numbers
in $[0, 1]$, the outcome $x$ is their average and rater $i$ has the payoff $-|x - t_i|$, a pure Nash
equilibrium exists.** Let $n \ge 1$ raters have scores $t_1, \dots, t_n$, in $[0, 1]$ or any reals,
and report numbers $r_1, \dots, r_n$ in $[0, 1]$; the outcome is the average
$x = (r_1 + \dots + r_n)/n$, and rater $i$ has the payoff $-|x - t_i|$. Some profile of reports in
$[0, 1]$ is a pure Nash equilibrium.

Source: in substance, R. Renault and A. Trannoy, *Protecting minorities through the average voting
rule*, Journal of Public Economic Theory 7 (2005). -/
theorem exists_isNash (hn : 0 < n) (t : Fin n → ℝ) : ∃ r, (game t).IsNash r := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨x, hx0, hx1, ha, hb⟩ := exists_count hn t
  -- the raters at `x` share the rest of the mass, `n x - #{x < t i}`, evenly
  set a : ℝ := ((#{i | x < t i} : ℕ) : ℝ) with ha_def
  set e : ℝ := ((#{i | t i = x} : ℕ) : ℝ) with he_def
  have hle : (#{i | x ≤ t i} : ℝ) ≤ a + e := by
    have : #{i | x ≤ t i} ≤ #{i | x < t i} + #{i | t i = x} :=
      (card_le_card fun i hi => by
        simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
        rcases eq_or_lt_of_le hi with h | h
        · exact Or.inr h.symm
        · exact Or.inl h).trans (card_union_le _ _)
    rw [ha_def, he_def]
    exact_mod_cast this
  have hc0 : 0 ≤ n * x - a := by linarith
  have hce : n * x - a ≤ e := by linarith
  let v : Fin n → ℝ := fun i => if x < t i then 1 else if t i < x then 0 else (n * x - a) / e
  have hv : ∀ i, v i ∈ I := fun i => by
    simp only [v]
    split_ifs with h1 h2
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · have hti : t i = x := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
      have he : 0 < e := by
        rw [he_def]
        exact_mod_cast card_pos.2 ⟨i, by simp [hti]⟩
      exact ⟨div_nonneg hc0 he.le, (div_le_one he).2 hce⟩
  refine ⟨fun i => ⟨v i, hv i⟩, ?_⟩
  have hsplit : ∀ i, v i = (if x < t i then 1 else 0) + (if t i = x then (n * x - a) / e else 0) :=
    fun i => by
      simp only [v]
      rcases lt_trichotomy x (t i) with h | h | h
      · simp [h, h.ne']
      · simp [h]
      · simp [h, h.ne, not_lt.2 h.le]
  have hout : outcome (fun i => (⟨v i, hv i⟩ : I)) = x := by
    rw [outcome_eq, div_eq_iff hn'.ne']
    simp only [hsplit, sum_add_distrib, sum_boole, ← sum_filter, sum_const, nsmul_eq_mul]
    rw [← ha_def, ← he_def]
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ e by positivity) with he | he
    · rw [← he, zero_mul]; linarith
    · field_simp; ring
  rw [isNash_iff hn, hout]
  intro i
  refine ⟨fun h => by simp [v, h], fun h => by simp [v, h, not_lt.2 h.le]⟩

end MathlibExt.GameTheory.SocialChoice.AverageRating
