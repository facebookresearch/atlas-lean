/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FictitiousPlay.SteadyState
public import MathlibExt.GameTheory.IteratedStrictDeletion
public import MathlibExt.GameTheory.PolymatrixGame
public import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# Fictitious play eventually stops playing every strategy removed by iterated strict dominance

A two-player game has finitely many rows $i$ and columns $j$; the row player receives $A(i, j)$ and
the column player $B(i, j)$. As a strategic game it is the polymatrix game of the pair $(A, B)$
(`PolymatrixGame.bimatrixEquiv`, `toStrategicGame`), with player $0$ choosing the row and player $1$
the column. A row $a$ is strictly dominated by a mixed strategy against a set $R$ of columns when
some probability law $q$ on the rows gives a larger expected payoff than $a$ at every column of $R$:
$\sum_b q(b) A(b, c) > A(a, c)$ for every $c \in R$; the same holds with the roles of the players
exchanged. Iterated strict deletion (`strictDeletionRound`) starts from all rows and columns and, in
each round, removes every surviving row or column that is strictly dominated, by a mixed strategy of
the surviving ones of its player, against the surviving ones of the opponent.

In a run of fictitious play (`Run`), each player starts with a prior law on the opponent's actions
and a positive prior count, and in every round both players choose pure best replies to the prior
counts plus the counts of the opponent's past actions, with ties broken by any rule. In every run,
every row and every column removed by some round of iterated strict deletion is played in only
finitely many rounds. If after finitely many rounds of deletion exactly one row and one column are
left, every run plays this pair from some round on, and the empirical frequencies of the row and of
the column tend to $1$.

* `eventually_row_ne`, `eventually_col_ne`: a removed row or column is played only finitely often.
* `eventually_eq_of_singleton`, `tendsto_frequency_of_singleton`: when one row and one column are
  left, the run is eventually that pair and its frequencies tend to $1$.

**Reading.** In the game with row payoffs $(1, 0, 4), (2, 3, 0), (0, 1, 1)$ and column payoffs
$(5, 0, 2), (0, 5, 2), (3, 3, 2)$, iterated deletion leaves the second row and the second column
after three rounds, so every run of fictitious play ends up playing that pair.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FictitiousPlay

open Finset Filter Topology Convexity

variable {I J : Type*} [Fintype I] [Fintype J]

/-! ### One player against an opponent that keeps to a set -/

omit [Fintype I] in
-- The score of a mixture minus the score of an action: the prior part plus the payoff differences
-- against the observed actions.
private theorem sum_weights_mul_score_sub [Fintype I] (u : I → J → ℝ) (p : StdSimplex ℝ J)
    (mass : ℝ) (obs : ℕ → J) (q : StdSimplex ℝ I) (a : I) (t : ℕ) :
    ∑ b, q.weights b * score u p mass obs t b - score u p mass obs t a =
      (∑ b, q.weights b * score u p mass obs 0 b - score u p mass obs 0 a) +
        ∑ s ∈ range t, (∑ b, q.weights b * u b (obs s) - u a (obs s)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [score_succ, mul_add, sum_add_distrib, sum_range_succ]
    linarith

omit [Fintype I] in
-- If the opponent eventually keeps to a set `R` and a mixture `q` beats `a` at every action of `R`,
-- then a player who best replies in every round eventually never plays `a`.
private theorem eventually_ne_of_dominated [Fintype I] (u : I → J → ℝ) (p : StdSimplex ℝ J)
    (mass : ℝ) (obs : ℕ → J) (act : ℕ → I)
    (hbest : ∀ t b, score u p mass obs t b ≤ score u p mass obs t (act t))
    (R : Set J) (hobs : ∀ᶠ t in atTop, obs t ∈ R) (a : I) (q : StdSimplex ℝ I)
    (hq : ∀ c ∈ R, u a c < ∑ b, q.weights b * u b c) : ∀ᶠ t in atTop, act t ≠ a := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 hobs
  let g : J → ℝ := fun c => ∑ b, q.weights b * u b c - u a c
  have hne : R.Nonempty := ⟨obs T, hT T le_rfl⟩
  obtain ⟨c₀, hc₀, hmin⟩ := R.exists_min_image g R.toFinite hne
  have hδ : 0 < g c₀ := sub_pos.2 (hq c₀ hc₀)
  set C := (∑ b, q.weights b * score u p mass obs 0 b - score u p mass obs 0 a) +
    ∑ s ∈ range T, g (obs s) with hC
  obtain ⟨N, hN⟩ := exists_nat_gt (-C / g c₀)
  refine eventually_atTop.2 ⟨T + N, fun t ht hat => ?_⟩
  have hsplit : ∑ s ∈ range t, g (obs s) =
      ∑ s ∈ range T, g (obs s) + ∑ s ∈ Ico T t, g (obs s) :=
    (sum_range_add_sum_Ico _ (by omega)).symm
  have hlow : ((t - T : ℕ) : ℝ) * g c₀ ≤ ∑ s ∈ Ico T t, g (obs s) := by
    have := card_nsmul_le_sum (Ico T t) (fun s => g (obs s)) (g c₀)
      (fun s hs => hmin _ (hT s (mem_Ico.1 hs).1))
    simpa [Nat.card_Ico] using this
  have hdiff := sum_weights_mul_score_sub u p mass obs q a t
  have hle : ∑ b, q.weights b * score u p mass obs t b ≤ score u p mass obs t a := by
    calc ∑ b, q.weights b * score u p mass obs t b ≤ ∑ b, q.weights b * score u p mass obs t a :=
          sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (by rw [← hat]; exact hbest t b)
            (q.weights_nonneg b)
      _ = score u p mass obs t a := by rw [← sum_mul, StdSimplex.total_of_fintype, one_mul]
  have htN : (N : ℝ) ≤ ((t - T : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ t - T)
  have hCN : -C < N * g c₀ := by rwa [div_lt_iff₀ hδ] at hN
  have hg : ∑ s ∈ range t, (∑ b, q.weights b * u b (obs s) - u a (obs s)) =
      ∑ s ∈ range t, g (obs s) := rfl
  rw [hg, hsplit] at hdiff
  nlinarith

variable {S : Fin 2 → Type*} [∀ j, Fintype (S j)] (hS : ∀ j, Nonempty (S j))
  {A B : S 0 → S 1 → ℝ}

omit [∀ j, Fintype (S j)] in
-- The row player's payoff in the strategic game of the two payoff matrices.
private theorem payoff_zero (σ : ∀ j, S j) :
    ((PolymatrixGame.bimatrixEquiv.symm (A, B)).toStrategicGame hS).payoff 0 σ = A (σ 0) (σ 1) := by
  rw [PolymatrixGame.toStrategicGame_payoff, (PolymatrixGame.neg_cost_fin_two _ σ).1,
    Equiv.apply_symm_apply]

omit [∀ j, Fintype (S j)] in
-- The column player's payoff in the strategic game of the two payoff matrices.
private theorem payoff_one (σ : ∀ j, S j) :
    ((PolymatrixGame.bimatrixEquiv.symm (A, B)).toStrategicGame hS).payoff 1 σ = B (σ 0) (σ 1) := by
  rw [PolymatrixGame.toStrategicGame_payoff, (PolymatrixGame.neg_cost_fin_two _ σ).2,
    Equiv.apply_symm_apply]

-- After some round both players play only actions that survive round `k` of the deletion.
private theorem eventually_mem (r : Run A B) (k : ℕ) : ∀ᶠ t in atTop,
    r.row t ∈ ((PolymatrixGame.bimatrixEquiv.symm (A, B)).toStrategicGame hS).strictDeletionRound
      k 0 ∧
    r.col t ∈ ((PolymatrixGame.bimatrixEquiv.symm (A, B)).toStrategicGame hS).strictDeletionRound
      k 1 := by
  set G := (PolymatrixGame.bimatrixEquiv.symm (A, B)).toStrategicGame hS with hG
  induction k with
  | zero => exact Eventually.of_forall fun t => ⟨trivial, trivial⟩
  | succ k ih =>
    have hrow : ∀ᶠ t in atTop, ∀ a : S 0, G.IsStrictlyDominatedIn (G.strictDeletionRound k) 0 a →
        r.row t ≠ a := by
      refine eventually_all.2 fun a => ?_
      by_cases hd : G.IsStrictlyDominatedIn (G.strictDeletionRound k) 0 a
      · obtain ⟨q, -, hdom⟩ := hd
        have hq : ∀ c ∈ G.strictDeletionRound k 1, A a c < ∑ b, q.weights b * A b c := by
          intro c hc
          have h := hdom ((piFinTwoEquiv S).symm (a, c)) (by
            intro j hj
            have : j = 1 := by
              rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with h | h <;> simp_all
            subst this
            simpa using hc)
          simp only [hG, payoff_zero, Function.update_self,
            Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide), piFinTwoEquiv_symm_apply,
            Fin.cons_zero, Fin.cons_one] at h
          simp only [mul_neg, sum_neg_distrib, neg_lt_neg_iff] at h
          exact h
        exact (eventually_ne_of_dominated A r.priorRow r.massRow r.col r.row r.row_best _
          (ih.mono fun t ht => ht.2) a q hq).mono fun t ht _ => ht
      · exact Eventually.of_forall fun t h => absurd h hd
    have hcol : ∀ᶠ t in atTop, ∀ b : S 1, G.IsStrictlyDominatedIn (G.strictDeletionRound k) 1 b →
        r.col t ≠ b := by
      refine eventually_all.2 fun b => ?_
      by_cases hd : G.IsStrictlyDominatedIn (G.strictDeletionRound k) 1 b
      · obtain ⟨q, -, hdom⟩ := hd
        have hq : ∀ c ∈ G.strictDeletionRound k 0, Function.swap B b c <
            ∑ d, q.weights d * Function.swap B d c := by
          intro c hc
          have h := hdom ((piFinTwoEquiv S).symm (c, b)) (by
            intro j hj
            have : j = 0 := by
              rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with h | h <;> simp_all
            subst this
            simpa using hc)
          simp only [hG, payoff_one, Function.update_self,
            Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), piFinTwoEquiv_symm_apply,
            Fin.cons_zero] at h
          simp only [mul_neg, sum_neg_distrib, neg_lt_neg_iff] at h
          exact h
        exact (eventually_ne_of_dominated (Function.swap B) r.priorCol r.massCol r.row r.col
          r.col_best _ (ih.mono fun t ht => ht.1) b q hq).mono fun t ht _ => ht
      · exact Eventually.of_forall fun t h => absurd h hd
    filter_upwards [ih, hrow, hcol] with t ht hr hc
    exact ⟨⟨ht.1, fun hd => hr _ hd rfl⟩, ⟨ht.2, fun hd => hc _ hd rfl⟩⟩

/-- **In every run of fictitious play with positive prior counts and any rule for ties, of a
two-player game with finitely many rows and columns, every row removed by some round of iterated
strict deletion is played in only finitely many rounds.** Here the row player receives $A(i, j)$ and
the column player $B(i, j)$, and a round of deletion removes every surviving row or column that a
mixed strategy of the surviving ones of its player strictly dominates against the surviving ones of
the opponent. If the row $a$ is not in round $k$, there is a round $T$ after which the row player
never plays $a$.

Source: in substance, P. Milgrom and J. Roberts, Games and Economic Behavior 3 (1991). -/
theorem eventually_row_ne (r : Run A B) {k : ℕ} {a : S 0}
    (ha : a ∉ ((PolymatrixGame.bimatrixEquiv.symm (A, B)).toStrategicGame hS).strictDeletionRound
      k 0) : ∃ T, ∀ t ≥ T, r.row t ≠ a :=
  eventually_atTop.1 ((eventually_mem hS r k).mono fun _ ht h => ha (h ▸ ht.1))

/-- **In every run of fictitious play with positive prior counts and any rule for ties, of a
two-player game with finitely many rows and columns, every column removed by some round of iterated
strict deletion is played in only finitely many rounds.** If the column $b$ is not in round $k$ of
the deletion, there is a round $T$ after which the column player never plays $b$.

Source: in substance, P. Milgrom and J. Roberts, Games and Economic Behavior 3 (1991). -/
theorem eventually_col_ne (r : Run A B) {k : ℕ} {b : S 1}
    (hb : b ∉ ((PolymatrixGame.bimatrixEquiv.symm (A, B)).toStrategicGame hS).strictDeletionRound
      k 1) : ∃ T, ∀ t ≥ T, r.col t ≠ b :=
  eventually_atTop.1 ((eventually_mem hS r k).mono fun _ ht h => hb (h ▸ ht.2))

/-- **In every run of fictitious play with positive prior counts and any rule for ties, of a
two-player game with finitely many rows and columns, if after finitely many rounds of deletion
exactly one row and one column are left, the run plays this pair from some round on.** If round $k$
of iterated strict deletion keeps only the row $i$ and the column $j$, there is a round $T$ after
which the row player plays $i$ and the column player plays $j$.

Source: in substance, P. Milgrom and J. Roberts, Games and Economic Behavior 3 (1991). -/
theorem eventually_eq_of_singleton (r : Run A B) {k : ℕ} {i : S 0} {j : S 1}
    (hi : ((PolymatrixGame.bimatrixEquiv.symm (A, B)).toStrategicGame hS).strictDeletionRound k 0 =
      {i})
    (hj : ((PolymatrixGame.bimatrixEquiv.symm (A, B)).toStrategicGame hS).strictDeletionRound k 1 =
      {j}) :
    ∃ T, ∀ t ≥ T, r.row t = i ∧ r.col t = j := by
  refine eventually_atTop.1 ((eventually_mem hS r k).mono fun t ht => ?_)
  rw [hi, hj] at ht
  exact ⟨ht.1, ht.2⟩

-- The fraction of the first `t` rounds in which a sequence takes a value that it takes from some
-- round on tends to `1`.
private theorem tendsto_frequency_of_eventually {X : Type*} [DecidableEq X] (act : ℕ → X) (x : X)
    {T : ℕ} (hT : ∀ t ≥ T, act t = x) :
    Tendsto (fun t : ℕ => (#{s ∈ range t | act s = x} : ℝ) / t) atTop (𝓝 1) := by
  have hlow : ∀ t ≥ T, ((t : ℝ) - T) / t ≤ (#{s ∈ range t | act s = x} : ℝ) / t := by
    intro t ht
    gcongr
    have hsub : Ico T t ⊆ {s ∈ range t | act s = x} := fun s hs => by
      simp only [mem_filter, mem_range]
      exact ⟨(mem_Ico.1 hs).2, hT s (mem_Ico.1 hs).1⟩
    have := card_le_card hsub
    rw [Nat.card_Ico] at this
    have : ((t - T : ℕ) : ℝ) ≤ (#{s ∈ range t | act s = x} : ℝ) := by exact_mod_cast this
    push_cast [ht] at this
    exact this
  have hup : ∀ t : ℕ, (#{s ∈ range t | act s = x} : ℝ) / t ≤ 1 := by
    intro t
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp
    · rw [div_le_one (by exact_mod_cast ht)]
      exact_mod_cast (card_filter_le _ _).trans (card_range t).le
  have hlim : Tendsto (fun t : ℕ => ((t : ℝ) - T) / t) atTop (𝓝 1) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).const_sub 1
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    (eventually_atTop.2 ⟨T, hlow⟩) (Eventually.of_forall hup)

/-- **In every run of fictitious play with positive prior counts and any rule for ties, of a
two-player game with finitely many rows and columns, if after finitely many rounds of deletion
exactly one row and one column are left, the empirical frequencies of this row and of this column
tend to $1$.** If round $k$ of iterated strict deletion keeps only the row $i$ and the column $j$,
the fraction of the rounds $0, \dots, t - 1$ in which the row player plays $i$ tends to $1$ as
$t \to \infty$, and so does the fraction for the column $j$; at $t = 0$ the fraction is $0/0 = 0$ in
Lean.

Source: derived here. -/
theorem tendsto_frequency_of_singleton [DecidableEq (S 0)] [DecidableEq (S 1)] (r : Run A B)
    {k : ℕ} {i : S 0} {j : S 1}
    (hi : ((PolymatrixGame.bimatrixEquiv.symm (A, B)).toStrategicGame hS).strictDeletionRound k 0 =
      {i})
    (hj : ((PolymatrixGame.bimatrixEquiv.symm (A, B)).toStrategicGame hS).strictDeletionRound k 1 =
      {j}) :
    Tendsto (fun t : ℕ => (#{s ∈ range t | r.row s = i} : ℝ) / t) atTop (𝓝 1) ∧
      Tendsto (fun t : ℕ => (#{s ∈ range t | r.col s = j} : ℝ) / t) atTop (𝓝 1) := by
  obtain ⟨T, hT⟩ := eventually_eq_of_singleton hS r hi hj
  exact ⟨tendsto_frequency_of_eventually r.row i fun t ht => (hT t ht).1,
    tendsto_frequency_of_eventually r.col j fun t ht => (hT t ht).2⟩

end MathlibExt.GameTheory.FictitiousPlay
