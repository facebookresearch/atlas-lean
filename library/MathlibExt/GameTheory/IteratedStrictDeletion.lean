/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FiniteRationalizability

/-!
# Iterated deletion of strictly dominated strategies

In a strategic game with finitely many players and nonempty finite strategy sets, iterated
deletion of strictly dominated strategies starts from all strategies and, in each round, deletes
every surviving strategy that a mixture of its owner's surviving strategies strictly dominates
against the opponents' surviving strategies. The rounds decrease and, from round
`∑ i, (|S i| - 1)` on, no longer change: they reach the iterated-deletion limit. Deleting weakly
dominated strategies instead gives iterated deletion of weakly dominated strategies.

## Main definitions

* `iteratedDeletion`: the rounds of strict deletion, their limit and the rounds of weak deletion,
  with their defining properties.

## Implementation notes

* Each round that deletes something is a legal step of strict deletion by mixtures
  (`IsStrictDeletionStep`), so the round bound for legal schedules gives the stabilization, and
  on the states it reaches a mixture with any support may stand for one supported on the survivors.
* The rounds of strict deletion, their limit and the rounds of weak deletion are also defined on
  their own (`strictDeletionRound`, `strictDeletionLimit`, `weakDeletionRound`), for use in later
  statements.

## References

* K. R. Apt, *Uniform proofs of order independence for various strategy elimination procedures*,
  arXiv:cs/0403024v2 (2004), Sections 3, 5 and 6.
-/

@[expose] public section

namespace MathlibExt.GameTheory

open Convexity
open scoped BigOperators

namespace StrategicGame

variable {ι : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]

/-! ### The rounds -/

-- Round `k` of iterated deletion of strictly dominated strategies: round `k + 1` keeps the
-- strategies of round `k` that are not strictly dominated in the restricted game of round `k`.
@[nolint docBlame]
def strictDeletionRound (G : StrategicGame ι S) : ℕ → ∀ j, Set (S j)
  | 0 => ⊤
  | k + 1 => fun i ↦ {a | a ∈ G.strictDeletionRound k i ∧
      ¬ G.IsStrictlyDominatedIn (G.strictDeletionRound k) i a}

-- The iterated-deletion limit: round `∑ i, (|S i| - 1)`, from which on the rounds do not change.
@[nolint docBlame]
def strictDeletionLimit (G : StrategicGame ι S) : ∀ j, Set (S j) :=
  G.strictDeletionRound (∑ i, (Fintype.card (S i) - 1))

-- `a` is weakly dominated in the restricted game with strategy sets `X`, by a mixture over player
-- `i`'s strategies in `X i`, against the profiles whose opponents' strategies lie in `X`.
@[nolint docBlame]
def IsWeaklyDominatedIn (G : StrategicGame ι S) (X : ∀ j, Set (S j)) (i : ι) (a : S i) : Prop :=
  ∃ q : StdSimplex ℝ (S i), IsMixedSupportedIn q (X i) ∧ G.IsWeaklyDominatedByMixed i a q X

-- Round `k` of iterated deletion of weakly dominated strategies.
@[nolint docBlame]
def weakDeletionRound (G : StrategicGame ι S) : ℕ → ∀ j, Set (S j)
  | 0 => ⊤
  | k + 1 => fun i ↦ {a | a ∈ G.weakDeletionRound k i ∧
      ¬ G.IsWeaklyDominatedIn (G.weakDeletionRound k) i a}

variable (G : StrategicGame ι S)

/-! ### Strict deletion -/

@[simp] theorem strictDeletionRound_zero : G.strictDeletionRound 0 = ⊤ := rfl

theorem mem_strictDeletionRound_succ {k : ℕ} {i : ι} {a : S i} :
    a ∈ G.strictDeletionRound (k + 1) i ↔
      a ∈ G.strictDeletionRound k i ∧ ¬ G.IsStrictlyDominatedIn (G.strictDeletionRound k) i a :=
  Iff.rfl

theorem strictDeletionRound_succ_le (k : ℕ) :
    G.strictDeletionRound (k + 1) ≤ G.strictDeletionRound k :=
  fun _ _ ha ↦ ha.1

theorem antitone_strictDeletionRound : Antitone G.strictDeletionRound :=
  antitone_nat_of_succ_le G.strictDeletionRound_succ_le

-- A round that deletes something is a legal step of strict deletion by mixtures.
theorem isStrictDeletionStep_strictDeletionRound {k : ℕ}
    (h : G.strictDeletionRound (k + 1) ≠ G.strictDeletionRound k) :
    G.IsStrictDeletionStep (G.strictDeletionRound k) (G.strictDeletionRound (k + 1)) :=
  ⟨G.strictDeletionRound_succ_le k, h, fun _ _ ha haY ↦ by
    by_contra hnd
    exact haY ⟨ha, hnd⟩⟩

-- Every round is reached from the whole game by legal steps.
theorem reflTransGen_strictDeletionRound (k : ℕ) :
    Relation.ReflTransGen G.IsStrictDeletionStep ⊤ (G.strictDeletionRound k) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    by_cases h : G.strictDeletionRound (k + 1) = G.strictDeletionRound k
    · rw [h]
      exact ih
    · exact ih.tail (G.isStrictDeletionStep_strictDeletionRound h)

-- Two equal rounds are followed by equal rounds.
theorem strictDeletionRound_succ_congr {k l : ℕ}
    (h : G.strictDeletionRound k = G.strictDeletionRound l) :
    G.strictDeletionRound (k + 1) = G.strictDeletionRound (l + 1) := by
  simp only [strictDeletionRound, h]

-- Once a round deletes nothing, no later round deletes anything.
theorem strictDeletionRound_add_eq {k : ℕ}
    (h : G.strictDeletionRound (k + 1) = G.strictDeletionRound k) (m : ℕ) :
    G.strictDeletionRound (k + m) = G.strictDeletionRound k := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, G.strictDeletionRound_succ_congr ih, h]

-- The round bound: the transition from round `∑ i, (|S i| - 1)` to the next deletes nothing.
theorem strictDeletionRound_succ_sum_eq :
    G.strictDeletionRound ((∑ i, (Fintype.card (S i) - 1)) + 1) =
      G.strictDeletionRound (∑ i, (Fintype.card (S i) - 1)) := by
  set N := ∑ i, (Fintype.card (S i) - 1)
  by_contra hne
  have hstep : ∀ k < N + 1,
      G.IsStrictDeletionStep (G.strictDeletionRound k) (G.strictDeletionRound (k + 1)) := by
    intro k hk
    refine G.isStrictDeletionStep_strictDeletionRound fun heq ↦ hne ?_
    have h1 := G.strictDeletionRound_add_eq heq (N + 1 - k)
    have h2 := G.strictDeletionRound_add_eq heq (N - k)
    rw [show k + (N + 1 - k) = N + 1 by omega] at h1
    rw [show k + (N - k) = N by omega] at h2
    rw [h1, h2]
  have := G.length_le_of_isStrictDeletionStep G.strictDeletionRound rfl (N + 1) hstep
  omega

-- From round `∑ i, (|S i| - 1)` on, every round is the iterated-deletion limit.
theorem strictDeletionRound_eq_strictDeletionLimit {k : ℕ}
    (hk : ∑ i, (Fintype.card (S i) - 1) ≤ k) :
    G.strictDeletionRound k = G.strictDeletionLimit := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact G.strictDeletionRound_add_eq G.strictDeletionRound_succ_sum_eq d

-- No strategy of the limit is strictly dominated in the restricted game of the limit.
theorem isStrictDeletionTerminal_strictDeletionLimit :
    G.IsStrictDeletionTerminal G.strictDeletionLimit := by
  intro i a ha hdom
  have ha' : a ∈ G.strictDeletionRound ((∑ i, (Fintype.card (S i) - 1)) + 1) i := by
    rw [G.strictDeletionRound_succ_sum_eq]
    exact ha
  exact ha'.2 hdom

-- Every player keeps at least one strategy in every round.
theorem strictDeletionRound_nonempty (k : ℕ) (i : ι) : (G.strictDeletionRound k i).Nonempty :=
  G.nonempty_of_reflTransGen (G.reflTransGen_strictDeletionRound k) i

-- Mixtures with any support delete the same strategies as mixtures supported on the survivors.
theorem mem_strictDeletionRound_succ_iff_not_exists {k : ℕ} {i : ι} {a : S i} :
    a ∈ G.strictDeletionRound (k + 1) i ↔ a ∈ G.strictDeletionRound k i ∧
      ¬ ∃ q : StdSimplex ℝ (S i), G.IsStrictlyDominatedByMixed i a q (G.strictDeletionRound k) := by
  rw [mem_strictDeletionRound_succ]
  refine and_congr_right fun ha ↦ not_congr ?_
  exact G.isStrictlyDominatedIn_iff_exists_isStrictlyDominatedByMixed_of_reflTransGen
    (G.reflTransGen_strictDeletionRound k) ha

/-! ### Weak deletion -/

@[simp] theorem weakDeletionRound_zero : G.weakDeletionRound 0 = ⊤ := rfl

theorem mem_weakDeletionRound_succ {k : ℕ} {i : ι} {a : S i} :
    a ∈ G.weakDeletionRound (k + 1) i ↔
      a ∈ G.weakDeletionRound k i ∧ ¬ G.IsWeaklyDominatedIn (G.weakDeletionRound k) i a :=
  Iff.rfl

theorem antitone_weakDeletionRound : Antitone G.weakDeletionRound :=
  antitone_nat_of_succ_le fun _ _ _ ha ↦ ha.1

/-! ### Iterated deletion -/

/-- **Iterated deletion of strictly dominated strategies.** In a strategic game with finitely
many players $i$, nonempty finite strategy sets $S_i$ and real payoffs $u_i$, let $R_j \subseteq
S_j$ for every player $j$ and $R = \prod_j R_j$. A strategy $a \in R_i$ is *strictly dominated
relative to $R$* if some mixed strategy $q$ of player $i$ supported on $R_i$ satisfies
$\sum_b q(b)\, u_i(b, s_{-i}) > u_i(a, s_{-i})$ for every profile $s_{-i}$ of the others with
$s_j \in R_j$ for all $j \ne i$; it is *weakly dominated relative to $R$* if some such $q$
satisfies the non-strict inequality for all these $s_{-i}$ and the strict one for at least one.
Set $R^0_i = S_i$ and let $R^{k+1}_i$ be obtained from $R^k_i$ by deleting every strategy that is
strictly dominated relative to $R^k = \prod_j R^k_j$; mixed strategies $q$ with any support in
$S_i$ delete the same strategies. The sets decrease, $R^{k+1}_i \subseteq R^k_i$, and for every
$k \ge N = \sum_i (|S_i| - 1)$ they equal the *iterated-deletion limit* $R^\infty$. Deleting
weakly dominated strategies instead defines the decreasing rounds of *iterated deletion of weakly
dominated strategies*: $W^0_i = S_i$, and $W^{k+1}_i$ is obtained from $W^k_i$ by deleting every
strategy that is weakly dominated relative to $W^k = \prod_j W^k_j$.

Here the value is the triple of the rounds of strict deletion, the limit and the rounds of weak
deletion, with the properties above.

Source's version: Apt defines strict and weak dominance by a mixed strategy in a restriction of
the game, by the mixed strategies of the restriction, and the elimination that deletes in each
round every dominated strategy. The round bound $N$, and that mixed strategies with any support
delete the same strategies, are derived here.

Source: K. R. Apt, *Uniform proofs of order independence for various strategy elimination
procedures*, arXiv:cs/0403024v2 (2004), Section 3 (the elimination that deletes in each round
every dominated strategy), Section 5 (strict dominance by a mixed strategy) and Section 6 (weak
dominance by a mixed strategy). -/
def iteratedDeletion :
    {R : (ℕ → ∀ j, Set (S j)) × (∀ j, Set (S j)) × (ℕ → ∀ j, Set (S j)) //
      let strict := R.1
      let limit := R.2.1
      let weak := R.2.2
      strict 0 = ⊤ ∧
      (∀ k i a, a ∈ strict (k + 1) i ↔ a ∈ strict k i ∧ ¬ G.IsStrictlyDominatedIn (strict k) i a) ∧
      (∀ k i a, a ∈ strict (k + 1) i ↔ a ∈ strict k i ∧
        ¬ ∃ q : StdSimplex ℝ (S i), G.IsStrictlyDominatedByMixed i a q (strict k)) ∧
      Antitone strict ∧
      (∀ k, ∑ i, (Fintype.card (S i) - 1) ≤ k → strict k = limit) ∧
      weak 0 = ⊤ ∧
      (∀ k i a, a ∈ weak (k + 1) i ↔ a ∈ weak k i ∧
        ¬ ∃ q : StdSimplex ℝ (S i), IsMixedSupportedIn q (weak k i) ∧
          G.IsWeaklyDominatedByMixed i a q (weak k)) ∧
      Antitone weak} :=
  ⟨(G.strictDeletionRound, G.strictDeletionLimit, G.weakDeletionRound),
    rfl, fun _ _ _ ↦ Iff.rfl, fun _ _ _ ↦ G.mem_strictDeletionRound_succ_iff_not_exists,
    G.antitone_strictDeletionRound, fun _ ↦ G.strictDeletionRound_eq_strictDeletionLimit,
    rfl, fun _ _ _ ↦ Iff.rfl, G.antitone_weakDeletionRound⟩

end StrategicGame

end MathlibExt.GameTheory
