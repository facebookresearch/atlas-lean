/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormBeliefs
public import MathlibExt.GameTheory.ExtensiveFormGame.PerfectRecallOccurrence
public import MathlibExt.GameTheory.ExtensiveFormGame.LeafProbability
import Mathlib.Tactic

/-!
# Counterfactual reach and value in extensive-form games

Fix a finite extensive-form game, a behavior profile $\sigma$ and a player $i$. A history is a
node occurrence, the path from the root to a node. Its reach probability $\pi^\sigma(h)$, the
probability that play passes through $h$, splits into the factor $\pi_i^\sigma(h)$ of the moves
of $i$ and the factor $\pi_{-i}^\sigma(h)$ of chance and the other players. At an information set
$I$ of $i$ the counterfactual reach $\pi_{-i}^\sigma(I)$ adds the second factor over the histories
of $I$, and the counterfactual value weights the payoffs reached from each history of $I$ by it.

* `pathReach`, `pathReach_spec`, `sum_pathReach`: the probability $\pi^\sigma(h, z)$ of the moves
  from a history $h$ to a terminal history $z$; it is $0$ when $z$ does not pass through $h$,
  $\pi^\sigma(z) = \pi^\sigma(h)\,\pi^\sigma(h, z)$ when it does, and
  $\sum_z \pi^\sigma(h, z) = 1$ for finite action sets.
* `occurrenceOtherReach`: the factor $\pi_{-i}^\sigma(h)$ of chance and the players other than $i$
  on the path to $h$.
* `infoSetOwnReach`: the own reach $\pi_i^\sigma(I)$ along a selected own past leading to $I$, with
  the empty past used if $I$ is absent.
* `counterfactualReach`, `counterfactualValue`, `counterfactualUtility`: the counterfactual reach
  $\pi_{-i}^\sigma(I)$, the reach-weighted counterfactual value $v_i(\sigma, I)$ and the normalized
  counterfactual utility $u_i(\sigma, I) = v_i(\sigma, I) / \pi_{-i}^\sigma(I)$.
* `occurrenceReach_eq_occurrenceOtherReach_mul`: for every player and every history,
  $\pi^\sigma(h) = \pi_{-i}^\sigma(h)\,\pi_i^\sigma(h)$, without perfect recall.
* `occurrenceReach_eq_infoSetOwnReach_mul`: under perfect recall of $i$ and nonempty action sets,
  the own reach at every history of $I$ is $\pi_i^\sigma(I)$, and
  $\pi^\sigma(h) = \pi_i^\sigma(I)\,\pi_{-i}^\sigma(h)$.
* `noAbsentmindedness_of_perfectRecall`: under perfect recall of $i$ and nonempty action sets,
  no two histories of an information set of $i$ lie on one path.
* `counterfactualValue_eq_mul`: with finite action sets, $v_i(\sigma, I) = 0$ when
  $\pi_{-i}^\sigma(I) = 0$, and $v_i(\sigma, I) = \pi_{-i}^\sigma(I)\,u_i(\sigma, I)$ for every
  $\sigma$.
* `infoSetOwnReach_mul_counterfactualValue`: under perfect recall of $i$ and finite nonempty
  action sets, $\pi_i^\sigma(I)\,v_i(\sigma, I)$ is the part of the expected payoff of $i$ that
  comes from the terminal histories through $I$.
* `counterfactualUtility_eq_sum_cellPosterior`: under perfect recall of $i$, finite nonempty action
  sets and $\pi_i^\sigma(I) > 0$, $u_i(\sigma, I)$ is the sum of the continuation payoffs weighted
  by the Bayes update at $I$. When $I$ is reached with positive probability, this is the conditional
  mean payoff given that play reaches $I$.

**Reading.** The weight of each history omits the probabilities of the earlier moves of player $i$;
the continuation payoffs still depend on the behavior of $i$ from that history on. Under perfect
recall and finite nonempty action sets, the counterfactual value times the own reach is the payoff
that comes through $I$, and when $I$ is reached with positive probability the normalized utility is
the conditional expected payoff given that play reaches $I$.

## References

* M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, *Regret minimization in games with
  incomplete information*, Advances in Neural Information Processing Systems 20 (2007).
* R. Gibson, *Regret Minimization in Games and the Development of Champion Multiplayer Computer
  Poker-Playing Agents*, PhD thesis, University of Alberta (2014).
-/

@[expose] public section

namespace MathlibExt.GameTheory

namespace ExtensiveFormGame

open Finset
open scoped ENNReal

universe u v w

variable {ι : Type u} {I : ι → Type v} {A : ∀ i, I i → Type w}

/-! ### Probabilities from a history to a terminal history -/

/-- **Probability of the moves from a history to a terminal history.** For a behavior profile
$\sigma$, a history $h$ and a terminal history $z$, $\pi^\sigma(h, z)$ is the product of the
chance and behavior probabilities of the moves from $h$ to $z$ when $z$ passes through $h$, and
$0$ otherwise; from the root it is the probability of $z$.

Source: in substance M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, *Regret minimization in
games with incomplete information*, Advances in Neural Information Processing Systems 20 (2007);
written here for histories as node occurrences. -/
noncomputable def pathReach (σ : ∀ i, BehaviorStrategy A i) :
    (t : ExtensiveFormGame ι I A) → t.Occurrence → t.Leaf → ℝ≥0∞
  | .terminal _, _, _ => 1
  | .chance law next, none, l => (chance law next).reach σ l
  | .chance _ next, some o, l =>
    ⨆ hb : o.1 = l.1, pathReach σ (next l.1) (hb ▸ o.2) l.2
  | .decision j h next, none, l => (decision j h next).reach σ l
  | .decision _ _ next, some o, l =>
    ⨆ hb : o.1 = l.1, pathReach σ (next l.1) (hb ▸ o.2) l.2

/-- **In a finite extensive-form game, the probability of the moves from a history $h$ to a terminal
history $z$ is $0$ when $z$ does not pass through $h$, and
$\pi^\sigma(z) = \pi^\sigma(h)\,\pi^\sigma(h, z)$ when it does.** Here $\pi^\sigma(h)$ is the
probability that play under the behavior profile $\sigma$ passes through $h$ and $\pi^\sigma(z)$ the
probability of $z$.

Source: derived here. -/
theorem pathReach_spec (σ : ∀ i, BehaviorStrategy A i) :
    ∀ (t : ExtensiveFormGame ι I A) (o : t.Occurrence) (l : t.Leaf),
      (¬ t.IsBelow o (t.leafOccurrence l) → t.pathReach σ o l = 0) ∧
        (t.IsBelow o (t.leafOccurrence l) → t.reach σ l = t.occurrenceReach σ o * t.pathReach σ o l)
  | .terminal v, o, l => by
    refine ⟨fun h => (h ⟨PUnit.unit, rfl⟩).elim, fun _ => ?_⟩
    · have h := (ExtensiveFormGame.terminal (I := I) (A := A) v).occurrenceReach_root σ
      rw [show ((ExtensiveFormGame.terminal v).root : (ExtensiveFormGame.terminal (I := I)
        (A := A) v).Occurrence) = o from rfl] at h
      rw [h]
      simp [reach, pathReach]
  | .chance law next, none, l => by
    refine ⟨fun h => absurd ((ExtensiveFormGame.chance law next).isBelow_root _) h, fun _ => ?_⟩
    rw [show (none : (ExtensiveFormGame.chance law next).Occurrence) =
      (ExtensiveFormGame.chance law next).root from rfl, occurrenceReach_root, one_mul]
    rfl
  | .chance law next, some ⟨a, r⟩, ⟨b, l⟩ => by
    by_cases hab : a = b
    · subst hab
      have hpath : (ExtensiveFormGame.chance law next).pathReach σ (some ⟨a, r⟩) ⟨a, l⟩ =
          (next a).pathReach σ r l := by
        simp [pathReach]
      have hiff : (ExtensiveFormGame.chance law next).IsBelow (some ⟨a, r⟩)
          ((ExtensiveFormGame.chance law next).leafOccurrence ⟨a, l⟩) ↔
            (next a).IsBelow r ((next a).leafOccurrence l) := isBelow_chance_some_some_iff
      obtain ⟨h1, h2⟩ := pathReach_spec σ (next a) r l
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [hpath]; exact h1 (fun h' => h (hiff.2 h'))
      · rw [hpath, occurrenceReach_chance_some]
        change law a * (next a).reach σ l = _
        rw [h2 (hiff.1 h)]
        ring
    · have hpath : (ExtensiveFormGame.chance law next).pathReach σ (some ⟨a, r⟩) ⟨b, l⟩ = 0 := by
        simp [pathReach, hab]
      exact ⟨fun _ => hpath, fun h => absurd (eq_of_isBelow_chance_some_some h) hab⟩
  | .decision j h next, none, l => by
    refine ⟨fun hb => absurd ((ExtensiveFormGame.decision j h next).isBelow_root _) hb,
      fun _ => ?_⟩
    rw [show (none : (ExtensiveFormGame.decision j h next).Occurrence) =
      (ExtensiveFormGame.decision j h next).root from rfl, occurrenceReach_root, one_mul]
    rfl
  | .decision j h next, some ⟨a, r⟩, ⟨b, l⟩ => by
    by_cases hab : a = b
    · subst hab
      have hpath : (ExtensiveFormGame.decision j h next).pathReach σ (some ⟨a, r⟩) ⟨a, l⟩ =
          (next a).pathReach σ r l := by
        simp [pathReach]
      have hiff : (ExtensiveFormGame.decision j h next).IsBelow (some ⟨a, r⟩)
          ((ExtensiveFormGame.decision j h next).leafOccurrence ⟨a, l⟩) ↔
            (next a).IsBelow r ((next a).leafOccurrence l) := isBelow_decision_some_some_iff
      obtain ⟨h1, h2⟩ := pathReach_spec σ (next a) r l
      refine ⟨fun hb => ?_, fun hb => ?_⟩
      · rw [hpath]; exact h1 (fun h' => hb (hiff.2 h'))
      · rw [hpath, occurrenceReach_decision_some]
        change σ j h a * (next a).reach σ l = _
        rw [h2 (hiff.1 hb)]
        ring
    · have hpath : (ExtensiveFormGame.decision j h next).pathReach σ (some ⟨a, r⟩) ⟨b, l⟩ = 0 := by
        simp [pathReach, hab]
      exact ⟨fun _ => hpath, fun hb => absurd (eq_of_isBelow_decision_some_some hb) hab⟩

/-- **In a finite extensive-form game, the probabilities from a history to the terminal histories
add up to $1$.** For a behavior profile $\sigma$ and a history $h$, with finite action sets,
$\sum_z \pi^\sigma(h, z) = 1$, the sum running over all terminal histories $z$.

Source: derived here. -/
theorem sum_pathReach [∀ i h, Fintype (A i h)] (σ : ∀ i, BehaviorStrategy A i) :
    ∀ (t : ExtensiveFormGame ι I A) (o : t.Occurrence), ∑ l, t.pathReach σ o l = 1
  | .terminal _, _ => by
    have : Fintype.card (ExtensiveFormGame.terminal (I := I) (A := A) ‹_›).Leaf = 1 :=
      Fintype.card_eq_one_iff.2 ⟨PUnit.unit, fun _ => rfl⟩
    simp only [pathReach, Finset.sum_const, Finset.card_univ, this, one_smul]
  | .chance law next, none => by
    simp only [pathReach]
    rw [← (ExtensiveFormGame.chance law next).behaviorDistribution σ |>.tsum_coe, tsum_fintype]
    exact Finset.sum_congr rfl fun l _ => (behaviorDistribution_apply σ _ l).symm
  | .chance law next, some ⟨a, r⟩ => by
    erw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single a]
    · simpa [pathReach] using sum_pathReach σ (next a) r
    · intro b _ hb
      exact Finset.sum_eq_zero fun l _ => by simp [pathReach, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ a) h
  | .decision j h next, none => by
    simp only [pathReach]
    rw [← (ExtensiveFormGame.decision j h next).behaviorDistribution σ |>.tsum_coe, tsum_fintype]
    exact Finset.sum_congr rfl fun l _ => (behaviorDistribution_apply σ _ l).symm
  | .decision j h next, some ⟨a, r⟩ => by
    erw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single a]
    · simpa [pathReach] using sum_pathReach σ (next a) r
    · intro b _ hb
      exact Finset.sum_eq_zero fun l _ => by simp [pathReach, Ne.symm hb]
    · intro hh; exact absurd (Finset.mem_univ a) hh

variable [DecidableEq ι]

/-! ### Reach by chance and the other players, and counterfactual quantities -/

/-- **Reach of a history by chance and the other players.** For a player $i$, a behavior profile
$\sigma$ and a history $h$, $\pi_{-i}^\sigma(h)$ is the product of the chance probabilities and of
the behavior probabilities of the players other than $i$ along the path to $h$; the moves of $i$
contribute $1$, and the root has the value $1$.

Source: in substance M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, *Regret minimization in
games with incomplete information*, Advances in Neural Information Processing Systems 20 (2007);
written here for histories as node occurrences. -/
noncomputable def occurrenceOtherReach (i : ι) (σ : ∀ i, BehaviorStrategy A i) :
    (t : ExtensiveFormGame ι I A) → t.Occurrence → ℝ≥0∞
  | .terminal _, _ => 1
  | .chance _ _, none => 1
  | .chance law next, some o => law o.1 * occurrenceOtherReach i σ (next o.1) o.2
  | .decision _ _ _, none => 1
  | .decision j h next, some o =>
    (if j = i then 1 else σ j h o.1) * occurrenceOtherReach i σ (next o.1) o.2

/-- **Own reach of an information set.** For a player $i$, a behavior profile $\sigma$ and an
information set $I$ of $i$, $\pi_i^\sigma(I)$ is the product of the own move probabilities before a
selected occurrence of $I$ in a terminal trace, or $1$ if there is no such occurrence. Under perfect
recall of $i$ and nonempty action sets it is the own reach at every history of $I$.

Source: in substance M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, *Regret minimization in
games with incomplete information*, Advances in Neural Information Processing Systems 20 (2007). -/
noncomputable def infoSetOwnReach (t : ExtensiveFormGame ι I A) (i : ι)
    (σ : ∀ i, BehaviorStrategy A i) (h : I i) : ℝ≥0∞ :=
  ownReach (σ i) (t.ownPrefix i h)

/-- **Counterfactual reach of an information set.** For a player $i$, a behavior profile $\sigma$
and an information set $I$ of $i$, $\pi_{-i}^\sigma(I) = \sum_{h \in I} \pi_{-i}^\sigma(h)$, the
sum over the histories of $I$ of their reach by chance and the other players.

Source: in substance M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, *Regret minimization in
games with incomplete information*, Advances in Neural Information Processing Systems 20 (2007). -/
noncomputable def counterfactualReach [∀ i h, Fintype (A i h)] (t : ExtensiveFormGame ι I A)
    (i : ι) (σ : ∀ i, BehaviorStrategy A i) (h : I i) : ℝ≥0∞ :=
  ∑ o ∈ t.cellOccurrences ⟨i, h⟩, t.occurrenceOtherReach i σ o

/-- **Reach-weighted counterfactual value of an information set.** For a player $i$, a behavior
profile $\sigma$ and an information set $I$ of $i$,
$v_i(\sigma, I) = \sum_{h \in I} \pi_{-i}^\sigma(h) \sum_z \pi^\sigma(h, z)\,u_i(z)$, where $z$ runs
over the terminal histories and $u_i(z)$ is the payoff of $i$ at $z$.

Source: in substance R. Gibson, *Regret Minimization in Games and the Development of Champion
Multiplayer Computer Poker-Playing Agents*, PhD thesis, University of Alberta (2014), for the
reach-weighted value; the value normalized by the counterfactual reach is in M. Zinkevich, M.
Johanson, M. Bowling and C. Piccione, *Regret minimization in games with incomplete information*,
Advances in Neural Information Processing Systems 20 (2007). -/
noncomputable def counterfactualValue [∀ i h, Fintype (A i h)] (t : ExtensiveFormGame ι I A)
    (i : ι) (σ : ∀ i, BehaviorStrategy A i) (h : I i) : ℝ :=
  ∑ o ∈ t.cellOccurrences ⟨i, h⟩, (t.occurrenceOtherReach i σ o).toReal *
    ∑ l, (t.pathReach σ o l).toReal * t.leafPayoff l i

/-- **Counterfactual utility of an information set.** For a player $i$, a behavior profile $\sigma$
and an information set $I$ of $i$, $u_i(\sigma, I) = v_i(\sigma, I) / \pi_{-i}^\sigma(I)$; it is the
normalized utility when $\pi_{-i}^\sigma(I) > 0$, and the number $0$ when $\pi_{-i}^\sigma(I) = 0$.

Source: in substance M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, *Regret minimization in
games with incomplete information*, Advances in Neural Information Processing Systems 20 (2007). -/
noncomputable def counterfactualUtility [∀ i h, Fintype (A i h)] (t : ExtensiveFormGame ι I A)
    (i : ι) (σ : ∀ i, BehaviorStrategy A i) (h : I i) : ℝ :=
  t.counterfactualValue i σ h / (t.counterfactualReach i σ h).toReal

/-! ### Factorization at every history -/

/-- **In a finite extensive-form game, for every behavior profile $\sigma$, every player $i$ and
every history $h$, $\pi^\sigma(h) = \pi_{-i}^\sigma(h)\,\pi_i^\sigma(h)$, without perfect
recall.** Here $\pi^\sigma(h)$ is the probability that play passes through $h$, $\pi_{-i}^\sigma(h)$
the factor of chance and the players other than $i$ on the path to $h$, and $\pi_i^\sigma(h)$ the
probability that $\sigma_i$ chooses the own moves of $i$ on that path.

Source: in substance M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, *Regret minimization in
games with incomplete information*, Advances in Neural Information Processing Systems 20 (2007),
where the reach probability is defined as the product of the two factors; written here as a
theorem about the probability of passing through $h$, and the proof is derived here. -/
theorem occurrenceReach_eq_occurrenceOtherReach_mul (i : ι) (σ : ∀ i, BehaviorStrategy A i) :
    ∀ (t : ExtensiveFormGame ι I A) (o : t.Occurrence),
      t.occurrenceReach σ o = t.occurrenceOtherReach i σ o * ownReach (σ i) (t.ownPast i o)
  | .terminal v, o => by
    have h := (ExtensiveFormGame.terminal (I := I) (A := A) v).occurrenceReach_root σ
    rw [show ((ExtensiveFormGame.terminal v).root : (ExtensiveFormGame.terminal (I := I)
      (A := A) v).Occurrence) = o from rfl] at h
    rw [h]
    simp [occurrenceOtherReach, ownPast]
  | .chance law next, none => by
    rw [show (none : (ExtensiveFormGame.chance law next).Occurrence) =
      (ExtensiveFormGame.chance law next).root from rfl, occurrenceReach_root]
    simp [occurrenceOtherReach, ownPast, root]
  | .chance law next, some ⟨a, r⟩ => by
    rw [occurrenceReach_chance_some, occurrenceReach_eq_occurrenceOtherReach_mul i σ (next a) r]
    simp only [occurrenceOtherReach, ownPast]
    ring
  | .decision j h next, none => by
    rw [show (none : (ExtensiveFormGame.decision j h next).Occurrence) =
      (ExtensiveFormGame.decision j h next).root from rfl, occurrenceReach_root]
    simp [occurrenceOtherReach, ownPast, root]
  | .decision j h next, some ⟨a, r⟩ => by
    rw [occurrenceReach_decision_some, occurrenceReach_eq_occurrenceOtherReach_mul i σ (next a) r]
    simp only [occurrenceOtherReach, ownPast, ownReach_append]
    by_cases hj : j = i
    · subst hj
      simp only [ownMove_self, ownReach_cons, ownReach_nil, mul_one, ↓reduceIte, one_mul]
      ring
    · simp only [ownMove_of_ne hj, ownReach_nil, hj, ↓reduceIte, one_mul]
      ring

-- Under perfect recall, the own past at every occurrence of an information set is its prefix.
private theorem ownPast_eq_ownPrefix [∀ i h, Nonempty (A i h)] {t : ExtensiveFormGame ι I A}
    {i : ι} (hr : t.PerfectRecall i) {h : I i} {o : t.Occurrence} (ho : t.InCell ⟨i, h⟩ o) :
    t.ownPast i o = t.ownPrefix i h := by
  obtain ⟨l, q, a, hl⟩ := exists_trace_eq_of_occursAfter (occursAfter_ownPast t o ho)
  exact (hr.ownPrefix_eq hl).symm

/-- **In a finite extensive-form game in which player $i$ has perfect recall and every action set
is nonempty, the own reach at every history $h$ of an information set $I$ of $i$ is
$\pi_i^\sigma(I)$, and $\pi^\sigma(h) = \pi_i^\sigma(I)\,\pi_{-i}^\sigma(h)$.** For every behavior
profile $\sigma$ and every history $h$ of $I$, the probability that $\sigma_i$ chooses the own moves
on the path to $h$ is $\pi_i^\sigma(I)$, and the probability that play passes through $h$ is
$\pi_i^\sigma(I)$ times the factor $\pi_{-i}^\sigma(h)$ of chance and the other players.

Source: in substance M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, *Regret minimization in
games with incomplete information*, Advances in Neural Information Processing Systems 20 (2007), for
the common own reach on an information set under perfect recall; the proof is derived here. -/
theorem occurrenceReach_eq_infoSetOwnReach_mul [∀ i h, Nonempty (A i h)]
    {t : ExtensiveFormGame ι I A} {i : ι} (hr : t.PerfectRecall i) (σ : ∀ i, BehaviorStrategy A i)
    {h : I i} {o : t.Occurrence} (ho : t.InCell ⟨i, h⟩ o) :
    ownReach (σ i) (t.ownPast i o) = t.infoSetOwnReach i σ h ∧
      t.occurrenceReach σ o = t.infoSetOwnReach i σ h * t.occurrenceOtherReach i σ o := by
  have he : ownReach (σ i) (t.ownPast i o) = t.infoSetOwnReach i σ h := by
    rw [ownPast_eq_ownPrefix hr ho, infoSetOwnReach]
  refine ⟨he, ?_⟩
  rw [occurrenceReach_eq_occurrenceOtherReach_mul i σ t o, he, mul_comm]


/-! ### Perfect recall and repeated visits -/

-- The own past of an extended history extends the own past of the history.
private theorem ownPast_graft (i : ι) : ∀ (t : ExtensiveFormGame ι I A) (r : t.Occurrence)
    (s : (t.subtreeAt r).Occurrence),
      t.ownPast i (t.graft r s) = t.ownPast i r ++ (t.subtreeAt r).ownPast i s
  | .terminal _, _, _ => rfl
  | .chance _ _, none, _ => rfl
  | .chance _ next, some r, s => ownPast_graft i (next r.1) r.2 s
  | .decision _ _ _, none, _ => rfl
  | .decision _ _ next, some r, s => by
    simp only [graft, ownPast, subtreeAt, ownPast_graft i (next r.1) r.2 s, List.append_assoc]

-- Below a decision of `i`, every history other than the root records a move of `i`.
private theorem one_le_length_ownPast {i : ι} {h : I i} :
    ∀ (x : ExtensiveFormGame ι I A) (s : x.Occurrence), x.rootLabel = some ⟨i, h⟩ →
      s ≠ x.root → 1 ≤ (x.ownPast i s).length
  | .terminal _, _, hx, _ => by simp [rootLabel] at hx
  | .chance _ _, _, hx, _ => by simp [rootLabel] at hx
  | .decision _ _ _, none, _, hs => absurd rfl hs
  | .decision j h' next, some ⟨a, r⟩, hx, _ => by
    simp only [rootLabel, Option.some.injEq, Sigma.mk.injEq] at hx
    obtain ⟨rfl, -⟩ := hx
    simp [ownPast, ownMove_self]

/-- **In a finite extensive-form game in which player $i$ has perfect recall and every action set
is nonempty, no two distinct histories of an information set of $i$ lie on one path.** If $h$ and
$h'$ are histories of the same information set of $i$ and $h'$ extends $h$, then $h = h'$.

Source: derived here, from the definition of perfect recall. -/
theorem noAbsentmindedness_of_perfectRecall [∀ i h, Nonempty (A i h)]
    {t : ExtensiveFormGame ι I A} {i : ι} (hr : t.PerfectRecall i) (h : I i) :
    t.NoAbsentmindedness ⟨i, h⟩ := by
  intro o o' ho ho' ⟨s, hs⟩
  by_contra hne
  have hroot : s ≠ (t.subtreeAt o).root := by
    rintro rfl
    exact hne (by rw [← hs, graft_root])
  have hlen := one_le_length_ownPast (t.subtreeAt o) s ho hroot
  have he := ownPast_graft i t o s
  rw [hs, ownPast_eq_ownPrefix hr ho', ownPast_eq_ownPrefix hr ho] at he
  have := congrArg List.length he
  simp only [List.length_append] at this
  omega

/-! ### Counterfactual value, utility and payoff through an information set -/

-- The factor of chance and the others at a history is at most one.
private theorem occurrenceOtherReach_le_one (i : ι) (σ : ∀ i, BehaviorStrategy A i) :
    ∀ (t : ExtensiveFormGame ι I A) (o : t.Occurrence), t.occurrenceOtherReach i σ o ≤ 1
  | .terminal _, _ => le_rfl
  | .chance _ _, none => le_rfl
  | .chance law next, some ⟨a, r⟩ =>
    mul_le_one' (PMF.coe_le_one law a) (occurrenceOtherReach_le_one i σ (next a) r)
  | .decision _ _ _, none => le_rfl
  | .decision j h next, some ⟨a, r⟩ => by
    refine mul_le_one' ?_ (occurrenceOtherReach_le_one i σ (next a) r)
    split_ifs
    · exact le_rfl
    · exact PMF.coe_le_one _ _

variable [∀ i h, Fintype (A i h)]

/-- **In a finite extensive-form game with finite action sets, $v_i(\sigma, I) = 0$ when
$\pi_{-i}^\sigma(I) = 0$, and $v_i(\sigma, I) = \pi_{-i}^\sigma(I)\,u_i(\sigma, I)$ for every
behavior profile $\sigma$.** Here $I$ is an information set of the player $i$, $v_i(\sigma, I)$
the reach-weighted counterfactual value, $\pi_{-i}^\sigma(I)$ the counterfactual reach and
$u_i(\sigma, I)$ the counterfactual utility.

Source: derived here. -/
theorem counterfactualValue_eq_mul (t : ExtensiveFormGame ι I A) (i : ι)
    (σ : ∀ i, BehaviorStrategy A i) (h : I i) :
    (t.counterfactualReach i σ h = 0 → t.counterfactualValue i σ h = 0) ∧
      t.counterfactualValue i σ h =
        (t.counterfactualReach i σ h).toReal * t.counterfactualUtility i σ h := by
  have hzero : t.counterfactualReach i σ h = 0 → t.counterfactualValue i σ h = 0 := by
    intro h0
    rw [counterfactualReach, Finset.sum_eq_zero_iff] at h0
    exact Finset.sum_eq_zero fun o ho => by rw [h0 o ho, ENNReal.toReal_zero, zero_mul]
  refine ⟨hzero, ?_⟩
  have hfin : t.counterfactualReach i σ h ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun o _ => ne_top_of_le_ne_top ENNReal.one_ne_top
      (occurrenceOtherReach_le_one i σ t o)
  rcases eq_or_ne (t.counterfactualReach i σ h) 0 with h0 | h0
  · rw [hzero h0, h0, ENNReal.toReal_zero, zero_mul]
  · rw [counterfactualUtility, mul_div_cancel₀ _ (ENNReal.toReal_ne_zero.2 ⟨h0, hfin⟩)]

/-- **In a finite extensive-form game with finite nonempty action sets in which player $i$ has
perfect recall, $\pi_i^\sigma(I)\,v_i(\sigma, I)$ is the part of the expected payoff of $i$ that
comes from the terminal histories through $I$.** For every behavior profile $\sigma$ and every
information set $I$ of $i$,
$$\pi_i^\sigma(I)\,v_i(\sigma, I) = \sum_{z \text{ through } I} \pi^\sigma(z)\,u_i(z),$$
the sum running over the terminal histories that pass through a history of $I$.

Source: derived here, for the reach-weighted value of R. Gibson, *Regret Minimization in Games and
the Development of Champion Multiplayer Computer Poker-Playing Agents*, PhD thesis, University of
Alberta (2014). -/
theorem infoSetOwnReach_mul_counterfactualValue [∀ i h, Nonempty (A i h)]
    {t : ExtensiveFormGame ι I A} {i : ι} (hr : t.PerfectRecall i)
    (σ : ∀ i, BehaviorStrategy A i) (h : I i) :
    (t.infoSetOwnReach i σ h).toReal * t.counterfactualValue i σ h =
      ∑ l, Set.indicator {l | ∃ o, t.InCell ⟨i, h⟩ o ∧ t.IsBelow o (t.leafOccurrence l)}
        (fun l => (t.behaviorDistribution σ l).toReal * t.leafPayoff l i) l := by
  have hna := noAbsentmindedness_of_perfectRecall hr h
  -- each term of the value is the payoff of the terminal histories through one occurrence
  have hterm : ∀ o ∈ t.cellOccurrences ⟨i, h⟩,
      (t.infoSetOwnReach i σ h).toReal * ((t.occurrenceOtherReach i σ o).toReal *
        ∑ l, (t.pathReach σ o l).toReal * t.leafPayoff l i) =
      ∑ l, Set.indicator {l | t.IsBelow o (t.leafOccurrence l)}
        (fun l => (t.behaviorDistribution σ l).toReal * t.leafPayoff l i) l := by
    intro o ho
    have hreach := (occurrenceReach_eq_infoSetOwnReach_mul hr σ (mem_cellOccurrences.1 ho)).2
    rw [← mul_assoc, ← ENNReal.toReal_mul, ← hreach, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    obtain ⟨h1, h2⟩ := pathReach_spec σ t o l
    by_cases hb : t.IsBelow o (t.leafOccurrence l)
    · rw [Set.indicator_of_mem (show l ∈ {l | t.IsBelow o (t.leafOccurrence l)} from hb),
        behaviorDistribution_apply, h2 hb, ENNReal.toReal_mul]
      ring
    · rw [Set.indicator_of_notMem (show l ∉ {l | t.IsBelow o (t.leafOccurrence l)} from hb),
        h1 hb, ENNReal.toReal_zero, zero_mul, mul_zero]
  rw [counterfactualValue, Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : ∃ o, t.InCell ⟨i, h⟩ o ∧ t.IsBelow o (t.leafOccurrence l)
  · obtain ⟨o₀, ho₀, hb₀⟩ := hl
    rw [Set.indicator_of_mem (show l ∈ {l | ∃ o, t.InCell ⟨i, h⟩ o ∧
      t.IsBelow o (t.leafOccurrence l)} from ⟨o₀, ho₀, hb₀⟩), Finset.sum_eq_single o₀]
    · exact Set.indicator_of_mem (show l ∈ {l | t.IsBelow o₀ (t.leafOccurrence l)} from hb₀) _
    · intro o ho hne
      refine Set.indicator_of_notMem (fun hb => hne ?_) _
      rcases isBelow_total_of_common_extension hb₀ hb with hle | hle
      · exact (hna o₀ o ho₀ (mem_cellOccurrences.1 ho) hle).symm
      · exact hna o o₀ (mem_cellOccurrences.1 ho) ho₀ hle
    · exact fun h' => absurd (mem_cellOccurrences.2 ho₀) h'
  · rw [Set.indicator_of_notMem (show l ∉ {l | ∃ o, t.InCell ⟨i, h⟩ o ∧
      t.IsBelow o (t.leafOccurrence l)} from hl)]
    exact Finset.sum_eq_zero fun o ho =>
      Set.indicator_of_notMem (fun hb => hl ⟨o, mem_cellOccurrences.1 ho, hb⟩) _

/-- **In a finite extensive-form game with finite nonempty action sets in which player $i$ has
perfect recall, when $\pi_i^\sigma(I) > 0$ the counterfactual utility $u_i(\sigma, I)$ is the sum of
the continuation payoffs weighted by the Bayes update at $I$.** For every behavior profile $\sigma$
and every information set $I$ of $i$ with $\pi_i^\sigma(I) \neq 0$,
$u_i(\sigma, I) = \sum_{h \in I} \mu(h) \sum_z \pi^\sigma(h, z)\,u_i(z)$, where $\mu$ is the Bayes
update of the reach probabilities on $I$. When $I$ is reached with positive probability, $\mu$ is a
belief and this sum is the conditional expected payoff given that play reaches $I$; at zero reach
$\mu$ is the zero function and is not a belief.

Source: derived here. -/
theorem counterfactualUtility_eq_sum_cellPosterior [∀ i h, Nonempty (A i h)]
    {t : ExtensiveFormGame ι I A} {i : ι} (hr : t.PerfectRecall i)
    (σ : ∀ i, BehaviorStrategy A i) {h : I i} (hown : t.infoSetOwnReach i σ h ≠ 0) :
    t.counterfactualUtility i σ h = ∑ o ∈ t.cellOccurrences ⟨i, h⟩,
      t.cellPosterior σ ⟨i, h⟩ o * ∑ l, (t.pathReach σ o l).toReal * t.leafPayoff l i := by
  have hle : ∀ T : List (OwnMove A i), ownReach (σ i) T ≤ 1 := fun T => by
    induction T with
    | nil => simp
    | cons x T ih => rw [ownReach_cons]; exact mul_le_one' (PMF.coe_le_one _ _) ih
  have hown' : t.infoSetOwnReach i σ h ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hle _)
  have hpos : (t.infoSetOwnReach i σ h).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hown, hown'⟩
  have hreal : ∀ o ∈ t.cellOccurrences ⟨i, h⟩, t.occurrenceReachReal σ o =
      (t.infoSetOwnReach i σ h).toReal * (t.occurrenceOtherReach i σ o).toReal := fun o ho => by
    rw [occurrenceReachReal, (occurrenceReach_eq_infoSetOwnReach_mul hr σ
      (mem_cellOccurrences.1 ho)).2, ENNReal.toReal_mul]
  have hfin : ∀ o ∈ t.cellOccurrences ⟨i, h⟩, t.occurrenceOtherReach i σ o ≠ ⊤ := fun o _ =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (occurrenceOtherReach_le_one i σ t o)
  have hcell : t.cellReach σ ⟨i, h⟩ =
      (t.infoSetOwnReach i σ h).toReal * (t.counterfactualReach i σ h).toReal := by
    rw [cellReach_eq_sum, Finset.sum_congr rfl hreal, ← Finset.mul_sum, counterfactualReach,
      ENNReal.toReal_sum hfin]
  rw [counterfactualUtility, counterfactualValue, Finset.sum_div]
  refine Finset.sum_congr rfl fun o ho => ?_
  have hpost : t.cellPosterior σ ⟨i, h⟩ o =
      (t.occurrenceOtherReach i σ o).toReal / (t.counterfactualReach i σ h).toReal := by
    have hin := mem_cellOccurrences.1 ho
    simp only [cellPosterior, MathlibExt.Probability.Statistics.Bayesian.finitePosterior,
      cellIndicator, hin, ↓reduceIte, mul_one]
    change t.occurrenceReachReal σ o / t.cellReach σ ⟨i, h⟩ = _
    rw [hreal o ho, hcell, mul_div_mul_left _ _ hpos]
  rw [hpost]
  ring

end ExtensiveFormGame

end MathlibExt.GameTheory
