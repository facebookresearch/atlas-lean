/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Games.ParityRecords
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.UpperLower.Basic

@[expose] public section

namespace Cslib.ISequencesAndRecordsWanted

open Cslib.Games

-- Formalisation note: finite plays use `Set.Iio m` as their visit times, infinite plays `Set.univ`.
/-- A finite or infinite play, with its visits indexed by an initial segment of $\mathbb{N}$.
Finite plays use the times $\{\,k \in \mathbb{N} : k < m\,\}$ for some $m$; infinite plays use
all of $\mathbb{N}$. -/
public structure PrefixPlay {Pos : Type*} (G : ParityGame Pos) where
  times : Set ℕ
  initialSegment : IsLowerSet times
  position : times → Pos
  legal : ∀ s t : times, s.val + 1 = t.val → G.Move (position s) (position t)

-- Formalisation note: `iSequence_law` is the `PrefixPlay` form of `G.IsISequence` (see
-- `isISequence_iff_interval_sup` for the same remainder idiom); it is stated directly because the
-- arbitrary visit sets of a `PrefixPlay` carry no `LocallyFiniteOrder` instance. `level_spec`
-- follows from `recordTop_eq_iff` and the card hypothesis. Eve is `Player.even`, Adam
-- `Player.odd`, and Adam's laws come from the `Player` argument.
/-- The data and defining laws of i-sequences and winning statistics, for a finite parity game
with positive priorities and a natural number $n$.

An i-sequence (`iSequence`, with law `iSequence_law`) selects $2^i$ strictly increasing visit
times along a legal finite or infinite play (a `PrefixPlay`), that is, an order embedding of
$\{0, \dots, 2^i - 1\}$ into the play's visit times, such that between each two successive
selected times the closed interval of visits has an attained maximum priority of the player's
parity (remainder $0$ modulo $2$ for Eve, $1$ for Adam). Eve is the even player and Adam the odd
one.

Records (`WinRecord`) have slots $0, \dots, \ell$, each holding $0$ (empty) or a priority of the
game (`WinRecord.entry_valid`); $\ell$ is `recordTop`, the least index with $2^{\ell} > 2n$
(`level_spec`). The record starts empty (`WinRecord.initial`); at a visit to a position of
positive priority $b$, the largest eligible slot $i$ receives $b$, lower slots are cleared and
higher slots kept (`WinRecord.update`, `update_entry_of_eligible`): rule (a) applies when the
slot is empty or holds the opponent's parity, $b$ has the player's parity, and every lower slot
holds a positive priority of the player's parity; rule (b) applies when the slot holds a
positive priority below $b$. With no eligible slot the record is unchanged, so it changes only if
$b$ has the player's parity or exceeds a positive entry. The player is declared the winner once
the top slot is nonzero (`declared`, which `declared_law` equates with `WinRecord.DeclaredWin`).
Adam's laws are Eve's with even and odd exchanged. Histories start from the initial record
(`history_zero`), process every visit in order while the top slot is empty (that is, while no
win is declared), and hold terminal records fixed (`history_step`). -/
public structure WinningStatistics {V : Type*} [Fintype V] (G : ParityGame V) (n : ℕ)
    (hpositive : ∀ v, 0 < G.priority v) where
  level_spec : 2 * n < 2 ^ ParityGame.recordTop (V := V) ∧
    ∀ j < ParityGame.recordTop (V := V), 2 ^ j ≤ 2 * n
  iSequence : Player → (π : PrefixPlay G) → (i : ℕ) → (Fin (2 ^ i) ↪o π.times) → Prop
  iSequence_law : ∀ (p : Player) (π : PrefixPlay G) (i : ℕ) (times : Fin (2 ^ i) ↪o π.times),
    iSequence p π i times ↔
      ∀ j k : Fin (2 ^ i), j.val + 1 = k.val →
        ∃ t : π.times, (times j).val ≤ t.val ∧ t.val ≤ (times k).val ∧
          (G.priority (π.position t)) % 2 = (if p = .even then 0 else 1) ∧
          ∀ u : π.times, (times j).val ≤ u.val → u.val ≤ (times k).val →
            G.priority (π.position u) ≤ G.priority (π.position t)
  history : Player → PrefixPlay G → ℕ → G.WinRecord
  history_zero : ∀ (p : Player) (π : PrefixPlay G), history p π 0 = ParityGame.WinRecord.initial
  history_step : ∀ (p : Player) (π : PrefixPlay G) (t : π.times),
    history p π (t.val + 1) =
      if (history p π t.val).entry (Fin.last _) = 0 then
        (history p π t.val).update p (π.position t) (hpositive (π.position t))
      else history p π t.val
  declared : Player → PrefixPlay G → ℕ → Prop
  declared_law : ∀ (p : Player) (π : PrefixPlay G) (t : ℕ),
    declared p π t ↔ (history p π t).DeclaredWin

/-- **I-sequences and records.** For a finite parity game with `n` positions and positive
priorities, both players' i-sequence predicates and winning statistics.

An i-sequence (the `iSequence` field, pinned by `iSequence_law`) selects `2 ^ i` strictly
increasing visit times along a legal play, with an attained maximum of the player's parity on
each closed intervening interval. Records (`G.WinRecord`) start empty, use the least level
with `2 ^ level > 2 * n`, and update at the largest index eligible under rules (a) or (b),
clearing lower entries and preserving higher ones. A nonempty top entry declares victory
(the `declared` field, pinned by `declared_law` to `WinRecord.DeclaredWin`). Eve is
`Player.even`; Adam is `Player.odd`, exchanging positive even and positive odd entries in
the same rules.

The update laws apply before termination, while no win is declared. Histories count visits
already read (so the initial visit is processed too) and hold a terminal record fixed. This is
the stationary extension of the source's terminating process, for finite and infinite plays.

Source: C. S. Calude, S. Jain, B. Khoussainov, W. Li and F. Stephan,
"Deciding parity games in quasipolynomial time", *Proceedings of the 49th ACM STOC*, 2017,
Section 2 of the authors' preprint (i-sequences, winning statistics, rules (a) and (b), and
termination). See also N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*,
Cambridge University Press, 2026, doi:10.1017/9781009500678, arXiv:2305.10546v2, Chapter 2,
Section 2.4, for the contrasted variant; the rules here are those of Calude et al. -/
public noncomputable def i_sequences_and_records_wanted {V : Type*} [Fintype V]
    (G : ParityGame V) (n : ℕ) (hcard : Fintype.card V = n)
    (hpositive : ∀ v, 0 < G.priority v) : WinningStatistics G n hpositive := by
  classical
  let history (p : Player) (π : PrefixPlay G) : ℕ → G.WinRecord :=
    Nat.rec ParityGame.WinRecord.initial fun k r ↦
      if hk : k ∈ π.times then
        let v := π.position ⟨k, hk⟩
        if r.entry (Fin.last _) = 0 then r.update p v (hpositive v) else r
      else r
  exact
    { level_spec := by
        rw [← hcard]
        exact (ParityGame.recordTop_eq_iff _).mp rfl
      iSequence p π i times :=
        ∀ j k : Fin (2 ^ i), j.val + 1 = k.val →
          ∃ t : π.times, (times j).val ≤ t.val ∧ t.val ≤ (times k).val ∧
            (G.priority (π.position t)) % 2 = (if p = .even then 0 else 1) ∧
            ∀ u : π.times, (times j).val ≤ u.val → u.val ≤ (times k).val →
              G.priority (π.position u) ≤ G.priority (π.position t)
      iSequence_law _ _ _ _ := Iff.rfl
      history := history
      history_zero _ _ := rfl
      history_step p π t := by simp [history, t.property]
      declared p π t := (history p π t).DeclaredWin
      declared_law _ _ _ := Iff.rfl }

end Cslib.ISequencesAndRecordsWanted
