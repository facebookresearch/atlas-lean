/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Games.Parity
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold

/-!
# i-sequences and records in parity games

An i-sequence selects `2^i` visits in increasing order and checks the maximum priority on
all visits between each successive pair, endpoints included. The winning statistics are
finite records of priorities, with zero reserved as the empty marker. The two players use
the same record shape and switch which parity is favored by update rule (a).

## References

* Cristian S. Calude, Sanjay Jain, Bakhadyr Khoussainov, Wei Li, and Frank Stephan,
  *Deciding parity games in quasipolynomial time*, STOC 2017, pp. 252–263; authors' preprint,
  §2 (i-sequences, rules (a) and (b), and the threshold `2^i > 2n`). We keep slots only up to
  the least index meeting that threshold, as on the roadmap page.
* John Fearnley and Nathanaël Fijalkow, *Parity games*, in *Games on Graphs: From Logic and
  Automata to Algorithms*, Cambridge University Press, 2026, Chapter 2, §2.4 (arXiv:2305.10546v2
  numbering), for the contrasted variant. We use Calude et al.'s update, not that variant.
-/

public section

namespace Cslib.Games.ParityGame

variable {V T : Type*} (G : ParityGame V)

private def favors (p : Player) (b : ℕ) : Prop := b % 2 = if p = .even then 0 else 1

private instance (p : Player) (b : ℕ) : Decidable (favors p b) :=
  inferInstanceAs (Decidable (_ = (if p = .even then 0 else 1)))

/-- **i-sequences of visits.** Let the game have strictly positive priorities. A position
sequence indexed by a locally finite linear time order (for example `Fin m` or `ℕ`) must
follow a legal move across each pair of consecutive times, including visits not selected.
Choose `2^i` times in strictly increasing order. They form an i-sequence for `p` if the maximum
priority between each successive pair of chosen times, including both endpoints and all skipped
visits, is attained and is even for Eve (`.even`) or odd for Adam (`.odd`). For `i = 0` there is
no maximum to check, but the play must still be legal and the game priorities positive.

Source: Calude et al., *Deciding parity games in quasipolynomial time*, authors' preprint, §2. -/
def IsISequence [LinearOrder T] [LocallyFiniteOrder T] (p : Player) (i : ℕ) (play : T → V)
    (times : Fin (2 ^ i) ↪o T) : Prop :=
  (∀ v, 0 < G.priority v) ∧
    (∀ t u, t ⋖ u → G.Move (play t) (play u)) ∧
    ∀ j k : Fin (2 ^ i), j.val + 1 = k.val →
      ∃ t ∈ Finset.Icc (times j) (times k), favors p (G.priority (play t)) ∧
        ∀ u ∈ Finset.Icc (times j) (times k), G.priority (play u) ≤ G.priority (play t)

/-- **Checking an i-sequence by interval maxima.** On a locally finite linear time order, the
selected visits form an i-sequence exactly when the game has positive priorities, the position
sequence makes a legal move at every cover of the time order, and the finite closed interval
between each successive pair of selected visits has a largest priority of the player's parity. -/
theorem isISequence_iff_interval_sup [LinearOrder T] [LocallyFiniteOrder T] (p : Player) (i : ℕ)
    (play : T → V) (times : Fin (2 ^ i) ↪o T) : G.IsISequence p i play times ↔
    (∀ v, 0 < G.priority v) ∧
      (∀ t u, t ⋖ u → G.Move (play t) (play u)) ∧
      ∀ j k : Fin (2 ^ i), j.val + 1 = k.val →
        ((Finset.Icc (times j) (times k)).sup (G.priority ∘ play)) % 2 =
          (if p = .even then 0 else 1) := by
  unfold IsISequence
  refine and_congr_right' (and_congr_right' ?_)
  constructor
  · intro h j k hjk
    obtain ⟨t, ht, hp, hle⟩ := h j k hjk
    have heq : (Finset.Icc (times j) (times k)).sup (G.priority ∘ play) = G.priority (play t) :=
      le_antisymm (Finset.sup_le hle) (Finset.le_sup (f := G.priority ∘ play) ht)
    rw [heq]
    exact hp
  · intro h j k hjk
    let s := Finset.Icc (times j) (times k)
    have hjle : j ≤ k := by omega
    have hs : s.Nonempty := ⟨times j, Finset.mem_Icc.mpr ⟨le_rfl, times.monotone hjle⟩⟩
    obtain ⟨t, ht, hmax⟩ := Finset.sup_mem_of_nonempty (f := G.priority ∘ play) hs
    refine ⟨t, ht, ?_, fun u hu ↦ ?_⟩
    · change (G.priority (play t)) % 2 = _
      rw [show G.priority (play t) = s.sup (G.priority ∘ play) from hmax]
      exact h j k hjk
    · rw [show G.priority (play t) = s.sup (G.priority ∘ play) from hmax]
      exact Finset.le_sup (f := G.priority ∘ play) hu

variable [Fintype V]

private theorem exists_recordTop (n : ℕ) : ∃ k : ℕ, 2 * n < 2 ^ k :=
  ⟨2 * n, Nat.lt_two_pow_self⟩

/-- **Top index of the record.** For `n` positions, the top slot has index the least `ℓ`
with `2^ℓ > 2n`. In particular it is zero for an empty position type. -/
def recordTop : ℕ := Nat.find (exists_recordTop (Fintype.card V))

/-- **Characterization of the record threshold.** The top slot's index `k` exceeds the threshold
in power-of-two scale, and no smaller index does. -/
theorem recordTop_eq_iff (k : ℕ) : recordTop (V := V) = k ↔
    2 * Fintype.card V < 2 ^ k ∧ ∀ j < k, 2 ^ j ≤ 2 * Fintype.card V := by
  rw [recordTop, Nat.find_eq_iff]
  simp only [not_lt]

/-- **Winning statistics (record).** For a finite parity game with `n` positions, the slots are
numbered `0` through the least `ℓ` such that `2^ℓ > 2n`. Each slot contains a game priority or the
empty marker `0`, which counts as neither even nor odd in the update. The layout is common to
both players. See `WinRecord.initial`, `WinRecord.update`, and `WinRecord.DeclaredWin`.

Source: Calude et al., *Deciding parity games in quasipolynomial time*, authors' preprint, §2,
with slots stopped at the first index meeting the termination threshold. -/
structure WinRecord where
  /-- The priority at each slot, or zero if it is empty. -/
  entry : Fin (recordTop (V := V) + 1) → ℕ
  /-- A nonzero entry is a priority of the game. -/
  entry_valid : ∀ i, entry i = 0 ∨ entry i ∈ Set.range G.priority

namespace WinRecord

variable {G}

/-- **Initial record.** Every slot of the starting record is empty. -/
def initial : G.WinRecord := ⟨fun _ ↦ 0, fun _ ↦ Or.inl rfl⟩

/-- **Recognizing the initial record.** The unique record of a given game whose slots all
contain zero is the initial record. -/
theorem eq_initial_iff (r : G.WinRecord) : r = initial ↔ ∀ i, r.entry i = 0 := by
  constructor
  · rintro rfl i
    rfl
  · intro h
    cases r with
    | mk entry valid =>
      have he : entry = fun _ ↦ 0 := funext h
      subst entry
      rfl

private def eligible (r : G.WinRecord) (p : Player) (b : ℕ)
    (i : Fin (recordTop (V := V) + 1)) : Prop :=
  ((r.entry i = 0 ∨ ¬ favors p (r.entry i)) ∧ favors p b ∧
      ∀ j < i, 0 < r.entry j ∧ favors p (r.entry j)) ∨ (0 < r.entry i ∧ r.entry i < b)

private instance (r : G.WinRecord) (p : Player) (b : ℕ) (i : Fin (recordTop (V := V) + 1)) :
    Decidable (eligible r p b i) := by
  unfold eligible
  infer_instance

/-- **Updating the record.** At a visit to a position of positive priority `b`, choose the
largest slot index `i` eligible by either rule: (a) the slot is empty or has the opponent's
parity, `b` has the player's parity, and all lower slots are nonempty and have the player's
parity; (b) the slot holds a positive priority less than `b`, irrespective of parity. Put `b`
in slot `i`, clear all lower slots, and leave higher slots unchanged. If no index is eligible,
leave the record unchanged. For a game whose priorities are all positive this is defined at
any position. Adam's update is Eve's with the parities exchanged.

Source: Calude et al., *Deciding parity games in quasipolynomial time*, authors' preprint, §2,
rules (a) and (b). -/
def update (r : G.WinRecord) (p : Player) (v : V) (_hv : 0 < G.priority v) : G.WinRecord :=
  match (Finset.univ.filter (eligible r p (G.priority v))).max with
  | none => r
  | some i =>
    { entry := fun j ↦ if j < i then 0 else if j = i then G.priority v else r.entry j
      entry_valid := fun j ↦ by
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr ⟨v, rfl⟩
        · exact r.entry_valid j }

/-- **Computing the updated entries from the eligible indices.** If `s` enumerates exactly the
indices satisfying rules (a) or (b) for the incoming positive priority, the largest element of
`s` receives the priority, smaller entries become zero, and larger entries are unchanged.
An empty `s` leaves every entry unchanged. Parity is computed by the remainder modulo two. -/
theorem update_entry_of_eligible (r : G.WinRecord) (p : Player) (v : V) (hv : 0 < G.priority v)
    (s : Finset (Fin (recordTop (V := V) + 1)))
    (hs : ∀ i, i ∈ s ↔
      ((r.entry i = 0 ∨ r.entry i % 2 ≠ (if p = .even then 0 else 1)) ∧
        G.priority v % 2 = (if p = .even then 0 else 1) ∧
        (∀ j < i, 0 < r.entry j ∧ r.entry j % 2 = (if p = .even then 0 else 1))) ∨
        (0 < r.entry i ∧ r.entry i < G.priority v))
    (j : Fin (recordTop (V := V) + 1)) : (r.update p v hv).entry j =
      match s.max with
      | none => r.entry j
      | some i => if j < i then 0 else if j = i then G.priority v else r.entry j := by
  have he : Finset.univ.filter (eligible r p (G.priority v)) = s := by
    ext i
    simpa [eligible, favors] using (hs i).symm
  rw [update, he]
  cases s.max <;> rfl

/-- **Declaration of a win.** A player's winning statistics declare that player the winner
once the top slot is nonzero. This is the record's stopping condition, not a claim about the
winner of an arbitrary play.

Source: Calude et al., *Deciding parity games in quasipolynomial time*, authors' preprint, §2. -/
@[expose] def DeclaredWin (r : G.WinRecord) : Prop := r.entry (Fin.last _) ≠ 0

/-- **When an update declares a win.** After reading a positive priority `b`, the top slot is
nonzero precisely if it was already nonzero, or if `b` and all lower entries have the player's
parity and all lower entries are positive. A nonzero top slot stays nonzero: it is either
unchanged or replaced by `b`. Filling an empty top slot requires rule (a), not rule (b). -/
theorem declaredWin_update_iff (r : G.WinRecord) (p : Player) (v : V) (hv : 0 < G.priority v) :
    (r.update p v hv).DeclaredWin ↔ r.entry (Fin.last _) ≠ 0 ∨
      (G.priority v % 2 = (if p = .even then 0 else 1) ∧
        ∀ j < Fin.last _, 0 < r.entry j ∧ r.entry j % 2 = (if p = .even then 0 else 1)) := by
  let top := Fin.last (recordTop (V := V))
  let s := Finset.univ.filter (eligible r p (G.priority v))
  have hs (i) : i ∈ s ↔ eligible r p (G.priority v) i := by simp [s]
  change (r.update p v hv).entry top ≠ 0 ↔ r.entry top ≠ 0 ∨
    (favors p (G.priority v) ∧ ∀ j < top, 0 < r.entry j ∧ favors p (r.entry j))
  calc
    _ ↔ r.entry top ≠ 0 ∨ top ∈ s := by
      rw [r.update_entry_of_eligible p v hv s (fun i ↦ by simpa [eligible, favors] using hs i)]
      by_cases ht : top ∈ s
      · have hmax : s.max = (top : WithBot _) :=
          le_antisymm (Finset.sup_le fun i _ ↦ WithBot.coe_le_coe.mpr (Fin.le_last i))
            (Finset.le_max ht)
        rw [hmax]
        simp [ht, hv.ne']
      · cases hm : s.max with
        | bot => simp [ht]
        | coe i =>
          have hi : i ∈ s := Finset.mem_of_max hm
          have hne : top ≠ i := fun h ↦ ht (h ▸ hi)
          have hle : i ≤ top := Fin.le_last i
          simp [ht, hne, hle]
    _ ↔ _ := by
      by_cases h : r.entry top = 0 <;> simp [hs, eligible, favors, h]

end WinRecord

end Cslib.Games.ParityGame
