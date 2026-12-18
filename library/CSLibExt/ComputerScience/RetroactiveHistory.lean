/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.DataStructures.RetroactiveHistory
import Std.Data.TreeMap.Lemmas

/-!
# Specification of the reference retroactive-history machine

The reference machine `run` implements retroactive operations on a legal finite history of
updates at distinct timestamps. The ordered list `history.toList` is replayed from `initial`;
`step` returns `none` for an illegal update. Insertion requires a vacant timestamp, deletion
requires an occupied timestamp, and either edit succeeds exactly when the entire edited history
remains legal. Both interfaces answer present queries on the resulting present state; the full
interface also answers queries after the updates at or before the specified time. The main
result is `Cslib.Algorithms.Lean.RetroactiveHistory.run_spec`, which states this replay and
rejection specification for `run`.

## References

* E. D. Demaine, J. Iacono and S. Langerman, *Retroactive data structures*, ACM Transactions on
  Algorithms 3(2), Article 13 (2007), §§2.1–2.4. `https://doi.org/10.1145/1240233.1240236`.
  Sections 2.1–2.4 define the partial and full interfaces and assume valid edits. The paper does
  not prove the replay and rejection specification for `run`.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.RetroactiveHistory

universe u v w e

/-- The machine's replay fold equals the list replay over the entries kept by the cutoff. -/
private theorem run_replay_eq {Time : Type u} {Update : Type v} {State : Type w} [Ord Time]
    (initial : State) (step : State → Update → Option State)
    (entries : Std.TreeMap Time Update) (through : Option Time) :
    entries.foldlM
        (fun s t update ↦ if through.any (fun cut ↦ compare t cut == .gt) then some s
          else step s update) initial =
      ((entries.toList.filter (fun entry ↦
        !through.any (fun cut ↦ compare entry.1 cut == .gt))).foldlM
          (fun state entry ↦ step state entry.2) initial) := by
  rw [Std.TreeMap.foldlM_eq_foldlM_toList, List.foldlM_filter]
  congr 1
  funext s e
  cases h : through.any (fun cut ↦ compare e.1 cut == .gt) <;> simp

/-- Under a pairwise relation antitone in the kept entries, filtering keeps a prefix. -/
private theorem filter_eq_prefix_of_pairwise {Entry : Type e} (p : Entry → Bool)
    (R : Entry → Entry → Prop) (l : List Entry) (hpair : l.Pairwise R)
    (hanti : ∀ a b, R a b → p b = true → p a = true) :
    ∃ pre post, l = pre ++ post ∧ l.filter p = pre := by
  induction l with
  | nil => exact ⟨[], [], rfl, rfl⟩
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hpair
    obtain ⟨hmem, hpair⟩ := hpair
    cases hhd : p hd
    · have hall : ∀ x ∈ tl, p x = false := by
        intro x hx
        by_cases hxT : p x = true
        · exact absurd (hanti hd x (hmem x hx) hxT) (by simp [hhd])
        · exact Bool.eq_false_of_ne_true hxT
      have hnil : tl.filter p = [] :=
        List.filter_eq_nil_iff.mpr (fun x hx => by simp [hall x hx])
      exact ⟨[], hd :: tl, rfl, by simp [hhd, hnil]⟩
    · obtain ⟨pre, post, rfl, hfil⟩ := ih hpair
      exact ⟨hd :: pre, post, rfl, by simp [hhd, hfil]⟩

/-- Entries kept by a cutoff form a downward-closed set in key order: an entry before a kept
entry is kept. -/
private theorem cutoff_kept_of_lt {Time : Type u} {Update : Type v} [Ord Time] [Std.TransOrd Time]
    (cut : Time) (a b : Time × Update) (hlt : compare a.1 b.1 = .lt)
    (hb : !(compare b.1 cut == .gt)) : !(compare a.1 cut == .gt) := by
  have hle : (compare b.1 cut).isLE = true := by
    simpa [Ordering.isLE_eq_not_beq_gt] using hb
  have hac : compare a.1 cut = .lt := Std.TransCmp.lt_of_lt_of_isLE hlt hle
  rw [← Ordering.isLE_eq_not_beq_gt, hac]
  exact Ordering.isLE_lt

/-- With no cutoff, the machine keeps every entry. -/
private theorem filter_none_eq_self {Time : Type u} {Update : Type v} [Ord Time]
    (l : List (Time × Update)) :
    l.filter (fun entry ↦ !Option.none.any (fun cut ↦ compare entry.1 cut == .gt)) = l := by
  simp [Option.any_none]

/-- Equation for `run` on an insertion request. -/
private theorem run_insert {Time : Type u} {Update : Type v} {State : Type w}
    [Ord Time] [Std.TransOrd Time] [Std.LawfulEqOrd Time]
    (initial : State) (step : State → Update → Option State)
    (history : Std.TreeMap Time Update) (full : Bool) (time : Time) (update : Update) :
    run initial step history (.insert (full := full) time update) =
      if history.contains time then none else
        (((history.insert time update).foldlM
          (fun s t u ↦ if Option.none.any (fun cut ↦ compare t cut == .gt) then some s
            else step s u) initial).map
          (fun _ ↦ (history.insert time update, PUnit.unit))) := rfl

/-- Equation for `run` on a deletion request. -/
private theorem run_erase {Time : Type u} {Update : Type v} {State : Type w}
    [Ord Time] [Std.TransOrd Time] [Std.LawfulEqOrd Time]
    (initial : State) (step : State → Update → Option State)
    (history : Std.TreeMap Time Update) (full : Bool) (time : Time) :
    run initial step history (.erase (full := full) time) =
      if history.contains time then
        (((history.erase time).foldlM
          (fun s t u ↦ if Option.none.any (fun cut ↦ compare t cut == .gt) then some s
            else step s u) initial).map
          (fun _ ↦ (history.erase time, PUnit.unit)))
      else none := rfl

/-- Equation for `run` on a present-query request. -/
private theorem run_query {Time : Type u} {Update : Type v} {State : Type w}
    [Ord Time] [Std.TransOrd Time] [Std.LawfulEqOrd Time]
    (initial : State) (step : State → Update → Option State)
    (history : Std.TreeMap Time Update) (full : Bool) (α : Type w) (read : State → α) :
    run initial step history (.query (full := full) read) =
      ((history.foldlM
        (fun s t u ↦ if Option.none.any (fun cut ↦ compare t cut == .gt) then some s
          else step s u) initial).map
        (fun state ↦ (history, read state))) := rfl

/-- Equation for `run` on a historical-query request. -/
private theorem run_queryAt {Time : Type u} {Update : Type v} {State : Type w}
    [Ord Time] [Std.TransOrd Time] [Std.LawfulEqOrd Time]
    (initial : State) (step : State → Update → Option State)
    (history : Std.TreeMap Time Update) (time : Time) (α : Type w) (read : State → α) :
    run initial step history (.queryAt time read) =
      ((history.foldlM
        (fun s t u ↦ if (Option.some time).any (fun cut ↦ compare t cut == .gt) then some s
          else step s u) initial).map
        (fun state ↦ (history, read state))) := rfl

/-- Given `[Ord Time]`, an initial state `initial`, and an update function
`step : State → Update → Option State`, replaying the history `entries` without a cutoff and
mapping the result to `(entries, PUnit.unit)` yields `some (edited, PUnit.unit)` exactly when
`edited = entries` and the full replay of `edited` from `initial` using `step` succeeds. -/
private theorem map_replay_eq_some_iff {Time : Type u} {Update : Type v} {State : Type w}
    [Ord Time] (initial : State) (step : State → Update → Option State)
    (entries edited : Std.TreeMap Time Update) :
    ((entries.foldlM
        (fun s t u ↦ if Option.none.any (fun cut ↦ compare t cut == .gt) then some s
          else step s u) initial).map
        (fun _ ↦ (entries, PUnit.unit.{w + 1}))) = some (edited, PUnit.unit) ↔
      edited = entries ∧ ∃ state : State,
        (edited.toList.filter (fun entry ↦
          !Option.none.any (fun cut ↦ compare entry.1 cut == .gt))).foldlM
            (fun state entry ↦ step state entry.2) initial = some state := by
  rw [run_replay_eq, Option.map_eq_some_iff]
  constructor
  · rintro ⟨state, hstate, hedit⟩
    simp only [Prod.mk.injEq, and_true] at hedit
    subst hedit
    exact ⟨rfl, state, hstate⟩
  · rintro ⟨rfl, state, hstate⟩
    exact ⟨state, hstate, rfl⟩

/-- **Specification of the reference retroactive-history machine, as a statement.**
The reference machine `run` implements retroactive
operations on a legal finite history of updates at distinct timestamps. The ordered list
`history.toList` is replayed from `initial`; `step` returns `none` for an illegal update.
Insertion requires a vacant timestamp, deletion requires an occupied timestamp, and either
edit succeeds exactly when the entire edited history remains legal. Replaying the edited
history includes every later update, so its effects propagate along the single timeline.
Both interfaces answer present queries on the resulting present state. The full interface
also answers queries after the updates at or before the specified time; `Request.queryAt`
is available only with `full = true`. Ordinary present updates are insertions at a new time
after all recorded updates. No complexity bound is asserted.

Source: E. D. Demaine, J. Iacono and S. Langerman, "Retroactive data structures",
ACM Transactions on Algorithms 3(2), Article 13 (2007), §§2.1–2.4;
https://doi.org/10.1145/1240233.1240236. Sections 2.1–2.4 define the partial and full interfaces
and assume valid edits. The paper does not prove the replay and rejection specification for `run`.
-/
public theorem run_spec {Time : Type u} {Update : Type v} {State : Type w}
    [Ord Time] [Std.TransOrd Time] [Std.LawfulEqOrd Time]
    (initial : State) (step : State → Update → Option State)
    (history : Std.TreeMap Time Update) (present : State)
    (hlegal : history.toList.foldlM (fun state entry ↦ step state entry.2) initial =
      some present) :
    let replay := fun (entries : Std.TreeMap Time Update) (through : Option Time) ↦
      (entries.toList.filter (fun entry ↦
        !through.any (fun cut ↦ compare entry.1 cut == .gt))).foldlM
          (fun state entry ↦ step state entry.2) initial
    (∀ (full : Bool) (time : Time) (update : Update) (edited : Std.TreeMap Time Update),
      run initial step history (.insert (full := full) time update) =
          some (edited, PUnit.unit) ↔
        history.contains time = false ∧ edited = history.insert time update ∧
          ∃ state : State, replay edited none = some state) ∧
    (∀ (full : Bool) (time : Time) (edited : Std.TreeMap Time Update),
      run initial step history (.erase (full := full) time) = some (edited, PUnit.unit) ↔
        history.contains time = true ∧ edited = history.erase time ∧
          ∃ state : State, replay edited none = some state) ∧
    (∀ (full : Bool) (α : Type w) (read : State → α),
      run initial step history (.query (full := full) read) = some (history, read present)) ∧
    (∀ (time : Time) (α : Type w) (read : State → α),
      ∃ state : State, replay history (some time) = some state ∧
        run initial step history (.queryAt time read) = some (history, read state)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    intro full time update edited
    rw [run_insert]
    by_cases hcon : history.contains time = true
    · rw [ite_eq_left hcon]
      simp [hcon]
    · rw [ite_eq_right hcon]
      have hconF : history.contains time = false := Bool.eq_false_of_ne_true hcon
      simp only [hconF, true_and]
      exact map_replay_eq_some_iff initial step (history.insert time update) edited
  · dsimp only
    intro full time edited
    rw [run_erase]
    by_cases hcon : history.contains time = true
    · rw [ite_eq_left hcon]
      simp only [hcon, true_and]
      exact map_replay_eq_some_iff initial step (history.erase time) edited
    · rw [ite_eq_right hcon]
      have hconF : history.contains time = false := Bool.eq_false_of_ne_true hcon
      simp [hconF]
  · intro full α read
    rw [run_query, run_replay_eq, filter_none_eq_self]
    simp only [hlegal, Option.map_some]
  · dsimp only
    intro time α read
    rw [run_queryAt, run_replay_eq]
    simp only [Option.any_some]
    have hord : history.toList.Pairwise (fun a b => compare a.1 b.1 = .lt) :=
      Std.TreeMap.ordered_keys_toList
    obtain ⟨pre, post, happ, hfil⟩ :=
      filter_eq_prefix_of_pairwise _ _ _ hord (cutoff_kept_of_lt time)
    rw [happ, List.foldlM_append] at hlegal
    obtain ⟨state, hstate, -⟩ := Option.bind_eq_some_iff.mp hlegal
    refine ⟨state, ?_, ?_⟩
    · rw [hfil]
      exact hstate
    · rw [hfil]
      simp only [hstate, Option.map_some]

end Cslib.Algorithms.Lean.RetroactiveHistory
