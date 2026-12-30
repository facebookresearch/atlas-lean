/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PancakeFlipping.Keys

/-!
# Selecting one true occurrence in each clause

With the paired stop word suspended in the context, entering a row
requires a choice of an unlocked receiver. The selected receiver stays
sorted as the remaining keys are delivered. Once the other two receivers
are unlocked, the delayed calls can finish the row if the continuation
with the row sorted wins.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

namespace Row

variable (r : Row)

private def receivers (o : Signal) (s : List ℕ) :=
  lamp (r.base + 114) (o r.a) ++ lamp (r.base + 126) (o r.b) ++
    lamp (r.base + 138) (o r.c) ++ s

private def tested (o : Signal) (s : List ℕ) (a : Option Bool) :=
  (if a = none then segment (r.base + 114) 12 else lamp (r.base + 114) (o r.a)) ++
  (if a = some false then segment (r.base + 126) 12 else lamp (r.base + 126) (o r.b)) ++
  (if a = some true then segment (r.base + 138) 12 else lamp (r.base + 138) (o r.c)) ++ s

private theorem first (o : Signal) (s : List ℕ) :
    r.triple.device.Begins (r.receivers o s)
      (fun a t => o (r.selected a) = true ∧ t = r.tested o s a) := by
  apply r.triple.begins
  · have h := reads_test (r.base + 114) (o r.a)
      (lamp (r.base + 126) (o r.b) ++ lamp (r.base + 138) (o r.c) ++ s)
    change Reads _ _ (r.tested o s none) _
    simpa [receivers, tested, selected] using! h
  · have h := (reads_test (r.base + 126) (o r.b) (lamp (r.base + 138) (o r.c) ++ s)).skip
      (lamp (r.base + 114) (o r.a))
    change Reads _ _ (r.tested o s (some false)) _
    simpa [receivers, tested, selected] using! h
  · have h := (reads_test (r.base + 138) (o r.c) s).skip
      (lamp (r.base + 114) (o r.a) ++ lamp (r.base + 126) (o r.b))
    change Reads _ _ (r.tested o s (some true)) _
    simpa [receivers, tested, selected] using! h

/-- If the context contains the paired stop word in either orientation,
the first call wins exactly when a true occurrence can be chosen with
a winning continuation after testing just that receiver. -/
theorem enter (o : Signal) (s x : List ℕ) (hx : Inside r.triple.device.stop x) :
    Wins (r.triple.device.start ++ x ++ r.ready o ++ s) ↔
      ∃ a, o (r.selected a) = true ∧ Wins (x ++ r.used a o ++ s) := by
  have he := r.first o s x hx
  simp only [ready, used, tested, receivers, List.append_assoc] at he ⊢
  rw [he]
  apply exists_congr
  intro a
  exact ⟨by rintro ⟨_, ⟨h, rfl⟩, hw⟩; exact ⟨h, hw⟩,
    fun ⟨h, hw⟩ => ⟨_, ⟨h, rfl⟩, hw⟩⟩

private def finished (s : List ℕ) :=
  segment (r.base + 114) 12 ++ segment (r.base + 126) 12 ++ segment (r.base + 138) 12 ++ s

private theorem finish_first (s : List ℕ) :
    r.triple.device.Completes none (r.tested (fun _ => true) s none) (r.finished s) := by
  let u := segment (r.base + 114) 12 ++ segment (r.base + 126) 12 ++
      unlocked (r.base + 138) ++ s
  let v := segment (r.base + 114) 12 ++ unlocked (r.base + 126) ++
      segment (r.base + 138) 12 ++ s
  let R := fun (a : Bool) (t : List ℕ) => true = true ∧ t = if a then v else u
  have h : r.triple.inner.binary.Begins (r.tested (fun _ => true) s none) R := by
    apply Switch.binary_begins
    rintro (_ | _)
    · change Reads _ _ u (true = true)
      simpa [tested, lamp, u] using!
        (reads_test (r.base + 126) true (unlocked (r.base + 138) ++ s)).skip
          (segment (r.base + 114) 12)
    · change Reads _ _ v (true = true)
      simpa [tested, lamp, v] using! (reads_test (r.base + 138) true s).skip
        (segment (r.base + 114) 12 ++ unlocked (r.base + 126))
  apply r.triple.complete_none h (a := false) (u := u) ⟨rfl, rfl⟩
  have hf := (reads_test (r.base + 138) true s).skip
    (segment (r.base + 114) 12 ++ segment (r.base + 126) 12)
  have h₁ : Reads r.triple.three u (r.finished s) (true = true) := by
    simpa [finished, lamp, u] using! hf
  exact (r.triple.inner.binary_ends false h₁).completes ⟨rfl, rfl⟩


private theorem finish_later (a : Bool) (s : List ℕ) :
    r.triple.device.Completes (some a) (r.tested (fun _ => true) s (some a)) (r.finished s) := by
  let p := if a then unlocked (r.base + 126) else segment (r.base + 126) 12
  let q := if a then segment (r.base + 138) 12 else unlocked (r.base + 138)
  let u := segment (r.base + 114) 12 ++ p ++ q ++ s
  have h : Reads r.triple.one (r.tested (fun _ => true) s (some a)) u (true = true) := by
    have he := reads_test (r.base + 114) true (p ++ q ++ s)
    cases a <;> simpa [tested, lamp, u, p, q] using! he
  apply r.triple.complete_some h (u := u) ⟨rfl, rfl⟩
  have hf : Reads (if a then r.triple.two else r.triple.three) u
      (r.finished s) (true = true) := by
    cases a
    · simpa [finished, u, p, q, lamp] using! (reads_test (r.base + 138) true s).skip
        (segment (r.base + 114) 12 ++ segment (r.base + 126) 12)
    · simpa [finished, u, p, q, lamp] using!
        (reads_test (r.base + 126) true (segment (r.base + 138) 12 ++ s)).skip
          (segment (r.base + 114) 12)
  exact (r.triple.inner.binary_ends a hf).completes ⟨rfl, rfl⟩

/-- With the untested receivers unlocked, the delayed calls win whenever
the continuation with all 150 entries sorted wins. -/
theorem finish (a : Option Bool) (x s : List ℕ) (hw : Wins (x ++ segment r.base 150 ++ s)) :
    Wins (r.triple.device.stop ++ x ++ r.used a (fun _ => true) ++ s) := by
  have h : r.triple.device.Completes a (r.tested (fun _ => true) s a) (r.finished s) := by
    cases a with
    | none => exact r.finish_first s
    | some b => exact r.finish_later b s
  have he : segment r.base 150 = r.triple.device.finalStore ++
      segment (r.base + 114) 12 ++ segment (r.base + 126) 12 ++
        segment (r.base + 138) 12 := by
    change segment r.base 150 = segment r.base 114 ++ _ ++ _ ++ _
    rw [segment_join, segment_join, segment_join]
  rw [he] at hw
  have ht : Wins (x ++ r.triple.device.finalStore ++ r.finished s) := by
    simpa only [finished, List.append_assoc] using hw
  simpa only [used, tested, List.append_assoc] using h x ht

end Row


/-! ### Literal tests and receivers for a list of clauses -/
namespace Rows

/-- First calls of the outer switches. -/
def starts (rs : List Row) := rs.flatMap fun r => r.triple.device.start

/-- Paired delayed calls, one pair per row. -/
def stops (rs : List Row) := rs.flatMap fun r => r.triple.device.stop

/-- Stores before testing any clause, with keys delivered according to `o`. -/
def ready (rs : List Row) (o : Signal) := rs.flatMap fun r => r.ready o

/-- Key instructions for all occurrences indicated by `req`. -/
def keys (rs : List Row) (req : Signal) := rs.flatMap fun r => r.keys req

/-- All row intervals in order, each sorted. -/
def sorted (rs : List Row) := rs.flatMap fun r => segment r.base 150

/-- Every row has a literal for which the signal is true. -/
def Satisfied (rs : List Row) (o : Signal) := ∀ r ∈ rs, ∃ a, o (r.selected a) = true

/-- The possible stores after one successful test per row. The resulting function
allows more keys to be delivered without changing any already tested receiver. -/
inductive Played (o : Signal) : List Row → (Signal → List ℕ) → Prop
  | nil : Played o [] (fun _ => [])
  | cons {r : Row} {rs : List Row} {f : Signal → List ℕ} (a : Option Bool)
      (h : o (r.selected a) = true) (tail : Played o rs f) :
      Played o (r :: rs) (fun v => r.used a v ++ f v)

variable {o : Signal} {rs : List Row} {f : Signal → List ℕ}

/-- Untested rows respond to every eligible request. -/
theorem ready_routes (rs : List Row) (m : Signal) : Routes (keys rs) (ready rs) m := by
  induction rs with
  | nil => exact Routes.fixed []
  | cons r rs ih => exact (r.ready_routes m).append ih

/-- The recorded tests witness satisfaction. -/
theorem Played.satisfied (h : Played o rs f) : Satisfied rs o := by
  induction h with
  | nil => simp [Satisfied]
  | cons a ha _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨a, ha⟩
    · exact ih r hr

/-- A true occurrence in every row supplies a possible set of tests. -/
theorem Satisfied.played (h : Satisfied rs o) : ∃ f, Played o rs f := by
  induction rs with
  | nil => exact ⟨_, .nil⟩
  | cons r rs ih =>
    obtain ⟨a, ha⟩ := h r (by simp)
    obtain ⟨f, hf⟩ := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    exact ⟨_, .cons a ha hf⟩

/-- Once each row has been tested, keys for initially false literals can still be sent. -/
theorem Played.routes (h : Played o rs f) : Routes (keys rs) f (fun l => !o l) := by
  induction h with
  | nil => exact Routes.fixed []
  | cons a ha _ ih => exact (Row.used_routes _ _ _ ha).append ih

/-- After all remaining keys are delivered, the stop words can finish the rows
whenever the continuation with every row sorted wins. -/
theorem Played.finish (h : Played o rs f) (x s : List ℕ)
    (hw : Wins (x ++ sorted rs ++ s)) :
    Wins (stops rs ++ x ++ f (fun _ => true) ++ s) := by
  induction h generalizing x with
  | nil => simpa [stops, sorted] using hw
  | @cons r rs f a ha _ ih =>
    have ht := ih (x ++ segment r.base 150) (by
      simpa only [sorted, List.flatMap_cons, List.append_assoc] using hw)
    have he := r.finish a (stops rs ++ x) (f (fun _ => true) ++ s)
      (by simpa only [List.append_assoc] using ht)
    simpa only [stops, List.flatMap_cons, List.append_assoc] using he

/-- Execute the first calls in row order. The entire list of delays is still
present in the context, with arbitrary words `x` before it and `v` after it. -/
theorem enter (rs : List Row) (o : Signal) (x v s : List ℕ) :
    Wins (starts rs ++ x ++ stops rs ++ v ++ ready rs o ++ s) ↔
      ∃ f, Played o rs f ∧ Wins (x ++ stops rs ++ v ++ f o ++ s) := by
  induction rs generalizing x v with
  | nil =>
    constructor
    · intro h
      exact ⟨_, .nil, h⟩
    · rintro ⟨_, h, hw⟩
      cases h
      exact hw
  | cons r rs ih =>
    have he := r.enter o (ready rs o ++ s)
      (starts rs ++ x ++ r.triple.device.stop ++ stops rs ++ v)
      (Or.inl ⟨starts rs ++ x, stops rs ++ v, by simp⟩)
    simp only [starts, stops, ready, List.flatMap_cons, List.append_assoc] at he ⊢
    rw [he]
    have ht (a : Option Bool) := ih (x ++ r.triple.device.stop) (v ++ r.used a o)
    simp only [starts, stops, ready, List.append_assoc] at ht
    constructor
    · rintro ⟨a, ha, hw⟩
      obtain ⟨f, hf, hw⟩ := (ht a).mp hw
      exact ⟨_, .cons a ha hf, by simpa only [List.append_assoc] using hw⟩
    · rintro ⟨_, h, hw⟩
      cases h with
      | cons a ha hf =>
        exact ⟨a, ha, (ht a).mpr ⟨_, hf, by simpa only [List.append_assoc] using hw⟩⟩

end Rows

end MetaMathlibExt.Complexity.NPComplete.PancakeFlipping
