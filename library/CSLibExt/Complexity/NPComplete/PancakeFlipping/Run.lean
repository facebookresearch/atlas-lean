/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PancakeFlipping.Assignment

/-!
# Sorting the complete word

The header orders the first column calls before the clause tests and
places both sets of delayed calls after those tests. With distinct column
labels covering the rows, a win yields a satisfying assignment. Conversely,
a satisfying assignment gives a win if the sorted column and row intervals
with the same suffix form a winning word.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

/-- Initial word before appending a sentinel. The header consists of the two
groups of first calls followed by the two groups of delayed calls. -/
def program (cs : List Column) (rs : List Row) :=
  Columns.starts cs ++ Rows.starts rs ++ Columns.stops cs ++ Rows.stops rs ++
    Columns.fresh rs cs ++ Rows.ready rs (fun _ => false)

/-- A literal is true when the chosen bit matches its polarity. -/
def truth (a : ℕ → Bool) : Signal := fun l => l.2 == a l.1

private def early (cs : List Column) (a : ℕ → Bool) :=
  Columns.deliver cs a (fun _ => false)

private theorem early_iff {cs : List Column} {rs : List Row} (hc : Columns.Covers cs rs)
    (a : ℕ → Bool) :
    Rows.Satisfied rs (early cs a) ↔ Rows.Satisfied rs (truth a) := by
  unfold Rows.Satisfied
  apply forall_congr'
  intro r
  apply forall_congr'
  intro hr
  apply exists_congr
  intro b
  simp [early, Columns.deliver, hc r hr b, truth]

private theorem tested {o : Signal} {f : Signal → List ℕ} {rs : List Row}
    (hf : Rows.Played o rs f) (v : Signal) (hv : ∀ r ∈ rs, ∀ a, v (r.selected a) = true) :
    f v = f (fun _ => true) := by
  induction hf with
  | nil => rfl
  | @cons r rs f a h _ ih =>
    have h₁ : v r.a = true := hv r (by simp) none
    have h₂ : v r.b = true := hv r (by simp) (some false)
    have h₃ : v r.c = true := hv r (by simp) (some true)
    simp only [Row.used, h₁, h₂, h₃, ih (fun u hu => hv u (List.mem_cons_of_mem _ hu))]

private theorem enter_all {cs : List Column} (hd : (Columns.labels cs).Nodup)
    (rs : List Row) (s : List ℕ) :
    Wins (program cs rs ++ s) ↔
      ∃ a f, Rows.Played (early cs a) rs f ∧
        Wins (Columns.stops cs ++ Rows.stops rs ++ Columns.middle rs cs a ++
          f (early cs a) ++ s) := by
  have he := Columns.enter cs rs (fun _ => false) (Rows.starts rs) (Rows.stops rs) s hd
    (by simp)
  unfold program
  rw [he]
  apply exists_congr
  intro a
  exact Rows.enter rs (early cs a) (Columns.stops cs) (Columns.middle rs cs a) s

/-- With distinct column labels covering the rows, a winning program followed
by any suffix gives an assignment satisfying every row. -/
theorem read_assignment {cs : List Column} {rs : List Row} {s : List ℕ}
    (hd : (Columns.labels cs).Nodup) (hc : Columns.Covers cs rs)
    (hw : Wins (program cs rs ++ s)) : ∃ a, Rows.Satisfied rs (truth a) := by
  obtain ⟨a, _, hf, _⟩ := (enter_all hd rs s).mp hw
  exact ⟨a, (early_iff hc a).mp hf.satisfied⟩

/-- With distinct column labels covering the rows and a satisfying assignment,
the program wins if the ordered column and row intervals followed by the same
suffix win. -/
theorem run_assignment {cs : List Column} {rs : List Row} {s : List ℕ}
    (hd : (Columns.labels cs).Nodup) (hc : Columns.Covers cs rs)
    (a : ℕ → Bool) (ha : Rows.Satisfied rs (truth a))
    (hw : Wins (Columns.sorted cs ++ Rows.sorted rs ++ s)) :
    Wins (program cs rs ++ s) := by
  obtain ⟨f, hf⟩ := ((early_iff hc a).mpr ha).played
  refine (enter_all hd rs s).mpr ⟨a, f, hf, ?_⟩
  apply Columns.finish hf.routes a _ _ hd
  · intro i hi
    cases hi' : a i <;> simp [early, Columns.deliver, hi, hi']
  · rw [tested hf]
    · exact hf.finish _ _ hw
    intro r hr b
    generalize he : r.selected b = l
    have hl : l.1 ∈ Columns.labels cs := he ▸ hc r hr b
    cases hp : l.2 <;> cases hv : a l.1 <;> simp [early, Columns.deliver, hl, hp, hv]

end MetaMathlibExt.Complexity.NPComplete.PancakeFlipping
