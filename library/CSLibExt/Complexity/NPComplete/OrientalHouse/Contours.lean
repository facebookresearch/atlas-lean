/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Orders

/-!
# First contacts on the compressed contours

Each bounded trace certifies a terminating path to the prescribed contact.
Every suffix of that trace has the same destination.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Tile

/-- The first stop reached after starting a directed run. -/
inductive Arrives (rs : List Run) (stops : List Point) (dest : Point) : Point × Point → Prop
  | stop {p} : dest ∈ stops → Arrives rs stops dest (p, dest)
  | next {p q} : q ∉ stops → Arrives rs stops dest (q, turn rs p q) →
      Arrives rs stops dest (p, q)

variable {rs : List Run} {pairs : List (Point × Point)} {p q z : Point} {d : Point × Point}
  {stops : List Point}

private theorem trace_arrives {k : ℕ}
    (endpt : (trace rs stops k p q).getLast?.map Prod.snd = some z) (hz : z ∈ stops)
    (hd : d ∈ trace rs stops k p q) : Arrives rs stops z d := by
  induction k generalizing p q d with
  | zero => simp [trace] at hd
  | succ k ih =>
    rw [trace] at endpt hd
    by_cases h : q ∈ stops
    · simp only [h, ite_true, List.mem_singleton, List.getLast?_singleton, Option.map_some,
        Option.some.injEq] at hd endpt
      subst d z
      exact .stop h
    rw [ite_eq_right h] at endpt hd
    cases k with
    | zero =>
      simp [trace] at endpt
      exact (h (endpt.symm ▸ hz)).elim
    | succ k =>
      let l := trace rs stops (k + 1) q (turn rs p q)
      have ne : l ≠ [] := by simp [l, trace]
      have tail : l.getLast?.map Prod.snd = some z := by
        rwa [List.getLast?_cons_of_ne_nil ne] at endpt
      rcases List.mem_cons.mp hd with rfl | hm
      · exact .next h (ih tail (by simp [trace]))
      · exact ih tail hm

/-- The prescribed successor of every stop is itself a stop. -/
def ClosedPairs (pairs : List (Point × Point)) := ∀ e ∈ pairs, e.2 ∈ pairs.map Prod.fst

theorem gate_closed (m : Shape) : ClosedPairs (gatePairs m) := by
  unfold ClosedPairs
  cases m <;> decide +kernel

theorem signal_closed (m : Shape) : ClosedPairs (signalPairs m) := by
  unfold ClosedPairs
  cases m <;> decide +kernel

/-- For a verified closed list of pairs, the unique exit at each starting contact
leads to its partner. Every run on that tour has the same destination. -/
theorem first_return (h : follows rs pairs) (hc : ClosedPairs pairs) (he : (p, z) ∈ pairs) :
    let stops := pairs.map Prod.fst
    (∃ q, exits rs p = [q] ∧ Arrives rs stops z (p, q)) ∧
      ∀ d ∈ tour rs stops p, Arrives rs stops z d := by
  intro stops
  have endpt : (tour rs stops p).getLast?.map Prod.snd = some z :=
    (follows_spec h).1 _ he
  have hz : z ∈ stops := hc _ he
  unfold tour at endpt ⊢
  split at endpt
  · next q eq =>
    rw [eq]
    exact ⟨⟨q, rfl, trace_arrives endpt hz (by rw [trace]; exact List.mem_cons_self)⟩,
      fun _ hd => trace_arrives endpt hz hd⟩
  · simp at endpt

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Tile
