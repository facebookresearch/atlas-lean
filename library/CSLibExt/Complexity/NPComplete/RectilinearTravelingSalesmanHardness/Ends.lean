/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Strip

/-!
# The ends of the variable lanes and the clause checks

Free signals at the top choose the assignment. Each intermediate check
requires the accumulated bit and starts a new false bit without breaking
any variable lane. The bottom check terminates all lanes.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman.Lanes

open Patch

@[expose] public section

/-- A single chip at the left end of a lane. -/
def stub (c : Chip) := Program.row [c, .blank, .blank]

/-- A distinguished accumulator chip beside `n` copies of a variable chip. -/
def ends (n : ℕ) (a b : Chip) := (stub a).beside (copies (stub b) n)

/-- Start the accumulator at false and choose the assignment. -/
def start (n : ℕ) := ends n .low .free

/-- Require true, start false and carry the assignment to the next clause. -/
def reset (n : ℕ) := ends n .reset .wire

/-- Require true and terminate the lanes. -/
def finish (n : ℕ) := ends n .check .stop

end

variable {p : Patch} {i o : Bool} {m : Mode} {x y : List Bool} {n : ℕ}

private theorem stub_rel (c : Chip) : (stub c).Rel m x y ↔ c.rule m x y := by
  have blank (a b) : Chip.blank.rule m a b ↔ a = [] ∧ b = [] := by cases m <;> rfl
  simp [stub, Program.cons, Program.empty, blank, and_assoc]

private theorem fits_ends {a b : Chip} (ha : Fits (stub a) 1 i o)
    (hb : Fits (stub b) 1 i o) (n : ℕ) : Fits (ends n a b) (n + 1) i o := by
  rw [ends, Nat.add_comm n 1]
  exact ha.beside (hb.copies n) (by simp [copies_height, stub, Program.height])

private theorem free : Fits (stub .free) 1 false true :=
  ⟨Program.covered _, rfl, rfl, rfl⟩

private theorem wire : Fits (stub .wire) 1 true true :=
  ⟨Program.covered _, rfl, rfl, rfl⟩

private theorem stop : Fits (stub .stop) 1 true false :=
  ⟨Program.covered _, rfl, rfl, rfl⟩

/-- The initial row has `n + 1` outputs and no inputs. -/
public theorem start_fits (n : ℕ) : Fits (start n) (n + 1) false true :=
  fits_ends ⟨Program.covered _, rfl, rfl, rfl⟩ free n

/-- The intermediate check exposes every lane at both ends. -/
public theorem reset_fits (n : ℕ) : Fits (reset n) (n + 1) true true :=
  fits_ends ⟨Program.covered _, rfl, rfl, rfl⟩ wire n

/-- The final row has `n + 1` inputs and no outputs. -/
public theorem finish_fits (n : ℕ) : Fits (finish n) (n + 1) true false :=
  fits_ends ⟨Program.covered _, rfl, rfl, rfl⟩ stop n

private def faceWord (b : Bool) (v : List Bool) := if b then v else []

private theorem repeat_rel (hp : Fits p 1 i o)
    (h : ∀ x y, p.Rel m x y ↔ ∃ a, x = faceWord i [a] ∧ y = faceWord o [a]) :
    (copies p n).Rel m x y ↔ ∃ v : List Bool,
      v.length = n ∧ x = faceWord i v ∧ y = faceWord o v := by
  induction n generalizing x y with
  | zero => simp [copies_zero, faceWord]
  | succ n ih =>
    have join (b : Bool) (a : Bool) (v : List Bool) :
        faceWord b [a] ++ faceWord b v = faceWord b (a :: v) := by cases b <;> rfl
    rw [hp.copies_rel]
    simp only [h, ih]
    constructor
    · rintro ⟨_, _, _, _, rfl, rfl, ⟨a, rfl, rfl⟩, v, hv, rfl, rfl⟩
      exact ⟨a :: v, by simp [hv], join _ _ _, join _ _ _⟩
    · rintro ⟨v, hv, rfl, rfl⟩
      obtain ⟨a, v, rfl, he⟩ := List.length_eq_succ_iff.mp hv
      exact ⟨_, _, _, _, (join _ _ _).symm, (join _ _ _).symm,
        ⟨a, rfl, rfl⟩, v, he, rfl, rfl⟩

private theorem ends_rel {a b : Chip} (hb : Fits (stub b) 1 i o)
    (h : ∀ x y, b.rule m x y ↔ ∃ u, x = faceWord i [u] ∧ y = faceWord o [u]) :
    (ends n a b).Rel m x y ↔ ∃ l r v, v.length = n ∧ x = l ++ faceWord i v ∧
      y = r ++ faceWord o v ∧ a.rule m l r := by
  have hf : ∀ x y, (stub b).Rel m x y ↔ ∃ u, x = faceWord i [u] ∧ y = faceWord o [u] :=
    fun _ _ => (stub_rel b).trans (h _ _)
  rw [ends, rel_beside (p := stub a) (Program.covered _).toValid
    (hb.copies n).toValid
    (by simp [stub, copies_height, Program.height])]
  simp only [repeat_rel hb hf, stub_rel]
  constructor
  · rintro ⟨l, _, r, _, rfl, rfl, ha, v, hv, rfl, rfl⟩
    exact ⟨_, _, _, hv, rfl, rfl, ha⟩
  · rintro ⟨l, r, v, hv, rfl, rfl, ha⟩
    exact ⟨_, _, _, _, rfl, rfl, ha, v, hv, rfl, rfl⟩

/-- Initial logic traces allow any assignment of length `n` after a false bit. -/
public theorem start_rel :
    (start n).Rel .logic [] y ↔ ∃ v : List Bool, v.length = n ∧ y = false :: v := by
  rw [start, ends_rel free (by simp [Chip.rule, faceWord])]
  simp [Chip.rule, faceWord]

/-- The final check accepts exactly a true bit followed by an assignment. -/
public theorem finish_rel :
    (finish n).Rel .logic x [] ↔ ∃ v : List Bool, v.length = n ∧ x = true :: v := by
  rw [finish, ends_rel stop (by simp [Chip.rule, faceWord])]
  simp [Chip.rule, faceWord]

/-- Reset a true bit to false, keeping the same assignment of length `n`. -/
public theorem reset_rel :
    (reset n).Rel .logic x y ↔ ∃ v : List Bool, v.length = n ∧ x = true :: v ∧ y = false :: v := by
  rw [reset, ends_rel wire (by simp [Chip.rule, faceWord])]
  simp [Chip.rule, faceWord]

/-- In link mode the accumulator colors on opposite sides of reset may
differ. The other `n` colors agree across it. -/
public theorem reset_link (h : (reset n).Rel .link x y) :
    ∃ a b v, v.length = n ∧ x = a :: v ∧ y = b :: v := by
  rw [reset, ends_rel wire (by simp [Chip.rule, faceWord])] at h
  obtain ⟨l, r, v, hv, rfl, rfl, ⟨a, rfl⟩, b, rfl⟩ := h
  exact ⟨a, b, v, hv, rfl, rfl⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman.Lanes
