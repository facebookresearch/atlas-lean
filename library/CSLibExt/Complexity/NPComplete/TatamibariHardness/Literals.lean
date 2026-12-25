/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TatamibariHardness.Bars

/-!
# Literal contacts for Tatamibari gates

The one-, two- and three-literal rows below have a through tile between successive
literals. For construction, keep the initial phase until the first true literal.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block

open Slots

/-- A single row of the indicated shapes. -/
def line (l : List Shape) : Block := ⟨1, l.length, fun _ j => l.getD j .blank⟩

private def accepts (l : List Shape) (u v : Contacts) (ts : List Stamp) : Prop :=
  (∀ j < l.length, (ts.getD j .blank).shape = l.getD j .blank ∧
    (ts.getD j .blank).top = u.getD j none ∧ (ts.getD j .blank).bottom = v.getD j none ∧
    (j + 1 < l.length → (ts.getD j .blank).right = (ts.getD (j + 1) .blank).left)) ∧
    (ts.getD 0 .blank).left = .closed ∧ (ts.getD (l.length - 1) .blank).right = .closed

private instance instDecidableAccepts (l : List Shape) (u v : Contacts) (ts : List Stamp) :
    Decidable (accepts l u v ts) := by unfold accepts; infer_instance

private theorem fill_line {l : List Shape} {u v : Contacts} (ts : List Stamp)
    (h : accepts l u v ts) : Nonempty ((line l).Fill u v) :=
  ⟨{
    tile := fun _ j => ts.getD j .blank
    shape := fun _ _ j hj => (h.1 j hj).1
    horizontal := fun _ _ j hj => (h.1 j (Nat.lt_of_succ_lt hj)).2.2.2 hj
    vertical := by simp [line]
    west := fun _ _ _ => h.2.1
    east := fun _ _ _ => h.2.2
    top := fun j hj => (h.1 j hj).2.1
    bottom := fun j hj => (h.1 j hj).2.2.1
  }⟩

variable {s : Slots} {r x : ℕ} {l : List Shape}

private theorem at_col (h : (line l).Matches s r x) (j : ℕ) (hj : j < l.length)
    (y : ℕ) (hy : y < 18) : s.Hits (r + y) (x + 26 * j) (l[j].gaps y) := by
  simpa only [line, List.getD_eq_getElem _ _ hj, Nat.mul_zero, Nat.add_zero] using
    h 0 (by exact Nat.zero_lt_one) j hj y hy

private theorem read_literal (h : (line l).Matches s r x) (j : ℕ) (hj : j < l.length)
    (p n : Bool) (e : l[j] = .literal p n) :
    ∃ b, s.Literal (r + 8) (x + 26 * j) p b ∧
      (n → s.Signal r (x + 26 * j + 12) b) ∧
      (n = false → s.Signal (r + 17) (x + 26 * j + 12) (!b)) := by
  have hit := at_col h j hj
  rw [e] at hit
  have mid : s.Hits (r + 8) (x + 26 * j) (literalGaps p) := by
    simpa [Shape.gaps] using hit 8 (by decide)
  cases n
  · have south (k : ℕ) (hk : k < 9) : s.Hits (r + 9 + k) (x + 26 * j) legGaps := by
      simpa [Shape.gaps, Nat.add_assoc, show 9 + k ≠ 8 by omega,
        show 8 < 9 + k by omega] using hit (9 + k) (by omega)
    obtain ⟨b, hb, hb'⟩ := south_literal south
    refine ⟨b, literal_of_hits (a := r + 7) (b := r + 9) (Or.inl rfl) (Or.inr rfl)
      mid ?_ ?_, by simp, fun _ => hb'⟩
    · simpa [Shape.gaps] using hit 7 (by decide)
    · cases b <;> exact hb
  · have north (k : ℕ) (hk : k < 8) : s.Hits (r + k) (x + 26 * j) legGaps := by
      simpa [Shape.gaps, hk, show k ≠ 8 by omega] using hit k (by omega)
    obtain ⟨b, hb, hb'⟩ := vertical_wire north
    refine ⟨b, literal_of_hits (a := r + 9) (b := r + 7) (Or.inr rfl) (Or.inl rfl)
      mid ?_ ?_, fun _ => hb, by simp⟩
    · simpa [Shape.gaps] using hit 9 (by decide)
    · cases b <;> exact hb'

private theorem read_none {u : Contacts} {flip : Bool}
    (h : Reads s r (x + 26) flip u) : Reads s r x flip (none :: u) := by
  intro j hj b hb
  cases j with
  | zero => simp at hb
  | succ j =>
    simp only [List.getElem_cons_succ] at hb
    rw [show x + 26 * (j + 1) = x + 26 + 26 * j by omega]
    exact h j (by simpa using hj) b hb

private theorem read_some {u : Contacts} {flip b : Bool}
    (hs : s.Signal r (x + 12) (b ^^ flip))
    (h : Reads s r (x + 26) flip u) : Reads s r x flip (some b :: u) := by
  rintro (_ | j) hj a hb
  · have : b = a := Option.some.inj hb
    exact this ▸ hs
  · rw [show x + 26 * (j + 1) = x + 26 + 26 * j by omega]
    exact h j (by simpa using hj) _ hb

private theorem empty_read {flip : Bool} : Reads s r x flip [] := by simp [Reads]

/-- A cap on either side of a single literal. The port is on top when `n` is true. -/
def pin (p n : Bool) : Block := line [.start, .literal p n, .finish]

/-- A one-literal clause fixes its only contact to its polarity. -/
theorem pin_realizes (p n : Bool) :
    (pin p n).Realizes (fun u v => u = [none, if n then some p else none, none] ∧
      v = [none, if n then none else some p, none]) where
  positive := Nat.zero_lt_one
  lengths := by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  sound := by
    intro s r x h
    unfold pin at h
    obtain ⟨a, ha, ht, hb⟩ := read_literal h 1 (by simp) p n rfl
    obtain ⟨b, he⟩ := Slots.clause_satisfied (at_col h 0 (by simp) 8 (by simp))
      (.literal ha (.cap (at_col h 2 (by simp) 8 (by simp))))
    have eq : a = p := by
      simp only [List.mem_singleton, Prod.mk.injEq] at he
      exact he.2.symm.trans he.1
    subst a
    refine ⟨_, _, ⟨rfl, rfl⟩, read_none ?_, read_none ?_⟩
    · cases n
      · exact read_none (read_none empty_read)
      · exact read_some (by simpa using ht rfl) (read_none empty_read)
    · cases n
      · exact read_some (by simpa [pin, line] using hb rfl) (read_none empty_read)
      · exact read_none (read_none empty_read)
  complete := by
    rintro _ _ ⟨rfl, rfl⟩
    unfold pin
    apply fill_line [.start, .drop p n, .finish]
    cases p <;> cases n <;> decide

/-- Two positive literals with opposite input sides, the first on top when `n` is true. -/
def eitherRow (n : Bool) : Block :=
  line [.start, .literal true n, .through, .literal true (!n), .finish]

/-- At least one of the two positive contacts must be true, and this suffices for
a filling, whichever contact is on top. -/
theorem either_realizes (n : Bool) : (eitherRow n).Realizes (fun u v =>
    ∃ a b : Bool, (a ∨ b) ∧
      u = [none, if n then some a else none, none, if n then none else some b, none] ∧
      v = [none, if n then none else some a, none, if n then some b else none, none]) where
  positive := Nat.zero_lt_one
  lengths := by rintro _ _ ⟨a, b, _, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  sound := by
    intro s r x h
    unfold eitherRow at h
    obtain ⟨a, ha, ta, ba⟩ := read_literal h 1 (by simp) true n rfl
    obtain ⟨b, hb, tb, bb⟩ := read_literal h 3 (by simp) true (!n) rfl
    have sat := Slots.clause_satisfied (at_col h 0 (by simp) 8 (by simp))
      (.literal ha (.through (at_col h 2 (by simp) 8 (by simp))
        (.literal hb (.cap (at_col h 4 (by simp) 8 (by simp))))))
    have he : a ∨ b := by
      obtain ⟨z, hz⟩ := sat
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hz
      rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    refine ⟨_, _, ⟨a, b, he, rfl, rfl⟩, read_none ?_, read_none ?_⟩
    · cases n
      · exact read_none (read_none (read_some (by simpa using tb rfl) (read_none empty_read)))
      · exact read_some (by simpa using ta rfl) (read_none (read_none (read_none empty_read)))
    · cases n
      · exact read_some (by simpa [eitherRow, line] using ba rfl)
          (read_none (read_none (read_none empty_read)))
      · exact read_none (read_none
          (read_some (by simpa [eitherRow, line] using bb rfl) (read_none empty_read)))
  complete := by
    rintro _ _ ⟨a, b, ha | hb, rfl, rfl⟩
    · subst a
      unfold eitherRow
      apply fill_line [.start, .drop true n, .through false,
        .literal true (!n) b false, .finish]
      cases n <;> cases b <;> decide
    · subst b
      unfold eitherRow
      apply fill_line [.start, .literal true n a true, .through true,
        .drop true (!n), .finish]
      cases n <;> cases a <;> decide

/-- Three negative literals, with the outer two connected upward and the middle
one connected downward. -/
def negativeRow : Block :=
  line [.start, .literal false true, .through, .literal false false, .through,
    .literal false true, .finish]

/-- The row of three negative literals realizes the relation requiring at least one
false signal, with the two outer contacts above and the middle contact below. -/
theorem negative_realizes : negativeRow.Realizes (fun u v =>
    ∃ a z b : Bool, (a = false ∨ z = false ∨ b = false) ∧
      u = [none, some a, none, none, none, some b, none] ∧
      v = [none, none, none, some z, none, none, none]) where
  positive := Nat.zero_lt_one
  lengths := by rintro _ _ ⟨a, z, b, _, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  sound := by
    intro s r x h
    unfold negativeRow at h
    obtain ⟨a, ha, ta, _⟩ := read_literal h 1 (by decide) false true rfl
    obtain ⟨z, hz, _, bz⟩ := read_literal h 3 (by decide) false false rfl
    obtain ⟨b, hb, tb, _⟩ := read_literal h 5 (by decide) false true rfl
    have sat := Slots.clause_satisfied (at_col h 0 (by decide) 8 (by decide))
      (.literal ha (.through (at_col h 2 (by decide) 8 (by decide))
        (.literal hz (.through (at_col h 4 (by decide) 8 (by decide))
          (.literal hb (.cap (at_col h 6 (by decide) 8 (by decide))))))))
    have he : a = false ∨ z = false ∨ b = false := by
      obtain ⟨c, hc⟩ := sat
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hc
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    refine ⟨_, _, ⟨a, z, b, he, rfl, rfl⟩, read_none ?_, read_none ?_⟩
    · exact read_some (by simpa using ta rfl) (read_none (read_none (read_none
        (read_some (by simpa using tb rfl) (read_none empty_read)))))
    · exact read_none (read_none (read_some (by simpa [negativeRow, line] using bz rfl)
        (read_none (read_none (read_none empty_read)))))
  complete := by
    rintro _ _ ⟨a, z, b, ha | hz | hb, rfl, rfl⟩
    · subst a
      unfold negativeRow
      apply fill_line [.start, .drop false true, .through false,
        .literal false false z false, .through false, .literal false true b false, .finish]
      cases z <;> cases b <;> decide
    · subst z
      unfold negativeRow
      apply fill_line [.start, .literal false true a true, .through true,
        .drop false false, .through false, .literal false true b false, .finish]
      cases a <;> cases b <;> decide
    · subst b
      unfold negativeRow
      apply fill_line [.start, .literal false true a true, .through true,
        .literal false false z true, .through true, .drop false true, .finish]
      cases a <;> cases z <;> decide

end MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block
