/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Parallel.PRAMRouting

/-!
# An EREW interface for sorting PRAM requests

A sorter supplies one program for all inputs. The shared array contains keys tagged with
their input positions. Registers start empty and workspace may contain anything, so two
invocations can use the same workspace without a clearing pass.
-/

@[expose] public section

namespace Cslib.Parallel.PRAM

namespace Sorting

/-- A key paired with its original slot. This distinguishes even duplicate keys. -/
abbrev Entry (p : ℕ) := (ℕ ×ₗ Fin p) ×ₗ Fin p

/-- One record register and one natural-number register per processor. -/
structure Reg (p : ℕ) where
  item : Option (Entry p) := none
  count : ℕ := 0

/-- Array slots and workspace slots are separate. -/
abbrev Cell (p w : ℕ) := Fin p ⊕ Fin w

/-- A processor reads at most one cell using its old registers. From its own registers
and that response alone it computes new registers and at most one store. -/
structure Round (p w : ℕ) where
  read : Fin p → Reg p → Option (Cell p w)
  update : Fin p → Reg p → Option (Entry p) → Reg p
  store : Fin p → Reg p → Option (Cell p w × Entry p)

variable {p w : ℕ}

/-- A single simultaneous transition. Defined read and store addresses must each be
exclusive and no store may hit a read. A store uses the updated local registers.
Unwritten cells retain their old contents. -/
def Step (r : Round p w) (reg : Fin p → Reg p) (mem : Cell p w → Option (Entry p))
    (next : Fin p → Reg p) (out : Cell p w → Option (Entry p)) : Prop :=
  let rd i := r.read i (reg i)
  let wr i := r.store i (next i)
  (∀ i j a, rd i = some a → rd j = some a → i = j) ∧
  (∀ i j a u v, wr i = some (a, u) → wr j = some (a, v) → i = j) ∧
  (∀ i j a v, rd i = some a → wr j ≠ some (a, v)) ∧
  (∀ i, next i = r.update i (reg i) ((rd i).bind mem)) ∧
  (∀ i a v, wr i = some (a, v) → out a = some v) ∧
  (∀ a, (∀ i v, wr i ≠ some (a, v)) → out a = mem a)

/-- A trace of exclusive transitions in program order, with explicit register and
memory states at both ends. -/
inductive Trace : List (Round p w) → (Fin p → Reg p) → (Cell p w → Option (Entry p)) →
    (Fin p → Reg p) → (Cell p w → Option (Entry p)) → Prop where
  | nil {reg mem} : Trace [] reg mem reg mem
  | cons {r rs reg mem next mid final out} (h : Step r reg mem next mid)
      (rest : Trace rs next mid final out) : Trace (r :: rs) reg mem final out

/-- Materialize the array of keys with input slots in the given order, alongside
the separate workspace. -/
def array (key : Fin p → ℕ ×ₗ Fin p) (σ : Equiv.Perm (Fin p))
    (work : Fin w → Option (Entry p)) : Cell p w → Option (Entry p) :=
  Sum.elim (fun i => some (toLex (key (σ i), σ i))) work

end Sorting

open Sorting

/-- A fixed `p`-processor EREW sorting program of at most `Tsort` rounds with a
separately specified workspace. On every key array and initial workspace it must
materialize a permutation of the original entries in lexicographic key order. -/
structure KeySorter (p Tsort : ℕ) where
  workspace : ℕ
  program : List (Round p workspace)
  time : program.length ≤ Tsort
  order : (Fin p → ℕ ×ₗ Fin p) → Equiv.Perm (Fin p)
  sorted : ∀ key, Monotone (key ∘ order key)
  trace : ∀ key work, ∃ final work',
    Trace program (fun _ => {}) (array key (Equiv.refl _) work)
      final (array key (order key) work')

end Cslib.Parallel.PRAM
