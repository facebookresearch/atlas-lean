/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Tiny pointers and dereference tables

Given a store of `n` slots and keys from a universe `U`, a key `k` asks a dereference table for
a slot with `Allocate(k)`, which fails or yields a bit string `p`, the tiny pointer;
`Dereference(k, p)` then gives the slot of `k`, and `Free(k, p)` gives it back. A key holds at
most one slot at a time, and `Dereference(k, p)` is a function of `k`, `p` and the randomness of
the table alone. The table guarantees that present keys get distinct slots as long as at most
`(1 - δ) n` keys hold slots at any time, where `1 - δ` is the load factor.

## Main definitions

* `Cslib.Algorithms.Lean.TinyPointer.DereferenceTable`: the operations of a dereference table.
* `Cslib.Algorithms.Lean.TinyPointer.Op`, `Cslib.Algorithms.Lean.TinyPointer.Config`,
  `Cslib.Algorithms.Lean.TinyPointer.DereferenceTable.step`,
  `Cslib.Algorithms.Lean.TinyPointer.DereferenceTable.run`: operation sequences and their runs.
* `Cslib.Algorithms.Lean.TinyPointer.userKeys`, `Cslib.Algorithms.Lean.TinyPointer.IsValidUse`:
  the users' promises under load factor `1 - δ`.
* `Cslib.Algorithms.Lean.TinyPointer.DereferenceTable.IsCorrect`: the guarantee of distinct slots.
* `Cslib.Algorithms.Lean.TinyPointer.DereferenceTable.IsFixedSize`,
  `Cslib.Algorithms.Lean.TinyPointer.DereferenceTable.HasExpectedSize`: fixed-size tiny pointers,
  and tiny pointers whose expected length is bounded.
* `Cslib.Algorithms.Lean.TinyPointer.DereferenceTable.HasFailureProbability`: a bound on the
  probability that an allocation fails.

## Implementation notes

* The random bits `r : R` are an argument of every operation, chosen once, when `create`
  starts the table. `dereference` takes neither the state nor the operation history, so its
  value depends only on `r`, the key and the tiny pointer.
* The users' operations form a list fixed in advance, independent of `r`, as for the source's
  oblivious adversary. A free names only the key: it releases the slot through the tiny pointer
  that the key holds. A failed allocation leaves the configuration unchanged, and the later free
  of that key is skipped, which is the source's convention that a failed allocation only removes
  the corresponding free.
* A table that fails every allocation meets `IsCorrect`, `IsFixedSize` and `HasExpectedSize`
  alone. These notions describe real dereference tables together with `HasFailureProbability`,
  which bounds the probability that an allocation fails. The stored values, the size of a slot
  and the space of the metadata are not modelled.
* Main's `Cslib.Algorithms.Lean.StableHashTable.loadFactor` is the ratio of stored keys to slots
  of an array table. A dereference table has no such array of keys, so its load factor `1 - δ`
  enters as the bound `(1 - δ) n` on the number of keys holding slots in `IsValidUse`.

## References

* M. A. Bender, A. Conway, M. Farach-Colton, W. Kuszmaul and G. Tagliavini, "Tiny Pointers",
  *Proceedings of the 2023 ACM-SIAM SODA* and *ACM Transactions on Algorithms* (2025) (not read;
  unverified); read as arXiv:2111.12800v1: Section 1 (PDF pp. 2–3) and Section 2, Preliminaries:
  operations, guarantees, failure probability and load factor (PDF pp. 6–7).
-/

public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.TinyPointer

open MeasureTheory
open scoped ENNReal

/-- **Dereference tables.** A dereference table for keys from `U`, over a store of `n` slots,
with random bits from `R` and states in `S`, consists of four operations: `create r` is the state
of a new table whose random bits are `r`; `allocate r s k` either fails (`none`) or returns a
tiny pointer `p`, a bit string, together with the next state; `free r s k p` is the next state
after the key `k` frees its tiny pointer `p`; and `dereference r k p` is the slot that the tiny
pointer `p` of `k` points to. By its type, `dereference r k p` depends only on `r`, `k` and `p`.
The guarantees are `DereferenceTable.IsCorrect`.

Source: the ATLAS roadmap page *Tiny pointers and dereference tables*; M. A. Bender, A. Conway,
M. Farach-Colton, W. Kuszmaul and G. Tagliavini, "Tiny Pointers", *Proceedings of the 2023
ACM-SIAM SODA* (not read; unverified); read as arXiv:2111.12800v1: Section 2, Preliminaries,
"Operations" (PDF pp. 6–7). -/
structure DereferenceTable (U R S : Type*) (n : ℕ) where
  /-- `create r` is the state of a new table whose random bits are `r`. -/
  create : R → S
  /-- `allocate r s k` either fails (`none`) or returns a tiny pointer for `k` and the next
  state. -/
  allocate : R → S → U → Option (List Bool × S)
  /-- `free r s k p` is the next state after the key `k` frees its tiny pointer `p`. -/
  free : R → S → U → List Bool → S
  /-- `dereference r k p` is the slot that the tiny pointer `p` of the key `k` points to. -/
  dereference : R → U → List Bool → Fin n

/-- **Operations of the users.** `allocate k` asks for a slot for the key `k`, and `free k`
releases the slot of `k` through the tiny pointer that `k` holds.

Source: the ATLAS roadmap page *Tiny pointers and dereference tables*; M. A. Bender et al., "Tiny
Pointers" (not read; unverified); read as arXiv:2111.12800v1: Section 2, Preliminaries,
"Operations" (PDF pp. 6–7). -/
inductive Op (U : Type*) where
  /-- Ask for a slot for the key `k`. -/
  | allocate (k : U)
  /-- Release the slot of the key `k`. -/
  | free (k : U)

/-- **Configurations.** A configuration consists of a state of the table and the tiny pointer of
each present key, `none` for a key that is not present.

Source: derived here, from the definition of dereference tables. -/
structure Config (U S : Type*) where
  /-- The state of the table. -/
  state : S
  /-- The tiny pointer of each key, `none` if the key is not present. -/
  pointer : U → Option (List Bool)

variable {U R S : Type*} {n : ℕ} [DecidableEq U]

/-- **The keys holding slots, for the users.** The keys that hold a slot after the operations
`ops` as the users count them: `allocate k` adds `k` and `free k` removes it, whether or not the
table failed an allocation.

Source: derived here, from the definition of dereference tables. -/
def userKeys (ops : List (Op U)) : Finset U :=
  ops.foldl (fun A o ↦ match o with
    | .allocate k => insert k A
    | .free k => A.erase k) ∅

/-- The users count no key before any operation. -/
theorem userKeys_nil : userKeys ([] : List (Op U)) = ∅ := by
  simp [userKeys]

/-- After `allocate k` the users count `k`, and after `free k` they no longer count it. -/
theorem userKeys_append (ops : List (Op U)) (k : U) :
    userKeys (ops ++ [.allocate k]) = insert k (userKeys ops) ∧
      userKeys (ops ++ [.free k]) = (userKeys ops).erase k := by
  simp [userKeys]

/-- **Valid use under load factor `1 - δ`.** A list `ops` of operations is a valid use of a
store of `n` slots under load factor `1 - δ` when every `allocate k` comes while `k` holds no
slot, every `free k` comes while `k` holds one, and after each operation at most `(1 - δ) n`
keys hold slots, all as counted by `userKeys`. The source takes `δ ∈ [0, 1]`; the definition
makes sense for every real `δ`.

Source: the ATLAS roadmap page *Tiny pointers and dereference tables*; M. A. Bender et al., "Tiny
Pointers" (not read; unverified); read as arXiv:2111.12800v1: Section 2, Preliminaries,
"Operations" and "Load factor" (PDF pp. 6–7). -/
def IsValidUse (δ : ℝ) (n : ℕ) (ops : List (Op U)) : Prop :=
  ∀ (i : ℕ) (hi : i < ops.length),
    (∀ k, ops[i] = .allocate k → k ∉ userKeys (ops.take i)) ∧
      (∀ k, ops[i] = .free k → k ∈ userKeys (ops.take i)) ∧
      ((userKeys (ops.take (i + 1))).card : ℝ) ≤ (1 - δ) * n

/-- Valid use, unfolded. -/
theorem isValidUse_iff (δ : ℝ) (n : ℕ) (ops : List (Op U)) :
    IsValidUse δ n ops ↔ ∀ (i : ℕ) (hi : i < ops.length),
      (∀ k, ops[i] = .allocate k → k ∉ userKeys (ops.take i)) ∧
        (∀ k, ops[i] = .free k → k ∈ userKeys (ops.take i)) ∧
        ((userKeys (ops.take (i + 1))).card : ℝ) ≤ (1 - δ) * n := Iff.rfl

namespace DereferenceTable

/-- **One operation.** The configuration after the operation `o` from the configuration `c`,
with random bits `r`. A successful `allocate k` makes `k` present with the returned tiny pointer,
and a failed one leaves `c` unchanged. A `free k` of a present key frees its tiny pointer and
makes it absent; a `free k` of an absent key leaves `c` unchanged, and in a valid use it comes
only after a failed allocation of `k`.

Source: derived here, from the definition of dereference tables and the source's convention
for failed allocations; M. A. Bender et al., "Tiny Pointers" (not read; unverified); read as
arXiv:2111.12800v1: Section 2, Preliminaries, "Failure probability" (PDF p. 7). -/
def step (T : DereferenceTable U R S n) (r : R) (c : Config U S) : Op U → Config U S
  | .allocate k =>
    match T.allocate r c.state k with
    | none => c
    | some (p, s) => ⟨s, Function.update c.pointer k (some p)⟩
  | .free k =>
    match c.pointer k with
    | none => c
    | some p => ⟨T.free r c.state k p, Function.update c.pointer k none⟩

/-- An allocation: a failure leaves the configuration unchanged, and a success makes the key
present with the returned tiny pointer. -/
theorem step_allocate (T : DereferenceTable U R S n) (r : R) (c : Config U S) (k : U) :
    T.step r c (.allocate k) = (T.allocate r c.state k).elim c
      fun ps ↦ ⟨ps.2, Function.update c.pointer k (some ps.1)⟩ := by
  rcases h : T.allocate r c.state k with _ | ⟨p, s⟩ <;> simp [step, h]

/-- A free: freeing an absent key leaves the configuration unchanged, and freeing a present key
frees its tiny pointer and makes the key absent. -/
theorem step_free (T : DereferenceTable U R S n) (r : R) (c : Config U S) (k : U) :
    T.step r c (.free k) = (c.pointer k).elim c
      fun p ↦ ⟨T.free r c.state k p, Function.update c.pointer k none⟩ := by
  rcases h : c.pointer k with _ | p <;> simp [step, h]

/-- **Runs.** The configuration after the operations `ops` on a new table with random bits `r`,
in which no key is present.

Source: derived here, from the definition of dereference tables. -/
def run (T : DereferenceTable U R S n) (r : R) (ops : List (Op U)) : Config U S :=
  ops.foldl (T.step r) ⟨T.create r, fun _ ↦ none⟩

/-- A run without operations ends in the new table, with no key present. -/
theorem run_nil (T : DereferenceTable U R S n) (r : R) :
    T.run r [] = ⟨T.create r, fun _ ↦ none⟩ := by
  simp [run]

/-- A run ending with the operation `o` takes one step from the run without it. -/
theorem run_append_singleton (T : DereferenceTable U R S n) (r : R) (ops : List (Op U))
    (o : Op U) : T.run r (ops ++ [o]) = T.step r (T.run r ops) o := by
  simp [run]

/-- **Correct dereference tables under load factor `1 - δ`.** For all random bits `r` and every
valid use `ops` under load factor `1 - δ`, two distinct keys that are present after `ops`,
holding the tiny pointers `p₁` and `p₂`, dereference to distinct slots.

Source: the ATLAS roadmap page *Tiny pointers and dereference tables*; M. A. Bender et al., "Tiny
Pointers" (not read; unverified); read as arXiv:2111.12800v1: Section 2, Preliminaries,
"Guarantees" and "Load factor" (PDF pp. 6–7). -/
def IsCorrect (T : DereferenceTable U R S n) (δ : ℝ) : Prop :=
  ∀ (r : R) (ops : List (Op U)), IsValidUse δ n ops →
    ∀ (k₁ k₂ : U) (p₁ p₂ : List Bool), k₁ ≠ k₂ →
      (T.run r ops).pointer k₁ = some p₁ → (T.run r ops).pointer k₂ = some p₂ →
      T.dereference r k₁ p₁ ≠ T.dereference r k₂ p₂

/-- Correctness, unfolded. -/
theorem isCorrect_iff (T : DereferenceTable U R S n) (δ : ℝ) :
    T.IsCorrect δ ↔ ∀ (r : R) (ops : List (Op U)), IsValidUse δ n ops →
      ∀ (k₁ k₂ : U) (p₁ p₂ : List Bool), k₁ ≠ k₂ →
        (T.run r ops).pointer k₁ = some p₁ → (T.run r ops).pointer k₂ = some p₂ →
        T.dereference r k₁ p₁ ≠ T.dereference r k₂ p₂ := Iff.rfl

/-- **Fixed-size tiny pointers.** Every tiny pointer that `T` returns to an allocation ending a
valid use under load factor `1 - δ` has length `s`.

Source: the ATLAS roadmap page *Tiny pointers and dereference tables*; M. A. Bender et al., "Tiny
Pointers" (not read; unverified); read as arXiv:2111.12800v1: abstract and Section 1
(PDF pp. 1–3). -/
def IsFixedSize (T : DereferenceTable U R S n) (δ : ℝ) (s : ℕ) : Prop :=
  ∀ (r : R) (ops : List (Op U)) (k : U), IsValidUse δ n (ops ++ [.allocate k]) →
    ∀ (p : List Bool) (st : S), T.allocate r (T.run r ops).state k = some (p, st) →
      p.length = s

/-- Fixed-size tiny pointers, unfolded. -/
theorem isFixedSize_iff (T : DereferenceTable U R S n) (δ : ℝ) (s : ℕ) :
    T.IsFixedSize δ s ↔ ∀ (r : R) (ops : List (Op U)) (k : U),
      IsValidUse δ n (ops ++ [.allocate k]) →
      ∀ (p : List Bool) (st : S), T.allocate r (T.run r ops).state k = some (p, st) →
        p.length = s := Iff.rfl

/-- **Length of a returned tiny pointer.** The length of the tiny pointer that `allocate k`
returns after the run of `ops` with random bits `r`, and `0` if the allocation fails.

Source: derived here; a failed allocation counts as length `0`, as in M. A. Bender et al., "Tiny
Pointers" (not read; unverified); read as arXiv:2111.12800v1: the proof of Proposition 2
(PDF p. 15). -/
def pointerLength (T : DereferenceTable U R S n) (r : R) (ops : List (Op U)) (k : U) : ℕ :=
  match T.allocate r (T.run r ops).state k with
  | none => 0
  | some (p, _) => p.length

/-- The length of the returned tiny pointer, `0` for a failed allocation. -/
theorem pointerLength_eq (T : DereferenceTable U R S n) (r : R) (ops : List (Op U)) (k : U) :
    T.pointerLength r ops k = (T.allocate r (T.run r ops).state k).elim 0 fun ps ↦ ps.1.length := by
  rcases h : T.allocate r (T.run r ops).state k with _ | ⟨p, s⟩ <;> simp [pointerLength, h]

/-- **Tiny pointers of bounded expected size.** The measure `μ` is a probability measure, and with
the random bits drawn from `μ`, for every valid use under load factor `1 - δ` that ends with an
allocation of a key `k`, the expected length of the tiny pointer that this allocation returns, a
failed allocation counting as length `0`, is at most `s`. This is the constraint on variable-size
tiny pointers. For each such use the length must also be an almost everywhere measurable function
of the random bits. Otherwise `∫⁻`, which is a lower integral, can be `0` even if `μ` is the Dirac
measure at random bits for which the length is `1`.

Source: the ATLAS roadmap page *Tiny pointers and dereference tables*; M. A. Bender et al., "Tiny
Pointers" (not read; unverified); read as arXiv:2111.12800v1: abstract and Section 1
(PDF pp. 1–3). -/
def HasExpectedSize [MeasurableSpace R] (T : DereferenceTable U R S n) (μ : Measure R) (δ : ℝ)
    (s : ℝ≥0∞) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ (ops : List (Op U)) (k : U), IsValidUse δ n (ops ++ [.allocate k]) →
    AEMeasurable (fun r ↦ (T.pointerLength r ops k : ℝ≥0∞)) μ ∧
      ∫⁻ r, (T.pointerLength r ops k : ℝ≥0∞) ∂μ ≤ s

/-- Bounded expected size, unfolded. -/
theorem hasExpectedSize_iff [MeasurableSpace R] (T : DereferenceTable U R S n) (μ : Measure R)
    (δ : ℝ) (s : ℝ≥0∞) :
    T.HasExpectedSize μ δ s ↔ IsProbabilityMeasure μ ∧ ∀ (ops : List (Op U)) (k : U),
      IsValidUse δ n (ops ++ [.allocate k]) →
      AEMeasurable (fun r ↦ (T.pointerLength r ops k : ℝ≥0∞)) μ ∧
        ∫⁻ r, (T.pointerLength r ops k : ℝ≥0∞) ∂μ ≤ s := Iff.rfl

/-- **Failure probability.** The measure `μ` is a probability measure, and with the random bits
drawn from `μ`, every allocation that ends a valid use under load factor `1 - δ` fails with
probability at most `ε`.

Source: the ATLAS roadmap page *Tiny pointers and dereference tables*, its clause on failed
allocations; M. A. Bender et al., "Tiny Pointers" (not read; unverified); read as
arXiv:2111.12800v1: Section 2, Preliminaries, "Failure probability" (PDF p. 7). -/
def HasFailureProbability [MeasurableSpace R] (T : DereferenceTable U R S n) (μ : Measure R)
    (δ : ℝ) (ε : ℝ≥0∞) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ (ops : List (Op U)) (k : U), IsValidUse δ n (ops ++ [.allocate k]) →
    μ {r | T.allocate r (T.run r ops).state k = none} ≤ ε

/-- Failure probability, unfolded. -/
theorem hasFailureProbability_iff [MeasurableSpace R] (T : DereferenceTable U R S n)
    (μ : Measure R) (δ : ℝ) (ε : ℝ≥0∞) :
    T.HasFailureProbability μ δ ε ↔ IsProbabilityMeasure μ ∧ ∀ (ops : List (Op U)) (k : U),
      IsValidUse δ n (ops ++ [.allocate k]) →
      μ {r | T.allocate r (T.run r ops).state k = none} ≤ ε := Iff.rfl

end DereferenceTable

end Cslib.Algorithms.Lean.TinyPointer
