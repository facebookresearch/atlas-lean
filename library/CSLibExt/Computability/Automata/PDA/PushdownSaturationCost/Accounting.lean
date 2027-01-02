/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.PDA.PushdownSaturationCost.Agenda
-- Unfold only the public size functions `freshCount` and `slots`.
import all CSLibExt.Computability.Automata.PDA.PushdownSaturation
import Mathlib.Tactic.Ring

/-!
# Accounting for pushdown saturation

We count word operations on indexed tables, not reductions of Lean expressions. State and
symbol IDs, indices and counters fit in words. Input membership, sparse lookup or update,
array access, enumeration of one state, and manipulation of a list cell cost one each.
The state enumeration and input finals are shared. No table indexed by all possible edges,
state pairs, or symbols is initialized.

`account` uses fixed budgets. Each rule header or symbol cell gets 32 operations for packing
and seeding, or, in the original input to a split run, for counting, reversing and splitting.
The latter uses one forward length pass, reversal, and one emission pass, with a constant
number of fields per emitted rule. A removal gets 32 operations for popping, reading its
header and cell, testing and possibly inserting an edge or linking a waiter. A probe or wake
gets 32 for enumeration, up to two edge lookups, advancing and offering, including checking
and setting the seen mark and pushing. One further pass over added records is charged only
for restriction. The space budget reserves 16 words per input edge, header, cell or live
record, including sparse keys, marks and links, plus fixed scratch space. A ticket carries
its own queue and waiter links. The reversed word can reuse input-sized scratch storage.
-/

namespace Cslib.Automata.PushdownSaturation.Cost

open DenseNormalForm

/-- The output automaton, charged work and peak storage of a saturation run. -/
public structure RunResult (P Q Γ : Type) where
  /-- Input table with the resulting overlay and unchanged finals. -/
  out : StackAutomaton P Q Γ
  /-- Budget in indexed word operations. -/
  work : ℕ
  /-- High-water storage budget in words. -/
  peak : ℕ

variable {P Q Γ : Type}

/-- With `n` control plus auxiliary states and size parameter `d`, at most
`1024 (1 + n² d)` operations and `256 (1 + |A.edges| + n d)` words. -/
@[expose] public def Bounds [Fintype P] [Fintype Q] (A : StackAutomaton P Q Γ)
    (R : RunResult P Q Γ) (d : ℕ) : Prop :=
  let n := Fintype.card P + Fintype.card Q
  R.work ≤ 1024 * (1 + n ^ 2 * d) ∧ R.peak ≤ 256 * (1 + A.edges.card + n * d)

/-- Charge an agenda ledger for a given output, counting `m` input edges, `cells` rule
headers and letters across preprocessing and packing, and `copies` restriction visits. -/
@[expose] public def account {P' : Type} (out : StackAutomaton P Q Γ) (l : Ledger P' Q Γ)
    (m cells copies : ℕ) : RunResult P Q Γ :=
  ⟨out, 32 * (1 + cells + l.events + copies), 16 * (1 + m + cells + l.high)⟩

/-- The number of push symbols is at most twice the length after dense normalization. -/
public lemma letters_le (rs : List (Rule P Γ)) :
    letters rs ≤ 2 * (rs.length + freshCount rs) := by
  have h : freshCount rs = (rs.map slots).sum := by
    rw [List.sum_eq_foldl, List.foldl_map]
    rfl
  rw [h]
  clear h
  unfold letters
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hs : slots r = r.push.length - 2 := rfl
    omega

/-- A list of pushes of length at most two needs no fresh controls. -/
public lemma freshCount_eq_zero (rs : List (Rule P Γ)) (h : ∀ r ∈ rs, r.push.length ≤ 2) :
    freshCount rs = 0 := by
  unfold freshCount
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hs : slots r = 0 := Nat.sub_eq_zero_of_le (h r (by simp))
    rw [List.foldl_cons, hs, Nat.add_zero]
    exact ih fun a ha ↦ h a (List.mem_cons_of_mem _ ha)

/-- For size `d` and `n` original states, suppose `d = 0` or `n` is positive. If there are
at most `d + 2dn` ticket slots, at most `6d` cells and at most one copy per slot, the
agenda's event and peak estimates imply both resource bounds. -/
public lemma account_bounds [Fintype P] [Fintype Q] {P' : Type} (A out : StackAutomaton P Q Γ)
    (l : Ledger P' Q Γ) (d k cells copies : ℕ) (hn : d = 0 ∨ 0 < Fintype.card P + Fintype.card Q)
    (hk : k ≤ d + 2 * d * (Fintype.card P + Fintype.card Q)) (hc : cells ≤ 6 * d)
    (hx : copies ≤ k) (he : l.events ≤ k * (1 + 2 * (Fintype.card P + Fintype.card Q)))
    (hp : l.high ≤ 2 * k) : Bounds A (account out l A.edges.card cells copies) d := by
  let n := Fintype.card P + Fintype.card Q
  have hd : d ≤ n * d := by
    rcases hn with rfl | hn
    · simp
    · simpa using Nat.mul_le_mul_right d hn
  have hk' : k ≤ 3 * (n * d) := by
    change k ≤ d + 2 * d * n at hk
    rw [Nat.mul_assoc, Nat.mul_comm d n] at hk
    omega
  have hn' : n * d ≤ n ^ 2 * d := by
    rw [sq, Nat.mul_assoc]
    exact Nat.mul_le_mul_left n hd
  have hkn := Nat.mul_le_mul_right (1 + 2 * n) hk'
  have hev : l.events ≤ 3 * (n * d) + 6 * (n ^ 2 * d) := by
    refine (he.trans hkn).trans ?_
    exact le_of_eq (by ring)
  change 32 * (1 + cells + l.events + copies) ≤ 1024 * (1 + n ^ 2 * d) ∧
    16 * (1 + A.edges.card + cells + l.high) ≤ 256 * (1 + A.edges.card + n * d)
  constructor <;> omega

end Cslib.Automata.PushdownSaturation.Cost
