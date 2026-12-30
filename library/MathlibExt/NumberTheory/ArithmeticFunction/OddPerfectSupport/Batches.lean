/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.Control

/-!
# Breaking the finite checks into batches

A list of states can be checked directly, split into two lists, or
replaced by the concatenation of the child lists. These transformations
allow the kernel to verify separate subtrees with independent fuel bounds.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.OddPerfectSupport

/-- No position in the list has a completion by a candidate. -/
def Excludes (o : Bool) (xs : List Position) : Prop :=
  ∀ x ∈ xs, ∀ N E, ¬Fits N E o x.1 x.2

/-- All children of positions in the batch, in order. -/
def expand (o : Bool) (xs : List Position) := xs.flatMap (children o)

/-- One initial position for a label, omitting the Euler prime for label zero. -/
def startAt (e : ℕ) : List Position := [(root e, 11)]

variable {o : Bool} {xs : List Position}

/-- Apply `closed_sound` to every root of a batch checked with fuel 64. -/
theorem Excludes.check (h : xs.all (closed o 64) = true) : Excludes o xs := by
  intro x hx N E
  exact closed_sound (List.all_eq_true.mp h x hx)

/-- If all children are excluded, so are their parents. -/
theorem Excludes.step (h : Excludes o (expand o xs)) : Excludes o xs := by
  intro x hx N E he
  obtain ⟨y, hy, hf⟩ := he.child
  exact h y (List.mem_flatMap.mpr ⟨x, hx, hy⟩) N E hf

/-- Exclude a batch by checking a prefix and the rest separately,
using `List.take_append_drop`. -/
theorem Excludes.split (n : ℕ) (hl : Excludes o (xs.take n)) (hr : Excludes o (xs.drop n)) :
    Excludes o xs := by
  intro x hx
  rw [← List.take_append_drop n xs, List.mem_append] at hx
  exact hx.elim (hl x) (hr x)

/-- A checked batch of initial labels rules out the corresponding candidates. -/
theorem initial_checks (es : List ℕ)
    (h : es.all (fun e => (startAt e).all (closed (e == 0) 64)) = true) :
    ∀ e ∈ es, Excludes (e == 0) (startAt e) := by
  intro e he
  exact Excludes.check (List.all_eq_true.mp h e he)

end MetaMathlibExt.OddPerfectSupport
