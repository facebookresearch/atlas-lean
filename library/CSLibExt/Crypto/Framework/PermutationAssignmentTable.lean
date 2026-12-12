/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.LazySampling

/-!
# Partial assignment tables

Construct a table from a finite set of inputs with decidable equality and one output for each
input in that set. Compute its consistency set and characterize injectivity on the recorded inputs
without inspecting the table representation.
-/

public section

namespace Cslib.Crypto.Framework.LazySampling

/-- **Table of a finite assignment.** With decidable equality on inputs, record `outputs a` at
exactly the inputs `a` in `inputs`. Every input outside `inputs` is unrecorded. -/
def Table.ofFinset {X Y : Type*} [DecidableEq X] (inputs : Finset X) (outputs : inputs → Y) :
    Table X Y := fun x => if h : x ∈ inputs then some (outputs ⟨x, h⟩) else none

open scoped Classical in
/-- **Extensions of a finite assignment in a family.** Given decidable equality on inputs and a
finite family of functions represented by `ev`, the members consistent with the table constructed
from `inputs` and `outputs` are exactly those that take each prescribed value at its input. -/
theorem consistentSet_ofFinset {X Y Ω : Type*} [DecidableEq X] [Fintype Ω]
    (ev : Ω → X → Y) (inputs : Finset X) (outputs : inputs → Y) :
    consistentSet ev (Table.ofFinset inputs outputs) =
      Finset.univ.filter (fun ω => ∀ a : inputs, ev ω a = outputs a) := by
  ext ω
  simp only [mem_consistentSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h a
    exact h a (outputs a) (by simp [Table.ofFinset, a.property])
  · intro h x y hxy
    by_cases hx : x ∈ inputs
    · simp only [Table.ofFinset, dite_eq_left hx, Option.some.injEq] at hxy
      exact (h ⟨x, hx⟩).trans hxy
    · simp [Table.ofFinset, hx] at hxy

/-- **Injectivity on the recorded inputs of a finite assignment.** With decidable equality on
inputs, the table constructed from `inputs` and `outputs` is injective on its recorded inputs
if and only if the prescribed outputs are pairwise distinct, that is, `outputs` is injective. -/
theorem Table.injOn_ofFinset_iff {X Y : Type*} [DecidableEq X] (inputs : Finset X)
    (outputs : inputs → Y) :
    Set.InjOn (Table.ofFinset inputs outputs) {x | (Table.ofFinset inputs outputs x).isSome} ↔
      Function.Injective outputs := by
  have hdom (x : X) : (Table.ofFinset inputs outputs x).isSome ↔ x ∈ inputs := by
    by_cases hx : x ∈ inputs <;> simp [Table.ofFinset, hx]
  constructor
  · intro h a b hab
    apply Subtype.ext
    refine h ((hdom a).2 a.property) ((hdom b).2 b.property) ?_
    simpa [Table.ofFinset, a.property, b.property] using hab
  · intro h a ha b hb hab
    have ha' := (hdom a).1 ha
    have hb' := (hdom b).1 hb
    have heq : outputs ⟨a, ha'⟩ = outputs ⟨b, hb'⟩ := by
      simpa [Table.ofFinset, ha', hb'] using hab
    exact congrArg Subtype.val (h heq)

end Cslib.Crypto.Framework.LazySampling
