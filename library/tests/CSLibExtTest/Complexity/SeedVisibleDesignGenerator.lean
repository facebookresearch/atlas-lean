/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.SeedVisibleDesignGenerator
import Mathlib.Tactic

/-! # A uniform output that is predictable from the public seed

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §7.8, Problem 7.5(2), p. 271. The tiny generators, overlap tables and
separating test below check the strong finite formulation; these examples are supplied here.
-/

open SeedVisibleDesignGenerator Finset

private def full : Block 1 1 where
  coords := univ
  order := { toFun i := ⟨i, mem_univ _⟩, invFun := Subtype.val, left_inv _ := rfl,
             right_inv _ := rfl }
private def project (y : Fin 1 → Bool) := y 0
private def visible (x : Fin 1 → Bool) (w : List Bool) := w == [x 0]

-- All output-only tests have zero gap: on each seed the output is exactly that one-bit word.
example (T : List Bool → Bool) (x : Fin 1 → Bool) :
    T (output project [full] x) = T (List.ofFn x) := by simp [output, full, project, List.ofFn_succ]

-- But a test comparing the two arguments accepts all generated pairs and only half of the
-- independent ideal pairs, despite the seed marginal being uniform in both experiments.
example : (∀ x, visible x (output project [full] x) = true) ∧
    #{p : (Fin 1 → Bool) × (Fin 1 → Bool) | visible p.1 (List.ofFn p.2) = true} = 2 := by decide

private def single (j : Fin 2) : Block 2 1 where
  coords := {j}
  order := { toFun _ := ⟨j, by simp⟩, invFun _ := 0,
             left_inv i := Subsingleton.elim .., right_inv a :=
               Subtype.ext (Finset.mem_singleton.mp a.prop).symm }

-- Keep the exterior bit true; the pivot bit must still come from y. A disjoint predecessor
-- uses one constant leaf and zero tests; a coincident predecessor uses two leaves and one read.
example (y : Fin 1 → Bool) : let S := single 1
    let z : {j // j ∉ S.coords} → Bool := fun _ => true
    ((predecessor project S z (single 0)).read (splice S z y) = (true, 0)) ∧
      ((predecessor project S z S).read (splice S z y) = (y 0, 1)) := by
  dsimp only
  rw [(predecessor_spec ..).2, (predecessor_spec ..).2]
  revert y
  decide

-- On the separating test the wired seed, not a stored label, determines the answer.
example : ∀ (t : Bool) (y : Fin 1 → Bool),
    predict visible full (fun _ => false) [] t [] true y = y 0 := by decide
