/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.AbstractInterpretationReducedProduct
import Mathlib.Data.Set.Lattice.Image

/-!
# Tests for the reduced product of abstract domains

The concrete properties are the sets of natural numbers. One abstract domain records the parities
of the elements of a set and the other records which of its elements are zero, each as a set of
booleans: the abstraction is the image under the parity map or the zero test, and the
concretization is the preimage, which form a Galois connection.

* The pair saying that every element is odd and that every element is zero concretizes to the
  empty set, so its optimal reduction is the pair of empty sets.
* That pair is not in the reduced product, while the pair of empty sets is.
* The same holds for the family of the two domains indexed by `Bool`.
-/

namespace CSLibExtTest.Languages.AbstractInterpretationReducedProduct

open Cslib.AbstractInterpretation

-- The parity of a natural number, `true` for an even number.
private def parity (n : ℕ) : Bool := decide (n % 2 = 0)

-- The zero test of a natural number.
private def isZero (n : ℕ) : Bool := decide (n = 0)

-- The pair "every element is odd" and "every element is zero".
private def oddZero : Set Bool × Set Bool := ({false}, {true})

private theorem prodConcretization_oddZero :
    prodConcretization (Set.preimage parity) (Set.preimage isZero) oddZero = ∅ := by
  ext n
  simp only [prodConcretization, oddZero, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_singleton_iff, parity, isZero, decide_eq_false_iff_not, decide_eq_true_eq,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro h rfl
  exact h rfl

/-- The optimal reduction of "odd and zero" is the pair of empty sets. -/
example : optimalReduction (Set.preimage parity) (Set.preimage isZero) oddZero = (∅, ∅) := by
  rw [optimalReduction_eq Set.image_preimage Set.image_preimage, prodConcretization_oddZero]
  simp [prodAbstraction]

/-- "Odd and zero" is not in the reduced product. -/
example : oddZero ∉ reducedProduct (Set.preimage parity) (Set.preimage isZero) := by
  rw [reducedProduct_eq_setOf_fixed Set.image_preimage Set.image_preimage, Set.mem_ofPred_eq,
    optimalReduction_eq Set.image_preimage Set.image_preimage, prodConcretization_oddZero]
  simp [prodAbstraction, oddZero]

/-- The pair of empty sets is in the reduced product. -/
example : ((∅, ∅) : Set Bool × Set Bool) ∈
    reducedProduct (Set.preimage parity) (Set.preimage isZero) := by
  refine ⟨oddZero, ?_⟩
  rw [optimalReduction_eq Set.image_preimage Set.image_preimage, prodConcretization_oddZero]
  simp [prodAbstraction]

-- The two domains as a family indexed by `Bool`: `true` for the parity, `false` for the zero test.
private def test (i : Bool) : ℕ → Bool := if i then parity else isZero

-- "Every element is odd" in the first domain and "every element is zero" in the second.
private def oddZeroFamily (i : Bool) : Set Bool := if i then {false} else {true}

private theorem piConcretization_oddZeroFamily :
    piConcretization (fun i => Set.preimage (test i)) oddZeroFamily = ∅ := by
  ext n
  rw [piConcretization, Set.iInf_eq_iInter, Set.mem_iInter]
  simp only [Set.mem_empty_iff_false, iff_false, not_forall]
  by_cases hn : n = 0
  · exact ⟨true, by simp [test, oddZeroFamily, parity, hn]⟩
  · exact ⟨false, by simp [test, oddZeroFamily, isZero, hn]⟩

/-- The optimal reduction of the family is the family of empty sets, and the family is not in
the reduced product. -/
example : (piOptimalReduction (fun i => Set.preimage (test i)) oddZeroFamily = fun _ => ∅) ∧
    oddZeroFamily ∉ piReducedProduct (fun i => Set.preimage (test i)) := by
  have h : piOptimalReduction (fun i => Set.preimage (test i)) oddZeroFamily = fun _ => ∅ := by
    rw [piOptimalReduction_eq (α := fun i => Set.image (test i)) (fun _ => Set.image_preimage),
      piConcretization_oddZeroFamily]
    funext i
    simp [piAbstraction]
  refine ⟨h, ?_⟩
  rw [piReducedProduct_eq_setOf_fixed (α := fun i => Set.image (test i))
    (fun _ => Set.image_preimage), Set.mem_ofPred_eq, h]
  intro hfix
  have := congrFun hfix true
  simp [oddZeroFamily] at this

end CSLibExtTest.Languages.AbstractInterpretationReducedProduct
