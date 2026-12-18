/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BottleneckTravelingSalesmanMemNP

/-!
# BOTTLENECK TRAVELING SALESMAN NP membership tests

The tests decide a yes-instance and a well-formed instance with no tour within the bound, and they
extract the verifier that NP membership provides: it accepts some short certificate on the
yes-instance and rejects every short certificate on the no-instance.

The two instance proofs follow the yes-instance example and `longTriangle_one_not_feasible` of the
`BottleneckTravelingSalesmanDefs` tests, and the last example follows the
`ConjunctiveBooleanQueryMemNP` tests.
-/

namespace CSLibExtTest.Complexity.NPComplete.BottleneckTravelingSalesmanMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.BottleneckTravelingSalesman

-- Three cities at mutual distance `1`, with bound `1`.
private abbrev triangle : BottleneckTravelingSalesmanInstance :=
  (3, [[0, 1, 1], [1, 0, 1], [1, 1, 0]], 1)

private theorem triangle_accepted :
    bottleneckTravelingSalesmanDec (bitEncode triangle) = true := by
  classical
  simp only [bottleneckTravelingSalesmanDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, [0, 1, 2], by decide, by decide⟩

-- Two cities at distance `2`, with bound `1`: the only tour uses the edge between them.
private abbrev far : BottleneckTravelingSalesmanInstance := (2, [[0, 2], [2, 0]], 1)

private theorem far_rejected : bottleneckTravelingSalesmanDec (bitEncode far) = false := by
  classical
  simp only [bottleneckTravelingSalesmanDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, tour, hp, h⟩
  have key : ∀ a < 2, ∀ b < 2, [a, b].Perm (List.range 2) →
      ¬ ∀ j < 2, dist far.2.1 ([a, b].getD j 0) ([a, b].getD ((j + 1) % 2) 0) ≤ far.2.2 := by
    decide
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 (by simpa using hp.length_eq)
  have hm : ∀ x ∈ [a, b], x < 2 := fun x hx => List.mem_range.1 (hp.subset hx)
  exact key a (hm a (by simp)) b (hm b (by simp)) hp h

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode triangle).length ∧
      R (bitEncode triangle, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode far).length →
      R (bitEncode far, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := bottleneckTravelingSalesman_mem_NP
  refine ⟨p, R, hR, (h _).mp triangle_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode far, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [far_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.BottleneckTravelingSalesmanMemNP
