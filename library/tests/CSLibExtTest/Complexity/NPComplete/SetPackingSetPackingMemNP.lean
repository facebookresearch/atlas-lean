/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SetPackingSetPackingMemNP

/-!
# SET PACKING NP membership tests

The tests decide concrete instances: four subsets of a five-element universe with the three
pairwise disjoint subsets `[0, 1]`, `[3, 4]` and `[2]`, a yes-instance for `K = 3`; the three
pairs of a three-element universe (any two of which meet), a no-instance for `K = 2`; two copies
of the empty set, which do not count as two disjoint subsets; malformed instances (a repeated
entry, an entry outside the universe); and an undecodable bitstring. They then extract the
verifier promised by `setPacking_mem_NP` and check that it accepts a short certificate for the
yes-instance and rejects every short certificate for the no-instances.
-/

namespace CSLibExtTest.Complexity.NPComplete.SetPackingSetPackingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SetPacking

/-- Four subsets of the universe `{0, 1, 2, 3, 4}`, with bound `3`. -/
private abbrev fourSets : SetPackingInstance := (5, [[0, 1], [1, 2], [3, 4], [2]], 3)

/-- The three pairs of the universe `{0, 1, 2}`, with bound `2`. -/
private abbrev triangle : SetPackingInstance := (3, [[0, 1], [1, 2], [0, 2]], 2)

/-- Two copies of the empty subset, with bound `2`. -/
private abbrev twoEmpty : SetPackingInstance := (1, [[], []], 2)

private theorem fourSets_yes : setPackingDec (bitEncode fourSets) = true := by
  classical
  simp only [setPackingDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, [[0, 1], [3, 4], [2]], by decide, by decide, by decide,
    by decide⟩

/-- No sublist of the instance passes the packing conditions. -/
private theorem infeasible_of_sublists {i : SetPackingInstance}
    (h : ∀ sub ∈ i.2.1.sublists, ¬ (sub.Nodup ∧ i.2.2 ≤ sub.length ∧
      ∀ s1 ∈ sub, ∀ s2 ∈ sub, s1 ≠ s2 → ∀ x, x ∈ s1 → x ∉ s2)) :
    ¬ SetPackingFeasible i := by
  rintro ⟨sub, hsub, hnd, hK, hd⟩
  exact h sub (List.mem_sublists.mpr hsub) ⟨hnd, hK, hd⟩

private theorem triangle_no : setPackingDec (bitEncode triangle) = false := by
  classical
  have h : ¬ SetPackingFeasible triangle := infeasible_of_sublists (by decide)
  simp [setPackingDec, h]

/-- Two copies of the empty subset are not a packing of size `2`. -/
private theorem twoEmpty_no : setPackingDec (bitEncode twoEmpty) = false := by
  classical
  have h : ¬ SetPackingFeasible twoEmpty := infeasible_of_sublists (by decide)
  simp [setPackingDec, h]

/-- A subset with a repeated entry makes the instance malformed, hence a no-instance. -/
private theorem repeated_no :
    setPackingDec (bitEncode ((3, [[0, 0, 1]], 0) : SetPackingInstance)) = false := by
  classical
  simp [setPackingDec, WellFormed]

/-- An entry outside the universe makes the instance malformed, hence a no-instance. -/
private theorem out_of_range_no :
    setPackingDec (bitEncode ((2, [[0, 5]], 0) : SetPackingInstance)) = false := by
  classical
  simp [setPackingDec, WellFormed]

/-- The one-bit string `[true]` does not decode, so it is a no-instance. -/
private theorem undecodable_no : setPackingDec [true] = false := by
  classical
  have h : bitDecode (α := SetPackingInstance) [true] = none := rfl
  simp [setPackingDec, h]

/-- The `NP` verifier rejects every short certificate on a no-instance. -/
private theorem verifier_rejects {x : List Bool} (hx : setPackingDec x = false) :
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
      MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧ ∀ w : List Bool,
        w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hR, hiff⟩ := setPacking_mem_NP
  refine ⟨p, R, hR, fun w hw => ?_⟩
  by_contra h
  have := (hiff x).mpr ⟨w, hw, by simpa using h⟩
  rw [hx] at this
  exact Bool.false_ne_true this

/-- The `NP` verifier accepts some short certificate for the yes-instance and none for the
triangle. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      (∃ w : List Bool, w.length ≤ p.eval (bitEncode fourSets).length ∧
        R (bitEncode fourSets, w) = true) ∧
      ∀ w : List Bool, w.length ≤ p.eval (bitEncode triangle).length →
        R (bitEncode triangle, w) = false := by
  obtain ⟨p, R, hR, hiff⟩ := setPacking_mem_NP
  refine ⟨p, R, hR, (hiff _).mp fourSets_yes, fun w hw => ?_⟩
  by_contra h
  have := (hiff _).mpr ⟨w, hw, by simpa using h⟩
  rw [triangle_no] at this
  exact Bool.false_ne_true this

/-- The verifier rejects every short certificate on the duplicate-empty, malformed and
undecodable inputs. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧ ∀ w : List Bool,
      w.length ≤ p.eval (bitEncode twoEmpty).length → R (bitEncode twoEmpty, w) = false :=
  verifier_rejects twoEmpty_no

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧ ∀ w : List Bool,
      w.length ≤ p.eval 1 → R ([true], w) = false :=
  verifier_rejects undecodable_no

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧ ∀ w : List Bool,
      w.length ≤ p.eval (bitEncode ((3, [[0, 0, 1]], 0) : SetPackingInstance)).length →
        R (bitEncode ((3, [[0, 0, 1]], 0) : SetPackingInstance), w) = false :=
  verifier_rejects repeated_no

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧ ∀ w : List Bool,
      w.length ≤ p.eval (bitEncode ((2, [[0, 5]], 0) : SetPackingInstance)).length →
        R (bitEncode ((2, [[0, 5]], 0) : SetPackingInstance), w) = false :=
  verifier_rejects out_of_range_no

end CSLibExtTest.Complexity.NPComplete.SetPackingSetPackingMemNP
