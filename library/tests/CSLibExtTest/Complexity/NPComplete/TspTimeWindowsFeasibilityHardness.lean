/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TspTimeWindowsFeasibilityHardness

/-! # Tests for SAT to TRAVELING SALESMAN WITH TIME WINDOWS: FEASIBILITY -/

namespace CSLibExtTest.Complexity.NPComplete.TspTimeWindowsFeasibilityHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.TspTimeWindowsFeasibility
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
  (HamiltonianPathUndirectedInstance hamiltonianPathUndirectedDec)

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec tspTimeWindowsFeasibilityDec :=
  satDec_polyManyOneRed_tspTimeWindowsFeasibility

-- Single-vertex graph: feasible and mapped to a 3-vertex feasible TSPTW instance.
example : reduceRaw (bitEncode ((1, []) : HamiltonianPathUndirectedInstance)) =
    bitEncode (([[0, 1, 1], [1, 0, 1], [1, 1, 0]], [(0, 2), (0, 2), (0, 2)]) :
      TspTimeWindowsFeasibilityInstance) := by
  rw [reduceRaw_eq_encode (bitDecode_bitEncode ((1, []) : HamiltonianPathUndirectedInstance))
    (by unfold HamiltonianPathUndirected.WellFormed; decide) (by decide)]
  decide

example : tspTimeWindowsFeasibilityDec
    (reduceRaw (bitEncode ((1, []) : HamiltonianPathUndirectedInstance))) = true := by
  classical
  rw [reduceRaw_eq_encode (bitDecode_bitEncode ((1, []) : HamiltonianPathUndirectedInstance))
    (by unfold HamiltonianPathUndirected.WellFormed; decide) (by decide),
    tspTimeWindowsFeasibilityDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨wellFormed_tspOfGraph (1, []), [0, 1, 2], by decide, rfl, rfl, id, by decide, by decide⟩

-- Three-vertex path 0-1-2: non-edge (0, 2) gets travel time 2, edges and terminal links get 1.
example : reduceRaw (bitEncode ((3, [(0, 1), (1, 2)]) : HamiltonianPathUndirectedInstance)) =
    bitEncode (([[0, 1, 1, 1, 1], [1, 0, 1, 2, 1], [1, 1, 0, 1, 1], [1, 2, 1, 0, 1],
      [1, 1, 1, 1, 0]], [(0, 4), (0, 4), (0, 4), (0, 4), (0, 4)]) :
      TspTimeWindowsFeasibilityInstance) := by
  rw [reduceRaw_eq_encode
    (bitDecode_bitEncode ((3, [(0, 1), (1, 2)]) : HamiltonianPathUndirectedInstance))
    (by unfold HamiltonianPathUndirected.WellFormed; decide) (by decide)]
  congr 1

-- Claw K_{1,3}: well-formed and satisfies n ≤ E.length + 1, yet has no Hamiltonian path.
example : validInput (bitEncode ((4, [(0, 1), (0, 2), (0, 3)]) :
    HamiltonianPathUndirectedInstance)) = true :=
  (validInput_some
    (bitDecode_bitEncode ((4, [(0, 1), (0, 2), (0, 3)]) : HamiltonianPathUndirectedInstance))).mpr
    ⟨by unfold HamiltonianPathUndirected.WellFormed; decide, by decide⟩

example : tspTimeWindowsFeasibilityDec
    (reduceRaw (bitEncode ((4, [(0, 1), (0, 2), (0, 3)]) :
      HamiltonianPathUndirectedInstance))) = false := by
  have hdeg : ∀ v : Fin 4, v ≠ 0 →
      ∀ w : Fin 4, (HamiltonianPathUndirected.Graph (4, [(0, 1), (0, 2), (0, 3)])).Adj v w →
        w = 0 := by
    intro v hv w hadj
    rw [HamiltonianPathUndirected.Graph, Cslib.Complexity.Karp.edgeGraph,
      SimpleGraph.fromRel_adj] at hadj
    revert v hv w hadj
    decide
  rw [← reduceRaw_correct]
  classical
  simp only [hamiltonianPathUndirectedDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, p, hnod, hlen, _, hadj⟩
  have h01 : p[0]'(by omega) = 0 ∨ p[1]'(by omega) = 0 := by
    by_cases h0 : p[0]'(by omega) = 0
    · exact Or.inl h0
    · exact Or.inr (hdeg _ h0 _ (hadj 0 (by omega)))
  have h23 : p[2]'(by omega) = 0 ∨ p[3]'(by omega) = 0 := by
    by_cases h2 : p[2]'(by omega) = 0
    · exact Or.inl h2
    · exact Or.inr (hdeg _ h2 _ (hadj 2 (by omega)))
  have inj := List.nodup_iff_injective_getElem.mp hnod
  rcases h01 with h0 | h1 <;> rcases h23 with h2 | h3
  · have := @inj ⟨0, by omega⟩ ⟨2, by omega⟩ (h0.trans h2.symm); simp at this
  · have := @inj ⟨0, by omega⟩ ⟨3, by omega⟩ (h0.trans h3.symm); simp at this
  · have := @inj ⟨1, by omega⟩ ⟨2, by omega⟩ (h1.trans h2.symm); simp at this
  · have := @inj ⟨1, by omega⟩ ⟨3, by omega⟩ (h1.trans h3.symm); simp at this

-- Undecodable bit strings map to the fixed no-instance.
example : reduceRaw [] = bitEncode noTsp := by
  have h : bitDecode (α := HamiltonianPathUndirectedInstance) [] = none := rfl
  simp [reduceRaw, validInput_none h]

example : reduceRaw [true] = bitEncode noTsp := by
  have h : bitDecode (α := HamiltonianPathUndirectedInstance) [true] = none := rfl
  simp [reduceRaw, validInput_none h]

-- Malformed or edge-deficient instances map to the fixed no-instance.
private theorem reduce_invalid {i : HamiltonianPathUndirectedInstance}
    (h : ¬(HamiltonianPathUndirected.WellFormed i ∧ i.1 ≤ i.2.length + 1)) :
    reduceRaw (bitEncode i) = bitEncode noTsp := by
  have hv : validInput (bitEncode i) = false :=
    Bool.eq_false_iff.mpr fun ht => h ((validInput_some (bitDecode_bitEncode i)).mp ht)
  simp [reduceRaw, hv]

example : reduceRaw (bitEncode ((0, []) : HamiltonianPathUndirectedInstance)) =
    bitEncode noTsp :=
  reduce_invalid (by unfold HamiltonianPathUndirected.WellFormed; decide)

example : reduceRaw (bitEncode ((2, []) : HamiltonianPathUndirectedInstance)) =
    bitEncode noTsp :=
  reduce_invalid (by unfold HamiltonianPathUndirected.WellFormed; decide)

example : reduceRaw (bitEncode ((2, [(0, 0)]) : HamiltonianPathUndirectedInstance)) =
    bitEncode noTsp :=
  reduce_invalid (by unfold HamiltonianPathUndirected.WellFormed; decide)

example : reduceRaw (bitEncode ((2, [(0, 2)]) : HamiltonianPathUndirectedInstance)) =
    bitEncode noTsp :=
  reduce_invalid (by unfold HamiltonianPathUndirected.WellFormed; decide)

example : reduceRaw (bitEncode ((2, [(0, 1), (1, 0)]) : HamiltonianPathUndirectedInstance)) =
    bitEncode noTsp :=
  reduce_invalid (by unfold HamiltonianPathUndirected.WellFormed; decide)

example : reduceRaw (bitEncode ((2, [(0, 1), (0, 1)]) : HamiltonianPathUndirectedInstance)) =
    bitEncode noTsp :=
  reduce_invalid (by unfold HamiltonianPathUndirected.WellFormed; decide)

-- Noncanonical Nat payloads: `[false]` decodes to 2, matching canonical `[false, true]`.
example :
    let noncanonN : List Bool := delimit [false] ++ bitEncode ([(0, 1)] : List (ℕ × ℕ))
    reduceRaw noncanonN = reduceRaw (bitEncode ((2, [(0, 1)]) :
      HamiltonianPathUndirectedInstance)) := by
  intro noncanonN
  have hd : bitDecode (α := HamiltonianPathUndirectedInstance) noncanonN = some (2, [(0, 1)]) := rfl
  rw [reduceRaw_eq_encode hd (by unfold HamiltonianPathUndirected.WellFormed; decide) (by decide),
    reduceRaw_eq_encode
      (bitDecode_bitEncode ((2, [(0, 1)]) : HamiltonianPathUndirectedInstance))
      (by unfold HamiltonianPathUndirected.WellFormed; decide) (by decide)]

example :
    let noncanonDup : List Bool :=
      delimit (bitEncode (3 : ℕ)) ++
        (delimit (delimit [false] ++ []) ++ delimit (delimit [false, true] ++ []))
    reduceRaw noncanonDup = bitEncode noTsp := by
  intro noncanonDup
  have hd : bitDecode (α := HamiltonianPathUndirectedInstance) noncanonDup =
      some (3, [(2, 0), (2, 0)]) := rfl
  have hv : validInput noncanonDup = false :=
    Bool.eq_false_iff.mpr fun ht =>
      (by unfold HamiltonianPathUndirected.WellFormed; decide :
        ¬(HamiltonianPathUndirected.WellFormed (3, [(2, 0), (2, 0)]) ∧ 3 ≤ 2 + 1))
        ((validInput_some hd).mp ht)
  simp [reduceRaw, hv]

end CSLibExtTest.Complexity.NPComplete.TspTimeWindowsFeasibilityHardness
