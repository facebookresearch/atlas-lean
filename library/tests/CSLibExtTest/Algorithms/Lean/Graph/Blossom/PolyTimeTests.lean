/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Blossom.PolyTime

/-!
# Polynomial time of Edmonds' blossom algorithm: tests

Closed checks of the public API of `CSLibExt.Algorithms.Lean.Graph.Blossom.PolyTime`: the
decision procedure is polynomial-time, and so is "decode, then run it", which places its language
in `P`; the composed lemmas apply to maps of other inputs, with the vertex count of the search
given by a polynomially bounded function of the input (twice the number of edges, or the size of
the renumbered vertex list), and with the edge-list hypotheses of `improve`, `outerStep` and
`maxMatching` discharged by `relabel_vertexList_bound`.
-/

set_option autoImplicit false

open MetaMathlibExt ComplexityTheory BitstringEncoding Cslib.Complexity Cslib.Complexity.PolyTimeKit

namespace Cslib.Algorithms.Lean.Blossom

/-! ### The decision procedure -/

example : IsPolyTime matchingAlgo := isPolyTime_matchingAlgo

/-- **Decoding, then deciding.** The decision problem that accepts a bit string $x$ exactly when
$x$ decodes, for the canonical bitstring encoding, to a triple $(n, E, K)$ of a natural number, a
list of pairs of natural numbers and a natural number that the matching decision procedure
`matchingAlgo` accepts; bit strings that do not decode are rejected. -/
def matchingAlgoDec : DecisionProblem := fun x =>
  (bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ) x).elim false matchingAlgo

theorem matchingAlgoDec_mem_P : matchingAlgoDec ∈ P :=
  mem_P_of_decode isPolyTime_matchingAlgo fun _ => rfl

/-! ### Composed lemmas on other inputs -/

-- The size of a maximum matching of an edge list, after renumbering its vertices.
example : IsPolyTime fun E : List (ℕ × ℕ) =>
    (maxMatching (vertexList E).length (relabel (vertexList E) E)).length :=
  polyListLength (isPolyTime_maxMatching (polyListLength (isPolyTime_vertexList isPolyTime_id))
    (Polynomial.C 2 * Polynomial.X)
    (fun E => by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have h1 := (vertexList_bound E).1
      have h2 := length_le_length_bitEncode E
      omega)
    (isPolyTime_relabel (isPolyTime_vertexList isPolyTime_id) isPolyTime_id)
    fun E => (relabel_vertexList_bound E).2.2)

-- One augmentation from the empty matching on the renumbered edge list.
example : IsPolyTime fun E : List (ℕ × ℕ) =>
    improve (vertexList E).length (relabel (vertexList E) E) [] :=
  isPolyTime_improve (polyListLength (isPolyTime_vertexList isPolyTime_id))
    (Polynomial.C 2 * Polynomial.X)
    (fun E => by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have h1 := (vertexList_bound E).1
      have h2 := length_le_length_bitEncode E
      omega)
    (isPolyTime_relabel (isPolyTime_vertexList isPolyTime_id) isPolyTime_id) (isPolyTime_const [])
    (fun E => (relabel_vertexList_bound E).2.2) fun _ _ he => absurd he List.not_mem_nil

-- The search with vertex count twice the number of edges, for a given matching.
example : IsPolyTime fun p : List (ℕ × ℕ) × List (ℕ × ℕ) =>
    findWalk (2 * p.1.length) p.1 p.2 :=
  isPolyTime_findWalk (polyMulNat (isPolyTime_const 2) (polyListLength (polyFst isPolyTime_id)))
    (Polynomial.C 2 * Polynomial.X)
    (fun p => by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have h1 := length_le_length_bitEncode p.1
      have h2 := length_bitEncode_prod p
      omega)
    (polyFst isPolyTime_id) (polySnd isPolyTime_id)

-- One shrinking step and one expansion step, as maps of their states.
example : IsPolyTime fun p : List Bool × DescendState => descendStep p.1.length p.2 :=
  isPolyTime_descendStep (polyListLength (polyFst isPolyTime_id)) Polynomial.X
    (fun p => by
      rw [Polynomial.eval_X]
      have h1 := length_le_length_bitEncode p.1
      have h2 := length_bitEncode_prod p
      omega)
    (polySnd isPolyTime_id)

example : IsPolyTime ascendStep := isPolyTime_ascendStep isPolyTime_id

-- Loop erasure of a found walk, then flipping the matching along the erased walk.
example : IsPolyTime fun p : List ℕ × List (ℕ × ℕ) => flipPath (eraseLoops p.1).1 p.2 :=
  isPolyTime_flipPath (polyFst (isPolyTime_eraseLoops (polyFst isPolyTime_id)))
    (polySnd isPolyTime_id)

-- Shrinking an odd cycle and expanding a matching of the shrunken graph.
example : IsPolyTime fun p : List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) =>
    expand p.2.1 p.1 (contract p.1 p.2.2) :=
  isPolyTime_expand (polyFst (polySnd isPolyTime_id)) (polyFst isPolyTime_id)
    (isPolyTime_contract (polyFst isPolyTime_id) (polySnd (polySnd isPolyTime_id)))

end Cslib.Algorithms.Lean.Blossom
