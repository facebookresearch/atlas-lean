/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoInducedIsomorphicSubgraphsDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# SAT reduces to partition into induced isomorphic subgraphs

We reduce 3-COLORING by adding two isolated vertices per original vertex.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoInducedIsomorphicSubgraphs

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory Computability
open Cslib.Complexity.Karp GraphColoring.Hardness GraphColoring.Transducer
open Cslib.Complexity.PolynomialEncoding.FrameLoop

variable {n : ℕ} {es : List (ℕ × ℕ)}

private theorem feasible_of_colorable (hw : GraphColoring.WellFormed (n, es, 3))
    (hc : (edgeGraph n es).Colorable 3) :
    PartitionIntoInducedIsomorphicSubgraphsFeasible (3 * n, es, n, []) := by
  obtain ⟨c⟩ := hc
  -- In each column, swap the original vertex (row zero) into the row of its color.
  let rows : Fin (3 * n) ≃ Σ _ : Fin 3, Fin n :=
    (finProdFinEquiv.symm.trans (Equiv.prodCongrLeft fun v => Equiv.swap 0 (c v))).trans
      (Equiv.sigmaEquivProd _ _).symm
  let P := fun v => (rows v).1
  have old (v : Fin (3 * n)) (hv : v.val < n) : P v = c ⟨v.val, hv⟩ := by
    have h : finProdFinEquiv.symm v = (0, ⟨v.val, hv⟩) := by
      apply finProdFinEquiv.symm_apply_eq.mpr
      exact Fin.ext (by simp)
    change Equiv.swap 0 (c (finProdFinEquiv.symm v).2) (finProdFinEquiv.symm v).1 = _
    rw [h, Equiv.swap_apply_left]
  have proper {x y : Fin (3 * n)} (h : (x.val, y.val) ∈ es) : P x ≠ P y := by
    obtain ⟨hx, hy, hne, -⟩ := hw.2 _ h
    rw [old x hx, old y hy]
    exact c.valid ((SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨fun he => hne (congrArg (Fin.val : Fin n → ℕ) he), Or.inl h⟩)
  refine ⟨3, by decide, P, fun k => ?_⟩
  let e : {v // P v = k} ≃ Fin n :=
    (Equiv.subtypeEquiv rows fun _ => Iff.rfl).trans (Equiv.sigmaSubtype k)
  refine ⟨⟨e.symm, ?_⟩⟩
  intro a b
  have he : P (e.symm a).val = P (e.symm b).val :=
    (e.symm a).property.trans (e.symm b).property.symm
  rw [SimpleGraph.induce_adj]
  constructor
  · intro h
    obtain ⟨-, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).mp h
    · exact (proper h he).elim
    · exact (proper h he.symm).elim
  · simp [Pattern, edgeGraph]

private theorem colorable_of_feasible
    (h : PartitionIntoInducedIsomorphicSubgraphsFeasible (3 * n, es, n, [])) :
    (edgeGraph n es).Colorable 3 := by
  by_cases hn : n = 0
  · subst n
    exact ⟨SimpleGraph.Coloring.ofIsEmpty⟩
  obtain ⟨q, -, P, hP⟩ := h
  -- Count the fibers of the actual partition, not the witness to well-formedness.
  have size (k : Fin q) : Fintype.card {v // P v = k} = n :=
    (Fintype.card_congr (hP k).some.toEquiv.symm).trans (Fintype.card_fin n)
  have hq : q * n = 3 * n := by
    simpa [Fintype.card_sigma, size] using Fintype.card_congr (Equiv.sigmaFiberEquiv P)
  have eq := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn) hq
  subst q
  let inc : Fin n ↪ Fin (3 * n) := Fin.castLEEmb (by omega)
  refine ⟨SimpleGraph.Coloring.mk (P ∘ inc) ?_⟩
  intro a b hab he
  let x : {v // P v = P (inc b)} := ⟨inc a, he⟩
  let y : {v // P v = P (inc b)} := ⟨inc b, rfl⟩
  have adj : ((edgeGraph (3 * n) es).induce {v | P v = P (inc b)}).Adj x y := by
    rw [SimpleGraph.induce_adj, edgeGraph, SimpleGraph.fromRel_adj]
    exact ⟨inc.injective.ne hab.ne, ((SimpleGraph.fromRel_adj _ _ _).mp hab).2⟩
  have bad := (hP (P (inc b))).some.symm.map_adj_iff.mpr adj
  simp [Pattern, edgeGraph] at bad

-- The input fields are the vertex count, the edge list and the color bound.
private def padBits (s : List Bool) : List Bool :=
  delimit (encodeNat (decodeNat (afterFrame (afterFrame s)) * decodeNat (firstFrame s))) ++
    (delimit (firstFrame (afterFrame s)) ++ delimit (firstFrame s))

private theorem poly_padBits : IsPolyTime padBits :=
  polyPack (polyEncodeMul (polyAfterFrame.comp polyAfterFrame) polyFirstFrame)
    (polyPack (polyAfterFrame.comp polyFirstFrame)
      (polyFirstFrame.comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit))

private theorem padBits_encode (n k : ℕ) (es : List (ℕ × ℕ)) :
    padBits (bitEncode (n, es, k)) =
      bitEncode ((k * n, es, n, []) : PartitionIntoInducedIsomorphicSubgraphsInstance) := by
  change padBits (delimit (encodeNat n) ++ (delimit (bitEncode es) ++ encodeNat k)) =
    delimit (encodeNat (k * n)) ++ (delimit (bitEncode es) ++ (delimit (encodeNat n) ++ []))
  simp [padBits]

private theorem padBits_correct (hw : GraphColoring.WellFormed (n, es, 3)) :
    GraphColoring.graphColoringDec (bitEncode (n, es, (3 : ℕ))) =
      partitionIntoInducedIsomorphicSubgraphsDec (padBits (bitEncode (n, es, (3 : ℕ)))) := by
  have hp : WellFormed (3 * n, es, n, []) := by
    refine ⟨⟨hw.1, fun e he => ?_⟩, by simp, 3, by decide, rfl⟩
    obtain ⟨hx, hy, hs⟩ := hw.2 e he
    have hle : n ≤ 3 * n := by omega
    exact ⟨hx.trans_le hle, hy.trans_le hle, hs⟩
  rw [padBits_encode, Bool.eq_iff_iff]
  simp only [GraphColoring.graphColoringDec, partitionIntoInducedIsomorphicSubgraphsDec,
    bitDecode_bitEncode, decide_eq_true_eq, hw, hp, true_and]
  exact ⟨feasible_of_colorable hw, colorable_of_feasible⟩

/-- **SAT reduces to PARTITION INTO ISOMORPHIC SUBGRAPHS, in Garey and Johnson's induced form,.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT12], p. 193; Kirkpatrick and
Hell (1978). -/
public theorem satDec_polyManyOneRed_partitionIntoInducedIsomorphicSubgraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionIntoInducedIsomorphicSubgraphsDec := by
  refine ⟨padBits ∘ convF ∘ reduceCol,
    (isPolyTime_reduceCol.comp isPolyTime_convF).comp poly_padBits, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, he, convF_encodeE,
    ← graphColoringDec_target hb]
  exact padBits_correct (wellFormed_target (fun e h => ⟨(hb e h).1, (hb e h).2.1⟩))

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoInducedIsomorphicSubgraphs
