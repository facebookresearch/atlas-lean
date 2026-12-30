/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Emit
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Parameter
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Header
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Small
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# A polynomial reduction from vertex cover

On words with two unary fields, use the selected triple and the encoded pair bits.
An outer test reuses the Karp parser of the reduction to densest subgraph: its output
is empty precisely on a malformed word or a wrong number of bits.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity Karp PolynomialEncoding.FrameLoop
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private theorem full : ∃ F : Word → Word, IsPolyTime F ∧ ∀ k n (bits : Word),
    bits.length = pairsCount n → vertexCoverDec (encodeKG k n bits) =
      flipDistancePointSetTriangulationDec (F (encodeKG k n bits)) := by
  obtain ⟨hk,hn,hb⟩ := header
  let n (x : Input) := x.2.1
  let m := pairsCount ∘ n
  let f (x : Input) (e : Slot (n x)) := x.2.2.getD e.val false
  have hf : Bits (n := n) source f := (hb.up m).bit (index source m)
  obtain ⟨t,ht,hc⟩ := parameters hn
  have w := emit hn hk ht hf
  have small := (hn.lt (num _ 2)).word (const _ (bitEncode triangle)) w
  obtain ⟨F,hF,eq⟩ := (hk.le hn).word small (const _ [])
  refine ⟨F,hF,?_⟩
  intro k l bits h
  have he := eq (k,l,bits)
  change F (encodeKG k l bits) = (if k ≤ l then (if l < 2 then bitEncode triangle else
    bitEncode (instanceOf (t (k,l,bits)) k (f (k,l,bits)))) else []) at he
  rw [he]
  by_cases hkl : k ≤ l
  · rw [ite_eq_left hkl]
    by_cases hl : l < 2
    · rw [ite_eq_left hl,triangle_yes]
      exact tiny_cover hl hkl h
    · rw [ite_eq_right hl]
      exact correct (hc (k,l,bits)) (Nat.le_of_not_lt hl) hkl bits h
  · rw [ite_eq_right hkl,empty_no]
    apply Bool.eq_false_iff.mpr
    rw [ne_eq,vertexCoverDec,kgDec_encodeKG_eq_true]
    rintro ⟨_,S,hS,_⟩
    exact hkl (by simpa [hS] using S.card_le_univ)

/-- The Karp vertex-cover problem reduces in polynomial time to flip distance, with
agreement on every word, including malformed headers and incorrect payload lengths. -/
theorem fromCover : PolyManyOneRed vertexCoverDec flipDistancePointSetTriangulationDec := by
  obtain ⟨F,hF,eq⟩ := full
  refine ⟨_,polyIte (isPolyTime_cliqueToDensest.comp polyIsEmpty) (polyConst []) hF,?_⟩
  intro x
  simp only [Function.comp_apply]
  cases hx : decodeKG x with
  | none =>
    simp only [cliqueToDensest,hx,List.isEmpty_nil,↓reduceIte,empty_no]
    exact kgDec_of_decodeKG_eq_none hx
  | some w =>
    obtain ⟨k,n,bits⟩ := w
    rw [decodeKG_eq_some_iff.mp hx]
    simp only [cliqueToDensest,decodeKG_encodeKG]
    by_cases hb : bits.length = (pairs n).length
    · rw [ite_eq_left hb]
      have hn : (bitEncode (n,edgesOfBits n bits,k,k.choose 2)).isEmpty = false := by
        change (delimit (Computability.encodeNat n) ++
          bitEncode (edgesOfBits n bits,k,k.choose 2)).isEmpty = false
        cases Computability.encodeNat n <;> rfl
      rw [hn,ite_eq_right Bool.false_ne_true]
      exact eq k n bits hb
    · rw [ite_eq_right hb,List.isEmpty_nil,ite_eq_left rfl,empty_no]
      apply Bool.eq_false_iff.mpr
      rw [ne_eq,vertexCoverDec,kgDec_encodeKG_eq_true]
      exact fun h => hb h.1

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code
