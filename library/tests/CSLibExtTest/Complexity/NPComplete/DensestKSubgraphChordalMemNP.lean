/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DensestKSubgraphChordalMemNP
import Mathlib.Tactic.FinCases

/-!
# K-CLUSTER (DENSEST k-SUBGRAPH) on chordal graphs: NP membership tests

The tests check:
* a triangle yes-instance `(3, [(0, 1), (1, 2), (2, 0)], 3, 3)` is accepted;
* a chorded four-cycle (diamond) yes-instance `(4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)], 4, 5)`
  is accepted;
* a sparse chordal graph with a large binary vertex count (`2 ^ 40`) is accepted;
* an induced four-cycle `(4, [(0, 1), (1, 2), (2, 3), (3, 0)], 4, 4)` is rejected by
  `densestKSubgraphChordalDec` while accepted by `DensestKSubgraph.densestKSubgraphDec`;
* degenerate zero-parameter instances (`k = 0` and `J = 0`), an empty graph (`n = 0`), malformed
  edge lists (self-loop and reversed duplicate edge), and undecodable bitstrings (`[]`, `[true]`)
  are rejected;
* a non-canonical binary encoding of vertex `2` (`[false]`) in the triangle instance decodes to
  the same instance and is accepted;
* the polynomial-time verifier given by `densestKSubgraphChordal_mem_NP` accepts the diamond
  instance with a polynomially bounded certificate and rejects the induced four-cycle for every
  polynomially bounded certificate.
-/

namespace CSLibExtTest.Complexity.NPComplete.DensestKSubgraphChordalMemNP

open SimpleGraph MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.DensestKSubgraph
  (DensestKSubgraphInstance densestKSubgraphDec)
open MetaMathlibExt.Complexity.NPComplete.DensestKSubgraphChordal
open Cslib.Complexity.Karp (edgeGraph)

private abbrev triangle : DensestKSubgraphInstance := (3, [(0, 1), (1, 2), (2, 0)], 3, 3)

private abbrev diamond : DensestKSubgraphInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)], 4, 5)

private abbrev square : DensestKSubgraphInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 4, 4)

private abbrev sparseTriangle : DensestKSubgraphInstance :=
  (2 ^ 40, [(0, 1), (1, 2), (2, 0)], 3, 3)

-- A triangle on 3 vertices is accepted.
private theorem triangle_accepted : densestKSubgraphChordalDec (bitEncode triangle) = true := by
  simp only [densestKSubgraphChordalDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by unfold DensestKSubgraph.WellFormed triangle; decide, fun m hm ⟨f⟩ => ?_,
    by decide, by decide⟩, {0, 1, 2}, by decide, by decide, triangle.2.1, List.Sublist.refl _,
    by decide, by decide⟩
  have hcard := Fintype.card_le_of_injective f f.injective
  simp at hcard
  omega

-- A chorded four-cycle (diamond) is accepted.
private theorem diamond_accepted : densestKSubgraphChordalDec (bitEncode diamond) = true := by
  simp only [densestKSubgraphChordalDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by unfold DensestKSubgraph.WellFormed diamond; decide, fun m hm ⟨f⟩ => ?_,
    by decide, by decide⟩, {0, 1, 2, 3}, by decide, by decide, diamond.2.1, List.Sublist.refl _,
    by decide, by decide⟩
  have hle : m ≤ 4 := by
    have := Fintype.card_le_of_injective f f.injective
    simpa using this
  have hm4 : m = 4 := by omega
  subst hm4
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp f.injective
  obtain ⟨a, ha⟩ := hsurj 0
  have hdeg : ∀ b : Fin 4, b ≠ a → (cycleGraph 4).Adj a b := fun b hba => by
    apply f.map_adj_iff.mp
    rw [ha]
    have hne : f b ≠ 0 := fun h => hba (f.injective (h.trans ha.symm))
    simp only [edgeGraph, fromRel_adj]
    generalize f b = y at hne ⊢
    fin_cases y
    · exact absurd rfl hne
    · decide
    · decide
    · decide
  have hbad : (cycleGraph 4).Adj a (a + 2) := hdeg (a + 2) (by fin_cases a <;> decide)
  fin_cases a <;> exact absurd hbad (by decide)

-- A sparse chordal graph with large binary vertex count `2 ^ 40` is accepted.
example : densestKSubgraphChordalDec (bitEncode sparseTriangle) = true := by
  simp only [densestKSubgraphChordalDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by unfold DensestKSubgraph.WellFormed sparseTriangle; decide, fun m hm ⟨f⟩ => ?_,
    by decide, by decide⟩, {0, 1, 2}, by decide, by decide, sparseTriangle.2.1, List.Sublist.refl _,
    by decide, by decide⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1val : (1 : Fin (4 + s)).val = 1 := by
    change 1 % (4 + s) = 1; exact Nat.mod_eq_of_lt (by omega)
  have hlt3 : ∀ a : Fin (4 + s), (f a).val < 3 := by
    intro a
    have hcyc : (cycleGraph (4 + s)).Adj a (a + 1) := by
      rw [cycleGraph_adj']
      right
      rw [add_sub_cancel_left]
      exact h1val
    have hadj := f.map_adj_iff.mpr hcyc
    simp only [edgeGraph, fromRel_adj, sparseTriangle, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hadj
    omega
  let g : Fin (4 + s) → Fin 3 := fun a => ⟨(f a).val, hlt3 a⟩
  have hginj : Function.Injective g :=
    fun a b h => f.injective (Fin.ext (congrArg (Fin.val (n := 3)) h))
  have hcard := Fintype.card_le_of_injective g hginj
  simp at hcard
  omega

-- An induced four-cycle is rejected by `densestKSubgraphChordalDec` and accepted by
-- `densestKSubgraphDec`.
private theorem square_has_c4 :
    (cycleGraph 4).IsIndContained (edgeGraph square.1 square.2.1) := by
  refine ⟨⟨Function.Embedding.refl (Fin 4), fun {a b} => ?_⟩⟩
  simp only [Function.Embedding.refl_apply, edgeGraph, fromRel_adj]
  fin_cases a <;> fin_cases b <;> decide

private theorem square_rejected : densestKSubgraphChordalDec (bitEncode square) = false := by
  simp only [densestKSubgraphChordalDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, hch, -⟩, -⟩
  exact hch 4 le_rfl square_has_c4

example : densestKSubgraphDec (bitEncode square) = true := by
  simp only [densestKSubgraphDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold DensestKSubgraph.WellFormed square; decide, {0, 1, 2, 3}, by decide, by decide,
    square.2.1, List.Sublist.refl _, by decide, by decide⟩

-- Zero-parameter degenerate instances (`k = 0` and `J = 0`) are rejected.
example : densestKSubgraphChordalDec
    (bitEncode ((2, [(0, 1)], 0, 1) : DensestKSubgraphInstance)) = false := by
  simp only [densestKSubgraphChordalDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, -, hk, -⟩, -⟩
  exact absurd hk (by decide)

example : densestKSubgraphChordalDec
    (bitEncode ((2, [(0, 1)], 1, 0) : DensestKSubgraphInstance)) = false := by
  simp only [densestKSubgraphChordalDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, -, -, hJ⟩, -⟩
  exact absurd hJ (by decide)

-- The empty graph (`n = 0`) is rejected.
example : densestKSubgraphChordalDec
    (bitEncode ((0, [], 1, 1) : DensestKSubgraphInstance)) = false := by
  simp only [densestKSubgraphChordalDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, S, hS, hcard, -⟩
  have hne : S.Nonempty := Finset.card_pos.mp (hcard.symm ▸ Nat.zero_lt_one)
  obtain ⟨v, hv⟩ := hne
  exact Nat.not_lt_zero v (hS v hv)

-- Malformed edge lists (self-loop and reversed duplicate edge) are rejected.
example : densestKSubgraphChordalDec
    (bitEncode ((2, [(0, 0)], 1, 1) : DensestKSubgraphInstance)) = false := by
  simp only [densestKSubgraphChordalDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨hw, -⟩, -⟩
  exact absurd hw (by unfold DensestKSubgraph.WellFormed; decide)

example : densestKSubgraphChordalDec
    (bitEncode ((2, [(0, 1), (1, 0)], 2, 1) : DensestKSubgraphInstance)) = false := by
  simp only [densestKSubgraphChordalDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨hw, -⟩, -⟩
  exact absurd hw (by unfold DensestKSubgraph.WellFormed; decide)

-- Undecodable bitstrings (`[]` and `[true]`) are rejected.
example : densestKSubgraphChordalDec [] = false := by
  have h : bitDecode (α := DensestKSubgraphInstance) [] = none := rfl
  simp [densestKSubgraphChordalDec, h]

example : densestKSubgraphChordalDec [true] = false := by
  have h : bitDecode (α := DensestKSubgraphInstance) [true] = none := rfl
  simp [densestKSubgraphChordalDec, h]

-- A non-canonical binary encoding (`[false]` for `2`) of the triangle instance is accepted.
private def triangleNonCanonical : List Bool :=
  delimit (bitEncode (3 : ℕ)) ++
    (delimit (delimit (delimit [] ++ [true]) ++
      delimit (delimit [true] ++ [false]) ++
      delimit (delimit [false] ++ [])) ++
    (delimit (bitEncode (3 : ℕ)) ++ bitEncode (3 : ℕ)))

private theorem decode_triangleNonCanonical :
    bitDecode (α := DensestKSubgraphInstance) triangleNonCanonical = some triangle := by
  decide

example : densestKSubgraphChordalDec triangleNonCanonical = true := by
  have h := triangle_accepted
  simpa only [densestKSubgraphChordalDec, bitDecode_bitEncode, decode_triangleNonCanonical] using h

-- The polynomial-time NP verifier distinguishes the chorded four-cycle from the induced four-cycle.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      (∃ w : List Bool, w.length ≤ p.eval (bitEncode diamond).length ∧
        R (bitEncode diamond, w) = true) ∧
      (∀ w : List Bool, w.length ≤ p.eval (bitEncode square).length →
        R (bitEncode square, w) = false) := by
  obtain ⟨p, R, hR, hiff⟩ := densestKSubgraphChordal_mem_NP
  refine ⟨p, R, hR, (hiff (bitEncode diamond)).mp diamond_accepted, fun w hw => ?_⟩
  by_contra htrue
  have hsq := (hiff (bitEncode square)).mpr ⟨w, hw, Bool.eq_true_of_not_eq_false htrue⟩
  rw [square_rejected] at hsq
  exact Bool.noConfusion hsq

end CSLibExtTest.Complexity.NPComplete.DensestKSubgraphChordalMemNP
