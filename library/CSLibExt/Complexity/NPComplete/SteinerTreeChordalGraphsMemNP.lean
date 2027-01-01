/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SteinerTreeChordalGraphsSatDecPolyManyOneRedSteinerTreeChordalGraphs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ChordalEdgeDeletionMemNP
import CSLibExt.Complexity.NPComplete.SteinerTreeMemNP
import CSLibExt.Computability.Complexity.PairedCertificates
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# STEINER TREE IN GRAPHS with unit weights on chordal graphs belongs to NP

* `steinerTreeChordalGraphs_mem_NP`: STEINER TREE IN GRAPHS with unit weights on chordal graphs
  belongs to NP. It is derived from the membership in NP of STEINER TREE IN GRAPHS
  (`SteinerTree.steinerTree_mem_NP`) and of CHORDAL EDGE DELETION
  (`ChordalEdgeDeletion.chordalEdgeDeletion_mem_NP`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeChordalGraphs

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open SteinerTree (SteinerTreeInstance)
open ChordalEdgeDeletion (ChordalEdgeDeletionInstance)

/-! ### Chordality as a CHORDAL EDGE DELETION instance -/

-- The CHORDAL EDGE DELETION instance with the vertices and edges of `i` and the bound `0`, when
-- every edge of `i` has weight `1`, `i` has a vertex and its bound is positive, and otherwise an
-- instance with a loop.
private def toDeletion (i : SteinerTreeInstance) : ChordalEdgeDeletionInstance :=
  if decide ((i.2.1.map fun e => if e.2.2 = 1 then 0 else 1).sum = 0) && decide (0 < i.1) &&
      decide (0 < i.2.2.2) then
    (i.1, i.2.1.map fun e => (e.1, e.2.1), 0)
  else (1, [(0, 0)], 0)

-- The edge list of a well-formed Steiner tree instance, without its weights, describes a simple
-- graph.
private theorem deletion_wellFormed {i : SteinerTreeInstance} (hw : SteinerTree.WellFormed i) :
    ChordalEdgeDeletion.WellFormed (i.1, i.2.1.map fun e => (e.1, e.2.1), 0) := by
  obtain ⟨hnd, hedge, hsame, -⟩ := hw
  refine ⟨hnd.map_on fun e he f hf h => hsame e he f hf (.inl (Prod.mk.inj h)), ?_⟩
  intro p hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  obtain ⟨h₁, h₂, hne, -⟩ := hedge e he
  refine ⟨h₁, h₂, hne, fun hrev => ?_⟩
  obtain ⟨f, hf, hfe⟩ := List.mem_map.mp hrev
  obtain ⟨hf₁, hf₂⟩ := Prod.mk.inj hfe
  have hef := hsame e he f hf (.inr ⟨hf₂.symm, hf₁.symm⟩)
  rw [← hef] at hf₁
  exact hne hf₁

-- Deleting at most `0` edges leaves a chordal graph exactly when the graph is chordal.
private theorem feasible_zero_iff (n : ℕ) (l : List (ℕ × ℕ)) :
    ChordalEdgeDeletion.ChordalEdgeDeletionFeasible (n, l, 0) ↔
      ∀ k, 4 ≤ k →
        ¬ (SimpleGraph.cycleGraph k).IsIndContained (ChordalEdgeDeletion.Graph (n, l, 0)) := by
  constructor
  · rintro ⟨H, hle, hcard, hH⟩
    have hempty : (ChordalEdgeDeletion.Graph (n, l, 0)).edgeSet \ H.edgeSet = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.le_zero.mp hcard)
    have hHG : H = ChordalEdgeDeletion.Graph (n, l, 0) := by
      refine le_antisymm hle fun a b hab => ?_
      by_contra hn
      have hmem : s(a, b) ∈ (ChordalEdgeDeletion.Graph (n, l, 0)).edgeSet \ H.edgeSet :=
        ⟨hab, hn⟩
      rw [hempty] at hmem
      exact hmem
    rwa [hHG] at hH
  · intro h
    exact ⟨_, le_rfl, by simp, h⟩

-- For a well-formed Steiner tree instance, the CHORDAL EDGE DELETION instance is a well-formed
-- yes-instance exactly when the instance satisfies the restriction.
private theorem toDeletion_iff {i : SteinerTreeInstance} (hw : SteinerTree.WellFormed i) :
    ChordalEdgeDeletion.WellFormed (toDeletion i) ∧
        ChordalEdgeDeletion.ChordalEdgeDeletionFeasible (toDeletion i) ↔
      (∀ e ∈ i.2.1, e.2.2 = 1) ∧
        (∀ k, 4 ≤ k →
          ¬ (SimpleGraph.cycleGraph k).IsIndContained (SteinerTree.Graph i i.2.1)) ∧
          0 < i.1 ∧ 0 < i.2.2.2 := by
  have hu : (i.2.1.map fun e => if e.2.2 = 1 then 0 else 1).sum = 0 ↔
      ∀ e ∈ i.2.1, e.2.2 = 1 := by
    rw [List.sum_eq_zero_iff]
    constructor
    · intro h e he
      by_contra hne
      have h₀ := h _ (List.mem_map.mpr ⟨e, he, rfl⟩)
      simp [hne] at h₀
    · intro h x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      simp [h e he]
  unfold toDeletion
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hs, hn⟩, hK⟩ := h
    rw [feasible_zero_iff]
    exact ⟨fun ⟨_, hc⟩ => ⟨hu.mp hs, hc, hn, hK⟩,
      fun ⟨_, hc, _, _⟩ => ⟨deletion_wellFormed hw, hc⟩⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h
    constructor
    · rintro ⟨⟨-, hloop⟩, -⟩
      exact ((hloop (0, 0) (List.mem_singleton_self _)).2.2.1 rfl).elim
    · rintro ⟨hw₁, -, hn, hK⟩
      exact absurd hK (h ⟨hu.mpr hw₁, hn⟩)

/-! ### Polynomial time -/

private theorem polyRaw_toDeletion : PolyRaw toDeletion := by
  -- The fields of an instance, and of an edge next to the instance.
  have hn : PolyRaw (fun i : SteinerTreeInstance => i.1) := PolyRaw.fst
  have h₂ : PolyRaw (fun i : SteinerTreeInstance => i.2) := PolyRaw.snd
  have hE : PolyRaw (fun i : SteinerTreeInstance => i.2.1) :=
    PolyRaw.comp (g := fun r => r.1) h₂ PolyRaw.fst
  have h₃ : PolyRaw (fun i : SteinerTreeInstance => i.2.2) :=
    PolyRaw.comp (g := fun r => r.2) h₂ PolyRaw.snd
  have hK : PolyRaw (fun i : SteinerTreeInstance => i.2.2.2) :=
    PolyRaw.comp (g := fun r => r.2) h₃ PolyRaw.snd
  have he : PolyRaw (fun p : SteinerTreeInstance × (ℕ × ℕ × ℕ) => p.2) := PolyRaw.snd
  have he₂ : PolyRaw (fun p : SteinerTreeInstance × (ℕ × ℕ × ℕ) => p.2.2) :=
    PolyRaw.comp (g := fun r => r.2) he PolyRaw.snd
  have hw : PolyRaw (fun p : SteinerTreeInstance × (ℕ × ℕ × ℕ) =>
      if decide (p.2.2.2 = 1) then 0 else 1) :=
    PolyRaw.ite (PolyRaw.comp (g := fun q : ℕ × ℕ => decide (q.1 = q.2))
      (PolyRaw.pair (PolyRaw.comp (g := fun r => r.2) he₂ PolyRaw.snd) (PolyRaw.const 1))
      PolyRaw.natEq) (PolyRaw.const 0) (PolyRaw.const 1)
  have hs : PolyRaw (fun i : SteinerTreeInstance =>
      (i.2.1.map fun e => if decide (e.2.2 = 1) then 0 else 1).sum) :=
    PolyRaw.listSum (PolyRaw.listMap (f := fun _ e => if decide (e.2.2 = 1) then 0 else 1) hE hw)
  have hc : PolyRaw (fun i : SteinerTreeInstance =>
      decide ((i.2.1.map fun e => if decide (e.2.2 = 1) then 0 else 1).sum = 0) &&
        decide (0 < i.1) && decide (0 < i.2.2.2)) :=
    PolyRaw.boolOp Bool.and
      (PolyRaw.boolOp Bool.and
        (PolyRaw.comp (g := fun q : ℕ × ℕ => decide (q.1 = q.2))
          (PolyRaw.pair hs (PolyRaw.const 0)) PolyRaw.natEq)
        (PolyRaw.comp (g := fun q : ℕ × ℕ => decide (q.1 < q.2))
          (PolyRaw.pair (PolyRaw.const 0) hn) PolyRaw.natLt))
      (PolyRaw.comp (g := fun q : ℕ × ℕ => decide (q.1 < q.2))
        (PolyRaw.pair (PolyRaw.const 0) hK) PolyRaw.natLt)
  have hd : PolyRaw (fun p : SteinerTreeInstance × (ℕ × ℕ × ℕ) => (p.2.1, p.2.2.1)) :=
    PolyRaw.pair (PolyRaw.comp (g := fun r => r.1) he PolyRaw.fst)
      (PolyRaw.comp (g := fun r => r.1) he₂ PolyRaw.fst)
  have ht : PolyRaw (fun i : SteinerTreeInstance =>
      ((i.1, i.2.1.map fun e => (e.1, e.2.1), 0) : ChordalEdgeDeletionInstance)) :=
    PolyRaw.pair hn
      (PolyRaw.pair (PolyRaw.listMap (f := fun _ e => (e.1, e.2.1)) hE hd) (PolyRaw.const 0))
  refine (PolyRaw.ite hc ht (PolyRaw.const ((1, [(0, 0)], 0) : ChordalEdgeDeletionInstance))).congr
    fun i => ?_
  simp only [toDeletion, decide_eq_true_eq]

-- The encoding of the CHORDAL EDGE DELETION instance of the instance that `x` encodes, and of the
-- instance with a loop when `x` encodes none.
private def toDeletionBits (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := SteinerTreeInstance) x).elim (1, [(0, 0)], 0) toDeletion)

private theorem polyToDeletionBits : IsPolyTime toDeletionBits := by
  -- Instances are canonicalized and decoded field by field: the weighted edges, then the
  -- terminals with the bound, then the whole instance.
  have ce : PolyCanonical (ℕ × ℕ × ℕ) :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have de : FrameLoop.PolyDecodable (ℕ × ℕ × ℕ) :=
    FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat)
  have cr : PolyCanonical (List ℕ × ℕ) :=
    polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat
  have dr : FrameLoop.PolyDecodable (List ℕ × ℕ) :=
    FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat)
      FrameLoop.polyDecodable_nat
  have c : PolyCanonical SteinerTreeInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list ce) cr)
  have d : FrameLoop.PolyDecodable SteinerTreeInstance :=
    FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
      (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list de) dr)
  exact (PolyRaw.decodeElim c d polyRaw_toDeletion _).comp KeyTheorems.PHCollapse.polyEncode

/-! ### Membership in NP -/

-- An instance is a yes-instance when it is a yes-instance of STEINER TREE IN GRAPHS, every edge
-- has weight `1`, there is a vertex, the bound is positive and the graph is chordal. For a
-- well-formed instance, the graph is chordal exactly when the CHORDAL EDGE DELETION instance with
-- the same vertices and edges and the bound `0` is a yes-instance. A polynomial-time map sends
-- every bit string to the encoding of that instance, or of an instance with a loop, which is
-- malformed, when the weights, the vertex count or the bound fail the restriction. The verifier
-- pairs a certificate for STEINER TREE IN GRAPHS with one for CHORDAL EDGE DELETION on the mapped
-- bit string.

private theorem dec_eq (x : List Bool) :
    steinerTreeChordalGraphsDec x = (SteinerTree.steinerTreeDec x &&
      ChordalEdgeDeletion.chordalEdgeDeletionDec (toDeletionBits x)) := by
  classical
  cases hx : bitDecode (α := SteinerTreeInstance) x with
  | none => simp [steinerTreeChordalGraphsDec, SteinerTree.steinerTreeDec, hx]
  | some i =>
    have hc : ChordalEdgeDeletion.chordalEdgeDeletionDec (toDeletionBits x) =
        decide (ChordalEdgeDeletion.WellFormed (toDeletion i) ∧
          ChordalEdgeDeletion.ChordalEdgeDeletionFeasible (toDeletion i)) := by
      simp [toDeletionBits, hx, ChordalEdgeDeletion.chordalEdgeDeletionDec, bitDecode_bitEncode]
    rw [hc]
    simp only [steinerTreeChordalGraphsDec, SteinerTree.steinerTreeDec, hx]
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
    unfold WellFormed
    constructor
    · rintro ⟨⟨hw, hu, hch, hn, hK⟩, hf⟩
      exact ⟨⟨hw, hf⟩, (toDeletion_iff hw).mpr ⟨hu, hch, hn, hK⟩⟩
    · rintro ⟨⟨hw, hf⟩, hd⟩
      obtain ⟨hu, hch, hn, hK⟩ := (toDeletion_iff hw).mp hd
      exact ⟨⟨hw, hu, hch, hn, hK⟩, hf⟩

/-- **STEINER TREE IN GRAPHS with unit weights on chordal graphs belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem steinerTreeChordalGraphs_mem_NP :
    steinerTreeChordalGraphsDec ∈ Cslib.Complexity.NP := by
  have h := Cslib.Complexity.and_mem_NP SteinerTree.steinerTree_mem_NP
    (comp_mem_NP ChordalEdgeDeletion.chordalEdgeDeletion_mem_NP polyToDeletionBits)
  convert h using 1
  funext x
  exact dec_eq x

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeChordalGraphs
