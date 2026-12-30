/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TwoMachineChainTardiness.Construction
public import CSLibExt.Complexity.NPComplete.TwoMachineChainTardiness.WordEmitter
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# From SAT to total tardiness

Compose the SAT, clique and independent set reductions with the equal-chain construction.
The polynomial-time graph converter checks the graph word and supplies the edge list.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness

open Finset

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.PolynomialEncoding
open FrameLoop (polyIsEmpty polyIte polyPack)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

private theorem compatible_iff (d : Shop) (S : Finset (Fin d.n)) :
    d.Compatible S ↔ ∀ e ∈ d.edges, ∀ u ∈ S, ∀ v ∈ S,
      (u.val = e.1 ∨ u.val = e.2) → (v.val = e.1 ∨ v.val = e.2) → u = v := by
  have atEdge (r : ℕ) (hr : r < d.edges.length) :
      (∑ v ∈ S, d.weight v r ≤ 1) ↔ ∀ u ∈ S, ∀ v ∈ S,
        (u.val = d.edges[r].1 ∨ u.val = d.edges[r].2) →
        (v.val = d.edges[r].1 ∨ v.val = d.edges[r].2) → u = v := by
    simp only [Shop.weight, List.take_one_drop_eq_of_lt_length hr, List.mem_singleton,
      exists_eq_left, List.get_eq_getElem, sum_boole, Nat.cast_id, card_le_one, mem_filter]
    grind
  constructor
  · intro h e he
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp he
    exact (atEdge r hr).mp (h r hr)
  · intro h r hr
    exact (atEdge r hr).mpr (h _ (List.getElem_mem (h := hr)))

private theorem graph_iff {n k : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length)
    (hk : k ≤ n) :
    (∃ S, (toGraph n bits).IsNIndepSet k S) ↔
      MultiprocessorTaskOpenShopChainsTardinessFeasible
        (Shop.mk n k (edgesOfBits n bits)).instanceOf := by
  let d := Shop.mk n k (edgesOfBits n bits)
  constructor
  · rintro ⟨S, hs⟩
    apply Shop.feasible_of_compatible (d := d) hs.card_eq
    rw [compatible_iff]
    rintro ⟨x, y⟩ he u hu v hv h₁ h₂
    have hxy : x < y ∧ y < n := edge_increasing he
    have hadj := (mem_edges hb hxy.1 hxy.2).mp he
    by_contra hne
    apply hs.isIndepSet hu hv hne
    refine ⟨hne, ?_⟩
    have hne' : u.val ≠ v.val := fun h => hne (Fin.ext h)
    change adjBits n bits u.val v.val = true
    simp only at h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact (hne' (h₁.trans h₂.symm)).elim
    · rwa [h₁, h₂]
    · rw [h₁, h₂, adjBits, min_comm, max_comm]
      exact hadj
    · exact (hne' (h₁.trans h₂.symm)).elim
  · intro h
    obtain ⟨S, hc, hs⟩ := Shop.compatible_of_feasible (d := d) hk h
    rw [compatible_iff] at hs
    refine ⟨S, ⟨?_, hc⟩⟩
    intro u hu v hv hne hadj
    apply hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hs _ ((mem_edges hb hlt v.isLt).mpr hadj.2) u hu v hv (.inl rfl) (.inr rfl)
    · exact hs _ ((mem_edges hb hgt u.isLt).mpr ((toGraph n bits).adj_symm hadj).2)
        u hu v hv (.inr rfl) (.inl rfl)

private theorem encoded {n k : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length) :
    indSetDec (encodeKG k n bits) =
      multiprocessorTaskOpenShopChainsTardinessDec
        (bitEncode (Emit.build (encodeKG k n bits, n, edgesOfBits n bits, k, k.choose 2))) := by
  have hn : n ≤ (encodeKG k n bits).length := by simp [encodeKG]; omega
  have hk : k ≤ (encodeKG k n bits).length := by simp [encodeKG]
  have hg : Emit.graph (encodeKG k n bits, n, edgesOfBits n bits, k, k.choose 2) =
      Shop.mk n k (edgesOfBits n bits) := by
    unfold Emit.graph
    dsimp only
    rw [min_eq_left hn, min_eq_left hk]
  rw [Bool.eq_iff_iff, indSetDec, kgDec_encodeKG_eq_true,
    multiprocessorTaskOpenShopChainsTardinessDec, bitDecode_bitEncode]
  simp only [hb, true_and, decide_eq_true_eq]
  rw [Emit.build, hg]
  dsimp only
  by_cases h : k ≤ n
  · rw [ite_eq_left h, and_iff_right (Shop.wellFormed _)]
    exact graph_iff hb h
  · rw [ite_eq_right h]
    simp only [WellFormed, OfNat.zero_ne_ofNat, false_and, iff_false]
    rintro ⟨S, hs⟩
    exact h (by simpa [hs.card_eq] using S.card_le_univ)

private theorem graph_reduction :
    Cslib.Complexity.PolyManyOneRed indSetDec multiprocessorTaskOpenShopChainsTardinessDec := by
  obtain ⟨F, hF, hf⟩ := Emit.raw_build
  have hp := isPolyTime_cliqueToDensest
  refine ⟨fun x => if (cliqueToDensest x).isEmpty then []
    else F (delimit (bitEncode x) ++ cliqueToDensest x),
    polyIte (hp.comp polyIsEmpty) (polyConst []) ((polyPack polyEncode hp).comp hF), ?_⟩
  intro x
  have hno : multiprocessorTaskOpenShopChainsTardinessDec [] = false := rfl
  cases hx : decodeKG x with
  | none =>
    rw [indSetDec, kgDec_of_decodeKG_eq_none hx]
    simp [cliqueToDensest, hx, hno]
  | some data =>
    obtain ⟨k, n, bits⟩ := data
    rw [decodeKG_eq_some_iff] at hx
    subst x
    by_cases hb : bits.length = (pairs n).length
    · let y := (n, edgesOfBits n bits, k, k.choose 2)
      have hc : cliqueToDensest (encodeKG k n bits) = bitEncode y := by
        simp [cliqueToDensest, decodeKG_encodeKG, hb, y]
      have hne : (bitEncode y).isEmpty = false := by
        rw [PolyRaw.encode_prod]
        cases bitEncode y.1 <;> rfl
      dsimp only
      rw [hc, ite_eq_right (by simp [hne]), ← PolyRaw.encode_pair, hf]
      exact encoded hb
    · rw [Bool.eq_iff_iff, indSetDec, kgDec_encodeKG_eq_true]
      simp [cliqueToDensest, decodeKG_encodeKG, hb, hno]

/-- **SAT reduces to `OMPT2|chains; p_ij = 1|∑ T_i`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Timkovsky (2003); Brucker and Knust, *Complexity results
for scheduling problems*; Brucker (2004), Chapter 11. -/
public theorem satDec_polyManyOneRed_multiprocessorTaskOpenShopChainsTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiprocessorTaskOpenShopChainsTardinessDec :=
  satDec_polyManyOneRed_cliqueDec.trans
    (cliqueDec_polyManyOneRed_indSetDec.trans graph_reduction)

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness
