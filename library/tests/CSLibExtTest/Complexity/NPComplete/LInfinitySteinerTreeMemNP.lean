/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.LInfinitySteinerTreeMemNP

/-!
# Tests for GEOMETRIC STEINER TREE in the L∞ metric belongs to NP

The tests check:
1. the statement type of `lInfinitySteinerTree_mem_NP`;
2. that the NP verifier accepts a polynomially bounded certificate for a three-point yes-instance
   `{(0, 0), (2, 0), (1, 2)}` with bound `3` (which needs the Steiner point `(1, 1)`);
3. that the NP verifier accepts a polynomially bounded certificate for an empty terminal set with
   bound `1`;
4. that the NP verifier accepts a polynomially bounded certificate for a pair with negative
   coordinates `{(-1, -1), (1, 1)}` and bound `2`;
5. that the NP verifier rejects every polynomially bounded certificate on two no-instances: the
   zero-bound instance `{(0, 0)}` with bound `0`, and the truncated bit string `[true]`.
-/

namespace CSLibExtTest.Complexity.NPComplete.LInfinitySteinerTreeMemNP

open MetaMathlibExt.Complexity.NPComplete.LInfinitySteinerTree
open MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree
  (RectilinearSteinerTreeInstance WellFormed points toInt)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

-- 1. Statement type check.
example : lInfinitySteinerTreeDec ∈ Cslib.Complexity.NP := lInfinitySteinerTree_mem_NP

private abbrev steinerThree : RectilinearSteinerTreeInstance :=
  ([((0, 0), (0, 0)), ((2, 0), (0, 0)), ((1, 0), (2, 0))], 3)

private abbrev emptyPts : RectilinearSteinerTreeInstance := ([], 1)

private abbrev negPair : RectilinearSteinerTreeInstance :=
  ([((0, 1), (0, 1)), ((1, 0), (1, 0))], 2)

private abbrev zeroBound : RectilinearSteinerTreeInstance :=
  ([((0, 0), (0, 0))], 0)

private theorem steinerThree_feasible : LInfinitySteinerTreeFeasible steinerThree := by
  classical
  let Q : Finset (ℤ × ℤ) := {(1, 1)}
  let V := points steinerThree ∪ Q
  have hV : V = {(0, 0), (2, 0), (1, 2), (1, 1)} := by
    simp [V, Q, points, toInt]
    ext p
    simp [or_comm, or_left_comm, or_assoc]
  let c : ↥V := ⟨(1, 1), Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
  let T : SimpleGraph ↥V := {
    Adj := fun u v => (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => by rcases h with ⟨heq, hne⟩ | ⟨heq, hne⟩ <;> exact hne heq⟩ }
  have hconn : T.Connected := by
    have : Nonempty ↥V := ⟨c⟩
    have hreach (u : ↥V) : T.Reachable c u := by
      by_cases hu : u = c
      · exact hu ▸ SimpleGraph.Reachable.refl _
      · exact (show T.Adj c u from Or.inl ⟨rfl, hu⟩).reachable
    exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩
  have hcardV : Fintype.card ↥V = 4 := by
    rw [Fintype.card_coe, hV]
    decide
  let nonC : Finset ↥V := Finset.univ.erase c
  have hbij : T.edgeFinset.card = nonC.card := by
    symm
    refine Finset.card_bij (fun u _ => s(c, u)) (fun u hu => ?_) (fun a _ b _ h => ?_) (fun e he => ?_)
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact Or.inl ⟨rfl, (Finset.mem_erase.mp hu).1⟩
    · simp only [Sym2.eq_iff] at h
      rcases h with ⟨_, hab⟩ | ⟨hca, hbc⟩
      · exact hab
      · exact hbc.trans hca
    · induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        rcases he with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
        · exact ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩, rfl⟩
        · exact ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩, Sym2.eq_swap⟩
  have htree : T.IsTree := by
    refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hbij,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Nat.card_eq_fintype_card,
      hcardV]
  refine ⟨Q, T, htree, ?_⟩
  unfold totalWeight
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  have hset : (Set.toFinite T.edgeSet).toFinset = T.edgeFinset := by
    ext e; simp [SimpleGraph.mem_edgeFinset]
  rw [hset]
  have hsum : ∑ e ∈ T.edgeFinset, edgeWeight e ≤ 3 := by
    have hle : ∀ e ∈ T.edgeFinset, edgeWeight e ≤ 1 := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        have hu : u.1 ∈ ({(0, 0), (2, 0), (1, 2), (1, 1)} : Finset (ℤ × ℤ)) := hV ▸ u.2
        have hv : v.1 ∈ ({(0, 0), (2, 0), (1, 2), (1, 1)} : Finset (ℤ × ℤ)) := hV ▸ v.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rcases hv with hv | hv | hv | hv <;> change chebyshev (1, 1) v.1 ≤ 1 <;>
            rw [hv] <;> decide
        · rcases hu with hu | hu | hu | hu <;> change chebyshev u.1 (1, 1) ≤ 1 <;>
            rw [hu] <;> decide
    calc ∑ e ∈ T.edgeFinset, edgeWeight e
        ≤ ∑ _ ∈ T.edgeFinset, (1 : ℤ) := Finset.sum_le_sum hle
      _ = (T.edgeFinset.card : ℤ) := by simp
      _ = 3 := by
        rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardV]
        rfl
  exact hsum

private theorem emptyPts_feasible : LInfinitySteinerTreeFeasible emptyPts := by
  have hmem : ((0, 0) : ℤ × ℤ) ∈ points emptyPts ∪ {(0, 0)} := by simp [points]
  have hsub : Subsingleton ↥(points emptyPts ∪ {(0, 0)}) := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => by
    simp [points] at ha hb
    exact Subtype.ext (ha.trans hb.symm)⟩
  have hne : Nonempty ↥(points emptyPts ∪ {(0, 0)}) := ⟨⟨(0, 0), hmem⟩⟩
  refine ⟨{(0, 0)}, ⊥, SimpleGraph.IsTree.of_subsingleton, ?_⟩
  simp [totalWeight]

private theorem negPair_feasible : LInfinitySteinerTreeFeasible negPair := by
  classical
  let V := points negPair ∪ ∅
  have hV : V = {(-1, -1), (1, 1)} := by
    simp [V, points, toInt]
  let a : ↥V := ⟨(-1, -1), hV ▸ by simp⟩
  let b : ↥V := ⟨(1, 1), hV ▸ by simp⟩
  have hab : a ≠ b := by intro h; have := congrArg Subtype.val h; simp [a, b] at this
  let T : SimpleGraph ↥V := ⊤
  have hconn : T.Connected := by
    have : Nonempty ↥V := ⟨a⟩
    exact SimpleGraph.connected_top
  have hcardV : Fintype.card ↥V = 2 := by rw [Fintype.card_coe, hV]; decide
  have hedge : T.edgeFinset = {s(a, b)} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, T, SimpleGraph.top_adj,
        Finset.mem_singleton, Sym2.eq_iff]
      have hu : u.1 ∈ ({(-1, -1), (1, 1)} : Finset (ℤ × ℤ)) := hV ▸ u.2
      have hv : v.1 ∈ ({(-1, -1), (1, 1)} : Finset (ℤ × ℤ)) := hV ▸ v.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      have hu' : u = a ∨ u = b := hu.imp Subtype.ext Subtype.ext
      have hv' : v = a ∨ v = b := hv.imp Subtype.ext Subtype.ext
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> simp [hab, hab.symm]
  have htree : T.IsTree := by
    refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hedge, Finset.card_singleton,
      Nat.card_eq_fintype_card, hcardV]
  refine ⟨∅, T, htree, ?_⟩
  unfold totalWeight
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  have hset : (Set.toFinite T.edgeSet).toFinset = T.edgeFinset := by
    ext e; simp [SimpleGraph.mem_edgeFinset]
  rw [hset, hedge, Finset.sum_singleton]
  change chebyshev (-1, -1) (1, 1) ≤ (2 : ℤ)
  decide

-- 2, 3, 4, 5. One NP verifier accepts bounded witnesses for all three yes-instances and rejects
-- every bounded witness for both no-instances.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode steinerThree).length ∧
      V (bitEncode steinerThree, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode emptyPts).length ∧
      V (bitEncode emptyPts, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode negPair).length ∧
      V (bitEncode negPair, w) = true) ∧
    (¬ ∃ w : List Bool, w.length ≤ p.eval (bitEncode zeroBound).length ∧
      V (bitEncode zeroBound, w) = true) ∧
    (¬ ∃ w : List Bool, w.length ≤ p.eval 1 ∧ V ([true], w) = true) := by
  obtain ⟨p, V, hV, hv⟩ := lInfinitySteinerTree_mem_NP
  refine ⟨p, V, hV, ?_, ?_, ?_, ?_, ?_⟩
  · apply (hv _).mp
    have hw : WellFormed steinerThree := by unfold WellFormed; decide
    simp [lInfinitySteinerTreeDec, bitDecode_bitEncode, hw, steinerThree_feasible]
  · apply (hv _).mp
    have hw : WellFormed emptyPts := by unfold WellFormed; decide
    simp [lInfinitySteinerTreeDec, bitDecode_bitEncode, hw, emptyPts_feasible]
  · apply (hv _).mp
    have hw : WellFormed negPair := by unfold WellFormed; decide
    simp [lInfinitySteinerTreeDec, bitDecode_bitEncode, hw, negPair_feasible]
  · intro h
    have ht := (hv _).mpr h
    have hw : ¬ WellFormed zeroBound := by unfold WellFormed; decide
    simp [lInfinitySteinerTreeDec, bitDecode_bitEncode, hw] at ht
  · intro h
    have ht := (hv [true]).mpr h
    have hd : bitDecode (α := RectilinearSteinerTreeInstance) [true] = none := rfl
    simp [lInfinitySteinerTreeDec, hd] at ht

end CSLibExtTest.Complexity.NPComplete.LInfinitySteinerTreeMemNP
