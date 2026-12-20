/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DominatingSetChordalGraphsMemNP

/-!
# DOMINATING SET for chordal graphs NP membership tests

The tests decide a chordal yes-instance (a triangle with an isolated vertex), a chordal
no-instance, a non-chordal 4-cycle with a dominating set of size 2, degenerate parameter bounds
(`n = 0`, `K = 0`, `K > n`), an empty edge list, a noncanonical binary encoding, a malformed edge
list and an undecodable bit string, and they extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.DominatingSetChordalGraphsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DominatingSetChordalGraphs

private theorem not_isIndContained_of_lt {m n : ℕ} (H : SimpleGraph (Fin m))
    (G : SimpleGraph (Fin n)) (h : n < m) : ¬ H.IsIndContained G := by
  rintro ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this
  omega

-- A triangle on `{0, 1, 2}` plus an isolated vertex `3`, with bound `K = 2` (yes-instance: `{0, 3}`).
private abbrev triPlusIso :
    MetaMathlibExt.Complexity.NPComplete.DominatingSet.DominatingSetInstance :=
  (4, [(0, 1), (1, 2), (0, 2)], 2)

private theorem triPlusIso_accepted :
    dominatingSetChordalGraphsDec (bitEncode triPlusIso) = true := by
  classical
  simp only [dominatingSetChordalGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by unfold MetaMathlibExt.Complexity.NPComplete.DominatingSet.WellFormed; decide, ?_,
    by decide, by decide⟩, {0, 3}, by decide, fun v => ?_⟩
  · intro k hk
    by_cases h4 : k = 4
    · subst h4
      rintro ⟨f⟩
      have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp f.injective
      obtain ⟨j, hj⟩ := hbij.2 (3 : Fin 4)
      have hadj : (SimpleGraph.cycleGraph 4).Adj j (j + 1) := by
        rw [SimpleGraph.cycleGraph_adj]; right; simp
      have hG := f.map_rel_iff.mpr hadj
      rw [hj] at hG
      generalize f (j + 1) = w at hG
      fin_cases w <;>
        simp [MetaMathlibExt.Complexity.NPComplete.DominatingSet.Graph,
          Cslib.Complexity.Karp.edgeGraph] at hG
    · exact not_isIndContained_of_lt _ _ (show 4 < k by omega)
  · fin_cases v
    · exact Or.inl (by decide)
    · exact Or.inr ⟨0, by decide, by
        simp [MetaMathlibExt.Complexity.NPComplete.DominatingSet.Graph,
          Cslib.Complexity.Karp.edgeGraph]⟩
    · exact Or.inr ⟨0, by decide, by
        simp [MetaMathlibExt.Complexity.NPComplete.DominatingSet.Graph,
          Cslib.Complexity.Karp.edgeGraph]⟩
    · exact Or.inl (by decide)

-- A 4-cycle on `{0, 1, 2, 3}` with `K = 2` has a dominating set `{0, 2}` but is not chordal.
private abbrev fourCycle :
    MetaMathlibExt.Complexity.NPComplete.DominatingSet.DominatingSetInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 2)

private theorem fourCycle_rejected :
    dominatingSetChordalGraphsDec (bitEncode fourCycle) = false := by
  classical
  simp only [dominatingSetChordalGraphsDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, hchord, -⟩, -⟩
  apply hchord 4 le_rfl
  refine ⟨⟨⟨id, Function.injective_id⟩, fun {a b} => ?_⟩⟩
  fin_cases a <;> fin_cases b <;>
    simp [MetaMathlibExt.Complexity.NPComplete.DominatingSet.Graph,
      Cslib.Complexity.Karp.edgeGraph, SimpleGraph.cycleGraph_adj] <;> decide

-- Empty graph `n = 0` is rejected (`0 < K ≤ 0` is impossible).
example : dominatingSetChordalGraphsDec
    (bitEncode ((0, [], 0) :
      MetaMathlibExt.Complexity.NPComplete.DominatingSet.DominatingSetInstance)) = false := by
  classical
  simp only [dominatingSetChordalGraphsDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, -, hpos, -⟩, -⟩
  exact absurd hpos (by decide)

-- `K = 0` is malformed.
example : dominatingSetChordalGraphsDec
    (bitEncode ((2, [(0, 1)], 0) :
      MetaMathlibExt.Complexity.NPComplete.DominatingSet.DominatingSetInstance)) = false := by
  classical
  simp only [dominatingSetChordalGraphsDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, -, hpos, -⟩, -⟩
  exact absurd hpos (by decide)

-- `K > n` is malformed.
example : dominatingSetChordalGraphsDec
    (bitEncode ((2, [(0, 1)], 3) :
      MetaMathlibExt.Complexity.NPComplete.DominatingSet.DominatingSetInstance)) = false := by
  classical
  simp only [dominatingSetChordalGraphsDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, -, -, hle⟩, -⟩
  exact absurd hle (by decide)

-- `E = []`, `n = 3`, `K = 3` is accepted (all isolated vertices are selected).
example : dominatingSetChordalGraphsDec
    (bitEncode ((3, [], 3) :
      MetaMathlibExt.Complexity.NPComplete.DominatingSet.DominatingSetInstance)) = true := by
  classical
  simp only [dominatingSetChordalGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨⟨by unfold MetaMathlibExt.Complexity.NPComplete.DominatingSet.WellFormed; decide,
    fun k hk => not_isIndContained_of_lt _ _ (by omega), by decide, by decide⟩,
    Finset.univ, by decide, fun v => Or.inl (Finset.mem_univ v)⟩

-- `E = []`, `n = 3`, `K = 2` is rejected (isolated vertices require `K ≥ n`).
example : dominatingSetChordalGraphsDec
    (bitEncode ((3, [], 2) :
      MetaMathlibExt.Complexity.NPComplete.DominatingSet.DominatingSetInstance)) = false := by
  classical
  simp only [dominatingSetChordalGraphsDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, S, hS, hdom⟩
  have hS' : S.card ≤ 2 := hS
  have hall : ∀ v : Fin 3, v ∈ S := fun v => (hdom v).resolve_right fun ⟨u, _, h⟩ => by
    simp [MetaMathlibExt.Complexity.NPComplete.DominatingSet.Graph,
      Cslib.Complexity.Karp.edgeGraph] at h
  have := Finset.card_le_card (fun v (_ : v ∈ (Finset.univ : Finset (Fin 3))) => hall v)
  simp at this
  omega

-- `P_4` (a chordal graph on 4 vertices) with `K = 1` has no dominating set of size 1.
example : dominatingSetChordalGraphsDec
    (bitEncode ((4, [(0, 1), (1, 2), (2, 3)], 1) :
      MetaMathlibExt.Complexity.NPComplete.DominatingSet.DominatingSetInstance)) = false := by
  classical
  simp only [dominatingSetChordalGraphsDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, S, hS, hdom⟩
  have hS' : S.card ≤ 1 := hS
  obtain ⟨u, hu⟩ : ∃ u : Fin 4, u ∈ S := by
    rcases hdom 0 with h0 | ⟨u, hu, -⟩
    · exact ⟨0, h0⟩
    · exact ⟨u, hu⟩
  have hsub : S = {u} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hu, fun x hx => by
      by_contra hne
      have h2 : 2 ≤ S.card := by
        have := Finset.card_le_card
          (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hu⟩)
        rw [Finset.card_pair hne] at this
        exact this
      omega⟩
  subst hsub
  fin_cases u
  · rcases hdom 3 with h | ⟨w, hw, hadj⟩
    · simp at h
    · rw [Finset.mem_singleton.mp hw] at hadj
      simp [MetaMathlibExt.Complexity.NPComplete.DominatingSet.Graph,
        Cslib.Complexity.Karp.edgeGraph] at hadj
  · rcases hdom 3 with h | ⟨w, hw, hadj⟩
    · simp at h
    · rw [Finset.mem_singleton.mp hw] at hadj
      simp [MetaMathlibExt.Complexity.NPComplete.DominatingSet.Graph,
        Cslib.Complexity.Karp.edgeGraph] at hadj
  · rcases hdom 0 with h | ⟨w, hw, hadj⟩
    · simp at h
    · rw [Finset.mem_singleton.mp hw] at hadj
      simp [MetaMathlibExt.Complexity.NPComplete.DominatingSet.Graph,
        Cslib.Complexity.Karp.edgeGraph] at hadj
  · rcases hdom 0 with h | ⟨w, hw, hadj⟩
    · simp at h
    · rw [Finset.mem_singleton.mp hw] at hadj
      simp [MetaMathlibExt.Complexity.NPComplete.DominatingSet.Graph,
        Cslib.Complexity.Karp.edgeGraph] at hadj

-- Noncanonical binary encoding of `K = 2` (trailing `false` bit `[false]` decodes to `2`)
-- on `n = 2`, `E = []` is still accepted and matched by the NP verifier.
example : dominatingSetChordalGraphsDec
    (delimit (Computability.encodeNat 2) ++ delimit [] ++ [false]) = true := by
  classical
  have hdec :
      bitDecode (α := MetaMathlibExt.Complexity.NPComplete.DominatingSet.DominatingSetInstance)
        (delimit (Computability.encodeNat 2) ++ delimit [] ++ [false]) = some (2, [], 2) := by
    rfl
  simp only [dominatingSetChordalGraphsDec, hdec, decide_eq_true_eq]
  exact ⟨⟨by unfold MetaMathlibExt.Complexity.NPComplete.DominatingSet.WellFormed; decide,
    fun k hk => not_isIndContained_of_lt _ _ (by omega), by decide, by decide⟩,
    Finset.univ, by decide, fun v => Or.inl (Finset.mem_univ v)⟩

-- Duplicate / reversed edges are malformed.
example : dominatingSetChordalGraphsDec
    (bitEncode ((2, [(0, 1), (1, 0)], 1) :
      MetaMathlibExt.Complexity.NPComplete.DominatingSet.DominatingSetInstance)) = false := by
  classical
  simp only [dominatingSetChordalGraphsDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨hwf, -⟩, -⟩
  exact absurd hwf (by unfold MetaMathlibExt.Complexity.NPComplete.DominatingSet.WellFormed; decide)

-- Undecodable bitstring is rejected.
example : dominatingSetChordalGraphsDec [true] = false := by
  have hd : bitDecode (α := MetaMathlibExt.Complexity.NPComplete.DominatingSet.DominatingSetInstance)
      [true] = none := rfl
  simp [dominatingSetChordalGraphsDec, hd]

-- Extract the NP verifier and test both accepted and non-chordal rejected instances.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode triPlusIso).length ∧
      R (bitEncode triPlusIso, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode fourCycle).length →
      R (bitEncode fourCycle, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := dominatingSetChordalGraphs_mem_NP
  refine ⟨p, R, hR, (h _).mp triPlusIso_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode fourCycle, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [fourCycle_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.DominatingSetChordalGraphsMemNP
