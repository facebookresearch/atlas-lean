/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MinimumTSpanner.Emission
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Karp.SubsetSumCorrect

/-!
# SAT reduces to MINIMUM t-SPANNER

Compose the reductions through CLIQUE, INDEPENDENT-SET and VERTEX-COVER with the
construction in `MinimumTSpanner.Cover`. Exact-size vertex covers and covers of size
at most the budget agree for budgets at most the vertex count. Larger budgets are
rejected, as are malformed inputs to the vertex-cover decision problem.

## References

* D. Peleg and A. A. Schäffer, *Graph spanners*, Journal of Graph Theory 13(1) (1989),
  99–116, doi:10.1002/jgt.3190130114 (stretch two) (not read; unverified).
* L. Cai, *NP-completeness of minimum spanner problems*, Discrete Applied Mathematics
  48(2) (1994), 187–194, doi:10.1016/0166-218X(94)90073-6 (fixed stretch at least two)
  (not read; unverified).
* R. Ahmed, G. Bodwin, F. Darabi Sahneh, K. Hamm, M. J. Latifi Jebelli, S. Kobourov and
  R. Spence, *Graph spanners: A tutorial review*, Computer Science Review 37 (2020),
  100253, doi:10.1016/j.cosrev.2020.100253 (arXiv:1909.03152), Section 3.1
  (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumTSpanner

open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect
open MetaMathlibExt.BitstringEncoding Reduction

variable {n k : ℕ} {bs : List Bool}

private theorem listed_iff (hl : bs.length = (pairs n).length) (e : ℕ × ℕ) :
    e ∈ edgesOfBits n bs ↔ ∃ (i : ℕ) (hi : i < (pairs n).length),
      (pairs n)[i] = e ∧ bs.getD i false = true := by
  rw [edgesOfBits, markedEdges, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, he⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have hm : i < (pairs n).length := by simpa [hl] using hi
    have hb : i < bs.length := by omega
    rw [List.getElem_zip] at he
    refine ⟨i, hm, ?_⟩
    rw [List.getD_eq_getElem _ _ hb]
    change (if bs[i] then some (pairs n)[i] else none) = some e at he
    split at he
    · exact ⟨Option.some.inj he, by assumption⟩
    · contradiction
  · rintro ⟨i, hi, rfl, hb⟩
    rw [List.getD_eq_getElem _ _ (by omega)] at hb
    exact ⟨((pairs n)[i], true), List.mem_iff_getElem.mpr
      ⟨i, by simpa [hl] using hi, by rw [List.getElem_zip, hb]⟩, rfl⟩

private theorem cover_iff (hl : bs.length = (pairs n).length) (hk : k ≤ n) :
    (∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bs).IsVertexCover (s : Set (Fin n))) ↔
      Covered n k (edgesOfBits n bs) := by
  constructor
  · rintro ⟨s, hc, hs⟩
    refine ⟨s.image Fin.val, ?_, Finset.card_image_le.trans hc.le, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact i.isLt
    · intro e he
      obtain ⟨i, hi, rfl, hb⟩ := (listed_iff hl e).mp he
      exact (isVertexCover_toGraph_iff hl (S := s.image Fin.val)
        (by intro x; simp [Fin.val_inj])).mp hs i hi hb
  · rintro ⟨S, _, hc, hs⟩
    let s := Finset.univ.filter fun i : Fin n => i.val ∈ S
    have hsub : s.image Fin.val ⊆ S := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp ha).2
    have hcard : s.card ≤ k := by
      rw [← Finset.card_image_of_injective s Fin.val_injective]
      exact (Finset.card_le_card hsub).trans hc
    obtain ⟨u, hsu, hu⟩ := Finset.exists_superset_card_eq hcard (by simpa using hk)
    refine ⟨u, hu, ?_⟩
    have hcov : (toGraph n bs).IsVertexCover (s : Set (Fin n)) := by
      apply (isVertexCover_toGraph_iff hl (S := S) (by simp [s])).mpr
      intro i hi hb
      exact hs _ ((listed_iff hl _).mpr ⟨i, hi, rfl, hb⟩)
    exact fun _ _ ha => (hcov ha).imp (fun h => hsu h) (fun h => hsu h)

/-- The conversion preserves the exact-size vertex-cover decision on every input, including
incomplete headers, truncated and overlong matrices, and budgets outside the vertex range. -/
public theorem vertexCoverDec_eq_minimumTSpannerDec (s : ℕ) (x : List Bool) :
    vertexCoverDec x = minimumTSpannerDec (s + 2) (convertCover s x) := by
  have bad : minimumTSpannerDec (s + 2) [] = false := rfl
  cases hx : decodeKG x with
  | none =>
    rw [convertCover, hx]
    exact (kgDec_of_decodeKG_eq_none hx).trans bad.symm
  | some v =>
    obtain ⟨k, n, bits⟩ := v
    rw [decodeKG_eq_some_iff.mp hx, Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true]
    by_cases hl : bits.length = (pairs n).length
    · by_cases hk : n < k
      · simp only [convertCover, decodeKG_encodeKG, hl, hk, ↓reduceIte, bad, true_and,
          Bool.false_eq_true, iff_false]
        rintro ⟨u, hu, -⟩
        have : u.card ≤ n := by simpa using u.card_le_univ
        omega
      · have hb (e : ℕ × ℕ) (he : e ∈ edgesOfBits n bits) : e.1 < e.2 ∧ e.2 < n := by
          obtain ⟨i, hi, rfl, _⟩ := (listed_iff hl _).mp he
          exact mem_pairs.mp (List.getElem_mem hi)
        simp only [convertCover, decodeKG_encodeKG, hl, hk, ↓reduceIte, true_and,
          minimumTSpannerDec, bitDecode_bitEncode, decide_eq_true_eq]
        exact (cover_iff hl (le_of_not_gt hk)).trans (target_iff s n k _ hb).symm
    · simp [convertCover, hl, bad]

/-- **SAT reduces to MINIMUM t-SPANNER for every fixed `t ≥ 2`.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Peleg and Schäffer (1989) for `t = 2` (not read; unverified);
Cai (1994) for every fixed `t ≥ 2` (not read; unverified); Ahmed et al. (2020), Section 3.1
(not read; unverified). -/
public theorem satDec_polyManyOneRed_minimumTSpanner (t : ℕ) (_ht : 2 ≤ t) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (minimumTSpannerDec t) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le _ht
  rw [Nat.add_comm 2]
  exact ((satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    indSetDec_polyManyOneRed_vertexCoverDec).trans
      ⟨convertCover s, poly_convertCover s, vertexCoverDec_eq_minimumTSpannerDec s⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumTSpanner
