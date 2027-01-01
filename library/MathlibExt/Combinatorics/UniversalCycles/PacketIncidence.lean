/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.RelativeCliques
public import MathlibExt.Combinatorics.UniversalCycles.NeutralPacket
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Aggregate incidence bounds for the actual repair words
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Word count on a bounded alphabet.** If forward windows are disjoint across simple
words of positive rank and positive length, all supported on $S$, then the number of
words is at most $2^{|S|}$. No disjointness of their half-swapped windows is needed.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link decompositions;
coarse finite word bound)][glockJoosKuhnOsthus2020]. -/
public theorem disjoint_word_count {V : Type*} [DecidableEq V] {r q : ℕ} (hr : 0 < r) (hq : 0 < q)
    (S : Finset V) (C : Finset (Fin (r + q - 1) ↪ V))
    (sep : (↑C : Set (Fin (r + q - 1) ↪ V)).PairwiseDisjoint (pathCopy r q))
    (sub : ∀ w ∈ C, Finset.univ.image w ⊆ S) : C.card ≤ 2 ^ S.card := by
  classical
  let F := C.biUnion (pathCopy r q)
  have size : F.card = C.card * q := by
    rw [Finset.card_biUnion sep, Finset.sum_congr rfl (fun w _ ↦ card_path_copy hr w)]
    simp
  have inc : F ⊆ S.powerset := by
    intro s hs; obtain ⟨w,hw,hit⟩ := Finset.mem_biUnion.mp hs
    exact Finset.mem_powerset.mpr ((path_window_support _ hit).1.trans (sub w hw))
  exact (Nat.le_mul_of_pos_right _ hq).trans (size ▸ (Finset.card_le_card inc).trans_eq
    (Finset.card_powerset S))

/-- **Counting tested elements across disjoint packets.** For each packet $i$ and side $z$, let
$C_{i,z}$ contain at most $c$ elements of any type with a decidable test. For a fixed $s$, assume
that a passing element in $C_{i,z}$ implies some edge of $E_i$ contains $s$. If the $E_i$ are
pairwise disjoint and at most $D$ edges of their union contain $s$, the sum of passing counts
over all packets and both sides is at most $2cD$. The test can be applied to words, but neither
word containment nor an opposite operation is a premise.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link incidence; packet
multiplicity accounting)][glockJoosKuhnOsthus2020]. -/
public theorem packet_row_multiplicity {V I W : Type*} [DecidableEq V] [Fintype I]
    (E : I → Finset (Finset V)) (sep : ∀ i j, i ≠ j → Disjoint (E i) (E j))
    (C : I → Bool → Finset W) (c D : ℕ) (cap : ∀ i z, (C i z).card ≤ c)
    (s : Finset V) (test : W → Prop) [DecidablePred test]
    (hit : ∀ i z, ∀ w ∈ C i z, test w → ∃ e ∈ E i, s ⊆ e)
    (deg : ((Finset.univ.biUnion E).filter (s ⊆ ·)).card ≤ D) :
    (∑ i, ∑ z, ((C i z).filter test).card) ≤ 2 * c * D := by
  classical
  let active := Finset.univ.filter fun i ↦ ∃ e ∈ E i, s ⊆ e
  have find (i : ↥active) := (Finset.mem_filter.mp i.property).2
  choose f member contains using find
  have count : active.card ≤ D := by
    rw [← Fintype.card_coe, ← Finset.card_univ]
    apply le_trans _ deg
    exact Finset.card_le_card_of_injOn f (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨i.val,Finset.mem_univ _,member i⟩,contains i⟩) (fun i _ j _ eq ↦ Subtype.ext (by
        by_contra ne; exact Finset.disjoint_left.mp (sep _ _ ne) (member i) (eq.symm ▸ member j)))
  have charge (i : I) : (∑ z, ((C i z).filter test).card) ≤ if i ∈ active then 2*c else 0 := by
    split_ifs with live
    · calc
        _ ≤ ∑ _z : Bool, c := Finset.sum_le_sum fun z _ ↦
          (Finset.card_filter_le ..).trans (cap i z)
        _ = 2 * c := by simp
    · have empty (z) : (C i z).filter test = ∅ := Finset.filter_eq_empty_iff.mpr (fun w hw ok ↦
        live (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit i z w hw ok⟩))
      simp [empty]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ charge i)).trans
  simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const]
  exact (Nat.mul_comm ..).le.trans (Nat.mul_le_mul_left _ count)

end MathlibExt.Combinatorics.UniversalCycles
