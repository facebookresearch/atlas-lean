/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.AcceptedPromotion
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact transitions for original conflicts. Only actual selections determine the new
grade; every remaining slot must be live. Different old witnesses are not identified. -/

@[expose] public section

namespace FourFiveColouring

namespace StratumAdvance

open Finset FiniteNibble MarkedTriangleIncidence AlternatingSquare TrackedRows StratumTransfer

/-- **Rows transferred from a specified grade.** From the initial grade-$j$ stratum take rows with
exactly $l$ slots in the new selection $N$ and every remaining slot in the next available set $L$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
noncomputable def moved {V C : Type*} [DecidableEq V] [DecidableEq C]
    (B M H N L : Finset (Label V C))
    (e : Label V C) (j l : ℕ) := (stratum B M H e j).filter fun U =>
  ((slots e M U) ∩ N).card = l ∧ slots e M U \ N ⊆ L

/-- **Exact partition of the next stratum.** If both the new selection and next available set lie
in the old available family, the next grade-$k$ count equals the sum over $0\leq j\leq k$ of the
old grade-$j$ rows transferred with $k-j$ new slots.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem recurrence {V C : Type*} [DecidableEq V] [DecidableEq C] (B M H N L : Finset (Label V C))
    (hN : N ⊆ H) (hL : L ⊆ H) (e : Label V C) (k : ℕ) :
    (stratum B (M ∪ N) L e k).card = ∑ j ∈ range (k + 1), (moved B M H N L e j (k-j)).card := by
  classical
  let old (U : Finset (Label V C)) := ((U.erase e) ∩ M).card
  let T := slots e M
  have split (U : Finset (Label V C)) : ((U.erase e) ∩ (M ∪ N)).card = old U + (T U ∩ N).card := by
    have eq : (U.erase e) ∩ (M ∪ N) = ((U.erase e) ∩ M) ∪ (T U ∩ N) := by
      ext x; simp only [T,slots,mem_inter,mem_union,mem_sdiff]; tauto
    have dis : Disjoint ((U.erase e) ∩ M) (T U ∩ N) := disjoint_left.mpr fun _ a b =>
      (mem_sdiff.mp (mem_inter.mp b).1).2 (mem_inter.mp a).2
    rw [eq,card_union_of_disjoint dis]
  have rest (U : Finset (Label V C)) : slots e (M ∪ N) U = T U \ N := by
    ext x; simp [T,slots]; tauto
  let R := stratum B (M ∪ N) L e k
  have classify (U : Finset (Label V C)) (hU : U ∈ R) : old U ≤ k := by
    have h := (mem_filter.mp hU).2.2.1; rw [split] at h; omega
  rw [card_eq_sum_card_fiberwise (f := old) (s := R) (t := range (k+1))
    (fun U hu => mem_range.mpr (Nat.lt_succ_of_le (classify U hu)))]
  refine sum_congr rfl fun j hj => congrArg card ?_
  ext U
  constructor
  · intro h
    obtain ⟨hr,ho⟩ := mem_filter.mp h
    obtain ⟨hB,he,hn,hnext⟩ := mem_filter.mp hr
    rw [split] at hn
    rw [rest] at hnext
    have prev : T U ⊆ H := by
      intro x hx
      by_cases hh : x ∈ N
      · exact hN hh
      · exact hL (hnext (mem_sdiff.mpr ⟨hx,hh⟩))
    have hc : (T U ∩ N).card = k - j := by omega
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hB,he,ho,prev⟩,hc,hnext⟩
  · intro h
    obtain ⟨hI,hn,hl⟩ := mem_filter.mp h
    obtain ⟨hB,he,hgrade,_⟩ := mem_filter.mp hI
    have hle := mem_range.mp hj
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hB,he,?_,rest U ▸ hl⟩,hgrade⟩
    rw [split]
    change old U = j at hgrade
    change (T U ∩ N).card = k-j at hn
    omega

/-- **Identifying rows that keep their grade.** If $N\cap L=\varnothing$ for the new selection and
live set, the rows transferred with zero new slots are exactly the original rows at that grade
whose entire slot sets lie in $L$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem stay {V C : Type*} [DecidableEq V] [DecidableEq C] (B M H N L : Finset (Label V C))
    (dis : Disjoint N L) (e : Label V C) (j : ℕ) : moved B M H N L e j 0 =
      (stratum B M H e j).filter (fun U => slots e M U ⊆ L) := by
  classical
  apply Finset.ext
  intro U
  simp only [moved,mem_filter]
  refine and_congr_right fun _ => ?_
  let T := slots e M U
  constructor
  · rintro ⟨hc,sub⟩ x hx
    by_cases hn : x ∈ N
    · exact (notMem_empty x ((card_eq_zero.mp hc) ▸ mem_inter.mpr ⟨hx,hn⟩)).elim
    · exact sub (mem_sdiff.mpr ⟨hx,hn⟩)
  · intro h
    have hd : Disjoint T N := dis.symm.mono_left h
    exact ⟨card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp hd),sdiff_subset.trans h⟩

/-- **Identifying the one-slot transfer.** When new and surviving labels are disjoint, the number
of grade-$j$ rows transferred with one new slot equals the sum over those original rows of the
number of accepted marks with all siblings surviving.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem one {V C : Type*} [DecidableEq V] [DecidableEq C] (B M H N L : Finset (Label V C))
    (dis : Disjoint N L) (e : Label V C) (j : ℕ) : (moved B M H N L e j 1).card =
      ∑ U ∈ stratum B M H e j, (promoted (slots e M U) N L).card := by
  classical
  have localEq (T : Finset (Label V C)) : (promoted T N L).card =
      if (T ∩ N).card = 1 ∧ T \ N ⊆ L then 1 else 0 := by
    have yes {g : Label V C} (hg : g ∈ promoted T N L) : T ∩ N = {g} ∧ T \ N ⊆ L := by
      obtain ⟨hm,sub⟩ := mem_filter.mp hg
      constructor
      · apply eq_singleton_iff_unique_mem.mpr ⟨hm,?_⟩
        intro x hx
        by_contra hn
        exact disjoint_left.mp dis (mem_inter.mp hx).2
          (sub (mem_erase.mpr ⟨hn,(mem_inter.mp hx).1⟩))
      · intro x hx
        exact sub (mem_erase.mpr ⟨fun h => (mem_sdiff.mp hx).2 (h ▸ (mem_inter.mp hm).2),
          (mem_sdiff.mp hx).1⟩)
    split
    · rename_i h
      obtain ⟨g,eq⟩ := card_eq_one.mp h.1
      have hg : g ∈ T ∩ N := eq ▸ mem_singleton_self _
      have mem : g ∈ promoted T N L := by
        refine mem_filter.mpr ⟨hg,fun x hx => h.2 (mem_sdiff.mpr ⟨(mem_erase.mp hx).2,?_⟩)⟩
        exact fun hn => (mem_erase.mp hx).1
          (mem_singleton.mp (eq ▸ mem_inter.mpr ⟨(mem_erase.mp hx).2,hn⟩))
      exact card_eq_one.mpr ⟨g,Subset.antisymm ((filter_subset ..).trans_eq eq)
        (singleton_subset_iff.mpr mem)⟩
    · rename_i h
      exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun g hg =>
        h ⟨(yes hg).1 ▸ card_singleton g,(yes hg).2⟩)
  simp_rw [localEq]
  simp only [moved,sum_boole,Nat.cast_id]

/-- **Selection and survival are disjoint subfamilies.** If $A$ is contained in the available
family $H$, both the accepted selection $N$ and next live set $L$ are contained in $H$ and $N\cap
L=\varnothing$, for any old matching data and dummy deletions.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem step_inputs {E V : Type*} [DecidableEq E] (s : E → Finset V) (F : Finset (Finset E))
    (M H A Z : Finset E) (hA : A ⊆ H) :
    let N := accepted s F M A
    let L := live s F M H N Z
    N ⊆ H ∧ L ⊆ H ∧ Disjoint N L := by
  classical
  intro N L
  refine ⟨(accepted_subset ..).trans hA,?_,?_⟩
  · intro f hf; simp only [L,live,mem_filter,mem_sdiff] at hf; exact hf.1.1
  · apply disjoint_left.mpr
    intro f hn hf; simp only [L,live,mem_filter] at hf; exact hf.2.1 hn

end StratumAdvance

attribute [inherit_doc StratumAdvance.moved] StratumAdvance.moved.eq_1

end FourFiveColouring
