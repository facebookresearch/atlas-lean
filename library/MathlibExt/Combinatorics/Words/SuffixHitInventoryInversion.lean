/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Longest-match buckets and inversion on a dictionary's suffix forest -/

@[expose] public section
namespace SuffixLedger
open Finset

/-- **Endpoint hit counts include each queried endpoint whose text ends in the given pattern.**
The texts may be all prefixes of a single long word, or any other finite indexed family.
Identical texts at different indices contribute separately.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, substrings and suffixes, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
suffixes of words. Defined here. -/
def hits {A I : Type*} [DecidableEq A] [Fintype I] (text : I → List A) (p : List A) :=
  (univ.filter (fun i => decide (p <:+ text i))).card

/-- **An immediate child is a strictly longer dictionary suffix extension with no intermediate.**
The suffix relation orders patterns by how many earlier letters are included. A child
need not have length just one greater than its parent.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, substrings and suffixes, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the suffix relation. Defined here. -/
abbrev Child {A : Type*} (D : Finset (List A)) (p q : List A) :=
  q ∈ D ∧ p <:+ q ∧ p≠q ∧ ∀ z ∈ D,p <:+ z → z <:+ q → z=p ∨ z=q

/-- **Hits invert to exact longest matches by subtracting immediate child hit counts.** For a finite
dictionary containing the empty word, every endpoint has a unique longest matching suffix. For each
dictionary pattern, the aggregate count sums the longest-match buckets of the dictionary patterns
that end in it. Its exact bucket plus all its immediate children's aggregate counts gives precisely
its own aggregate count. Thus sibling branches never double-count an endpoint.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, substrings and suffixes, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
suffixes and substrings. Proved here. -/
theorem inversion {A I : Type*} [DecidableEq A] [Fintype I] (D : Finset (List A)) (nilD : [] ∈ D)
    (text : I → List A) :
    ∃ last : I → List A, (∀ i,last i ∈ D ∧ last i <:+ text i ∧
      ∀ p ∈ D,p <:+ text i ↔ p <:+ last i) ∧
    ∀ p ∈ D,let bin := fun q => (univ.filter (fun i => last i=q)).card
      hits text p=(∑ q ∈ D.filter (fun q => decide (p <:+ q)),bin q) ∧
      hits text p=bin p+∑ q ∈ D,if Child D p q then hits text q else 0 := by
  classical
  have chain {a b w : List A} (aw : a <:+ w) (bw : b <:+ w) (h : a.length≤b.length) : a <:+ b := by
    have aa := List.suffix_iff_eq_drop.mp aw; have bb := List.suffix_iff_eq_drop.mp bw
    have d : w.length-a.length=(w.length-b.length)+(b.length-a.length) := by
      have := bw.length_le; omega
    conv_lhs => rw [aa,d,←List.drop_drop,←bb]
    exact List.drop_suffix ..
  have max (i : I) : ∃ z ∈ D,z <:+ text i ∧ ∀ p ∈ D,p <:+ text i → p <:+ z := by
    let S := D.filter (fun p => decide (p <:+ text i))
    have non : S.Nonempty := ⟨[],by simp [S,nilD]⟩
    obtain ⟨z,m,g⟩ := exists_max_image S List.length non
    obtain ⟨zD,zw⟩ := mem_filter.mp m; have h := of_decide_eq_true zw
    exact ⟨z,zD,h,fun p pm s => chain s h (g p (mem_filter.mpr ⟨pm,decide_eq_true s⟩))⟩
  choose last mem suff mx using max
  have key (i : I) (p : List A) (m : p ∈ D) : p <:+ text i ↔ p <:+ last i :=
    ⟨mx i p m,fun h => h.trans (suff i)⟩
  refine ⟨last,fun i => ⟨mem i,suff i,key i⟩,?_⟩; intro p pm bin
  let proper := fun q => p <:+ q ∧ p≠q
  have uniqueChild (z) (zm : z ∈ D) (pz : proper z) : ∃! q,Child D p q ∧ q <:+ z := by
    let B := D.filter (fun q => proper q ∧ q <:+ z)
    have non : B.Nonempty := ⟨z,by simp [B,zm,pz]⟩
    obtain ⟨q,m,min⟩ := exists_min_image B List.length non
    obtain ⟨qD,⟨⟨pq,ne⟩,qz⟩⟩ := mem_filter.mp m
    have child : Child D p q := by
      refine ⟨qD,pq,ne,?_⟩; intro u uD pu uq; by_cases e : u=p
      · exact Or.inl e
      · right; apply uq.eq_of_length; apply Nat.le_antisymm uq.length_le
        exact min u (mem_filter.mpr ⟨uD,⟨pu,Ne.symm e⟩,uq.trans qz⟩)
    refine ⟨q,⟨child,qz⟩,?_⟩; rintro u ⟨cu,uz⟩
    have qu := chain qz uz (min u (mem_filter.mpr ⟨cu.1,⟨cu.2.1,cu.2.2.1⟩,uz⟩))
    exact ((cu.2.2.2 q qD pq qu).resolve_left (Ne.symm ne)).symm
  let R := D.filter (fun q => Child D p q)
  let E := (univ : Finset I).filter (fun i => p <:+ text i)
  let Z := (univ : Finset I).filter (fun i => last i=p)
  let H (q : List A) := (univ : Finset I).filter (fun i => q <:+ text i)
  have cover : E=Z ∪ R.biUnion H := by
    ext i; simp only [E,Z,H,R,mem_filter,mem_univ,true_and,mem_union,mem_biUnion]; constructor
    · intro h; by_cases eq : last i=p
      · exact Or.inl eq
      · obtain ⟨q,⟨c,ql⟩,_⟩ := uniqueChild (last i) (mem i) ⟨(key i p pm).1 h,Ne.symm eq⟩
        exact Or.inr ⟨q,⟨c.1,c⟩,ql.trans (suff i)⟩
    · rintro (eq|⟨q,⟨_,c⟩,qh⟩); · exact eq ▸ suff i
      exact c.2.1.trans qh
  constructor
  · have h := sum_card_fiberwise_eq_card_filter (univ : Finset I)
        (D.filter (fun q => decide (p <:+ q))) last
    symm; simpa [hits,bin,mem,←key _ p pm] using h
  · have dis : Disjoint Z (R.biUnion H) := by
      apply disjoint_left.mpr; intro i m h; obtain ⟨q,c,ih⟩ := mem_biUnion.mp h
      obtain ⟨_,ch⟩ := mem_filter.mp c; have qq := (key i q ch.1).1 ((mem_filter.mp ih).2)
      rw [(mem_filter.mp m).2] at qq
      exact ch.2.2.1 (ch.2.1.eq_of_length (Nat.le_antisymm ch.2.1.length_le qq.length_le))
    have distinct : (↑R : Set (List A)).PairwiseDisjoint H := by
      intro q mq u mu ne; apply disjoint_left.mpr; intro i qi ui
      have cq := (mem_filter.mp mq).2; have cu := (mem_filter.mp mu).2
      have ql := (key i q cq.1).1 (mem_filter.mp qi).2
      have ul := (key i u cu.1).1 (mem_filter.mp ui).2
      have pz : proper (last i) := ⟨cq.2.1.trans ql,by
        intro e; rw [←e] at ql
        exact cq.2.2.1 (cq.2.1.eq_of_length (Nat.le_antisymm cq.2.1.length_le ql.length_le))⟩
      exact ne ((uniqueChild _ (mem i) pz).unique ⟨cq,ql⟩ ⟨cu,ul⟩)
    change E.card=Z.card+_
    rw [cover,card_union_of_disjoint dis,card_biUnion distinct,Finset.sum_filter]
    simp [H,hits]

end SuffixLedger
