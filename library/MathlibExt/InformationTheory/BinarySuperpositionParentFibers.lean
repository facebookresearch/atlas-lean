/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic

/-!
# Fibers of binary two-parent addition

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.3, pp. 132–133; §5.5, Problem 5.4, pp. 160–161. Vadhan defines codewords
and describes linear codes. The coordinate-sum observation and identifiability criterion are
proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.BinarySuperpositionParentFibers
open Finset
open scoped symmDiff
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Ordinary coordinate sums of two binary words.** Represent a word by its
one positions. Their intersection records sum two and their union records positive
sum. This is strictly more information than the XOR alone in general.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.3, pp. 132–133; §5.5, Problem 5.4, pp. 160–161. Vadhan describes binary
codes and linearity over the binary field. The two-parent sum report is specified here. -/
def report (x y : Finset I) := (x ∩ y,x ∪ y)

omit [Fintype I] in
private theorem same (x y z : Finset I) : report (x ∆ z) (y ∆ z)=report x y ↔ z ⊆ x ∆ y := by
  simp only [report,Prod.mk.injEq,Finset.ext_iff,mem_inter,mem_union,mem_symmDiff]; constructor
  · rintro ⟨one,two⟩ i hi; specialize one i; specialize two i; rw [mem_symmDiff]; tauto
  · intro sub; constructor <;> intro i <;>
      have h := fun hz ↦ mem_symmDiff.mp (sub (x := i) hz) <;> tauto

/-- **All ordered parents and the unordered identification criterion.** Let a finite
binary code contain zero and be closed under XOR. Given two codewords $x,y$, every ordered
explanation of their ordinary coordinate sum is a simultaneous XOR translate of both
parents by a unique codeword supported where they differ. Thus the ordered list size
is exactly the count of those supported codewords. Every report recovers its unordered
pair of codewords exactly if and only if any two nonzero codewords have intersecting
supports. The two input words may coincide.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.3, pp. 132–133; §5.5, Problem 5.4, pp. 160–161. Vadhan treats binary
linear codes. The superposition report, exact fiber and criterion for identifying two parents are
proved here. -/
theorem parents (C : Finset (Finset I)) (zero : ∅ ∈ C) (add : ∀ x ∈ C, ∀ y ∈ C, x ∆ y ∈ C) :
    (∀ x ∈ C,∀ y ∈ C,#{p : Finset I × Finset I | p.1 ∈ C ∧ p.2 ∈ C ∧ report p.1 p.2=report x y}=
      #{z ∈ C | z ⊆ x ∆ y}) ∧
      ((∀ x ∈ C,∀ y ∈ C,∀ a ∈ C,∀ b ∈ C,report a b=report x y →
        (a=x ∧ b=y) ∨ (a=y ∧ b=x)) ↔ ∀ u ∈ C,∀ v ∈ C,u.Nonempty → v.Nonempty → ¬Disjoint u v) := by
  classical
  have cancel (x z : Finset I) : x ∆ (x ∆ z)=z := by simp
  have common (x y a b : Finset I) (eq : report a b=report x y) : b=y ∆ (x ∆ a) := by
    have l := congrArg Prod.fst eq; have h := congrArg Prod.snd eq
    ext i; have ll := (Finset.ext_iff.mp l) i; have hh := (Finset.ext_iff.mp h) i
    simp only [report,mem_inter,mem_union,mem_symmDiff] at ll hh ⊢; tauto
  have witness (x y a b : Finset I) (eq : report a b=report x y) : x ∆ a ⊆ x ∆ y := by
    apply (same x y (x ∆ a)).mp; rw [cancel,← common x y a b eq,eq]
  constructor
  · intro x hx y hy; symm
    apply card_bij (fun z _ ↦ (x ∆ z,y ∆ z))
    · intro z hz; obtain ⟨mem,sub⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_univ _,add _ hx _ mem,add _ hy _ mem,(same x y z).mpr sub⟩
    · intro z _ u _ eq; have e := congrArg Prod.fst eq; simpa only [cancel] using congrArg (x ∆ ·) e
    · intro ⟨a,b⟩ h; obtain ⟨_,ha,hb,eq⟩ := mem_filter.mp h
      exact ⟨x ∆ a,mem_filter.mpr ⟨add _ hx _ ha,witness _ _ _ _ eq⟩,
        Prod.ext (cancel ..) (common x y a b eq).symm⟩
  · constructor
    · intro sep u hu v hv nu nv dis; have eq : report u v=report ∅ (u ∆ v) := by
        apply Prod.ext
        · change u ∩ v=∅ ∩ _; rw [disjoint_iff_inter_eq_empty.mp dis,empty_inter]
        · change u ∪ v=∅ ∪ _; rw [empty_union]; ext i
          have impossible (hu : i ∈ u) (hv : i ∈ v) := disjoint_left.mp dis hu hv
          simp only [mem_union,mem_symmDiff]; tauto
      rcases sep _ zero _ (add _ hu _ hv) _ hu _ hv eq with ⟨h,_⟩|⟨_,h⟩
      · exact nu.ne_empty h
      · exact nv.ne_empty h
    · intro inter x hx y hy a ha b hb eq
      let z := x ∆ a; let t := (x ∆ y) ∆ z
      have zc : z ∈ C := add _ hx _ ha; have tc : t ∈ C := add _ (add _ hx _ hy) _ zc
      have sub : z ⊆ x ∆ y := witness _ _ _ _ eq
      have dis : Disjoint z t := by
        apply disjoint_left.mpr; intro i hz ht
        rcases mem_symmDiff.mp ht with h|h
        · exact h.2 hz
        · exact h.2 (sub hz)
      have empty : z=∅ ∨ t=∅ := by
        by_contra! h; exact inter z zc t tc h.1 h.2 dis
      have ca := cancel x a; have cb := common x y a b eq
      change x ∆ z=a at ca; change b=y ∆ z at cb
      rcases empty with h|h
      · have emp (w : Finset I) : w ∆ ∅=w := by ext j; simp [mem_symmDiff]
        left; rw [h,emp] at ca cb; exact ⟨ca.symm,cb⟩
      · have whole : x ∆ y=z := symmDiff_eq_empty.mp h
        rw [← whole,cancel] at ca; right; refine ⟨ca.symm,?_⟩
        rw [cb,← whole,symmDiff_comm x y,cancel]


end MathlibExt.InformationTheory.BinarySuperpositionParentFibers
