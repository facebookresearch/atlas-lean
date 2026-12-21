/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Hyperspace.PixleyRoySchreier
import Mathlib.Tactic

open Set Function Filter Topology TopologicalSpace PixleyRoy
open scoped OnePoint CantorBendixson

namespace PixleyRoyTest

attribute [local instance] PixleyRoy.topology

-- The singleton family of the convergent sequence is Vietoris compact but NOT PR compact.
example : IsCompact (range (fun x : OnePoint ℕ ↦ ({x} : Compacts (OnePoint ℕ)))) ∧
    ¬ IsCompact (range (fun x : OnePoint ℕ ↦ ({x} : Finset (OnePoint ℕ)))) := by
  classical
  refine ⟨isCompact_range Compacts.continuous_singleton,fun hc ↦ ?_⟩
  have disc : IsDiscrete (range (fun x : OnePoint ℕ ↦ ({x} : Finset (OnePoint ℕ)))) := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr; rintro _ ⟨x,rfl⟩
    refine ⟨{F : Finset (OnePoint ℕ) | x ∈ F},fun _ h ↦ ⟨univ,isOpen_univ,subset_univ _,
      fun _ h' ↦ h'.1 h⟩,?_⟩
    ext F; constructor
    · rintro ⟨_,_⟩; grind
    · rintro rfl; exact ⟨Finset.mem_singleton_self x,mem_range_self x⟩
  exact (infinite_range_of_injective (f := fun x : OnePoint ℕ ↦ ({x} : Finset _))
    (fun _ _ h ↦ Finset.singleton_injective h)) (hc.finite disc)

-- For uncountably many discrete labels, the anchored family of supports of size ≤ 1 is
-- uncountable and compact. Its first derivative consists of its anchor alone.
example {D : Type*} [TopologicalSpace D] [DiscreteTopology D] [Uncountable D] :
    let f := id (α := Finset D → Finset (OnePoint D)) Finset.insertNone
    let K := f '' {s : Finset D | s.card ≤ 1}
    IsCompact K ∧ ¬K.Countable ∧ Kᵈ[1] = {f ∅} ∧ Kᵈ[2] = ∅ := by
  classical
  let f := id (α := Finset D → Finset (OnePoint D)) Finset.insertNone
  let K := f '' {s : Finset D | s.card ≤ 1}
  have fin (B : Set D) (inf : B.Infinite) : ∃ t : Finset D, (t : Set D) ⊆ B ∧ ¬ t.card ≤ 1 := by
    obtain ⟨t,sub,h⟩ := inf.exists_subset_card_eq 2; exact ⟨t,sub,by omega⟩
  have hc := (hereditary_compact {s : Finset D | s.card ≤ 1}
    (fun e ht ↦ (Finset.card_le_card e).trans ht)).mpr fin
  have hc' : ¬K.Countable := by
    intro c; let g (d : D) : K := ⟨f {d},⟨{d},by simp,rfl⟩⟩
    have inj : Injective g := fun _ _ h ↦ Finset.singleton_injective
      (Finset.insertNone.injective (congrArg Subtype.val h))
    have : Countable K := c.to_subtype; exact (not_countable (α := D)) (inj.countable)
  have one : Kᵈ[1] = {f ∅} := by
    rw [show (1 : Ordinal) = 0+1 by simp,iteratedDerivedSet_succ,iteratedDerivedSet_zero]
    ext F; constructor
    · rintro ⟨hp,⟨s,hs,rfl⟩⟩; by_contra ne
      have pos : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun e ↦ ne (congrArg f e))
      have hub : {t : Finset (OnePoint D) | f s ⊆ t} ∈ 𝓝 (f s) := (neighborhood _ _).mpr
        ⟨univ,isOpen_univ,subset_univ _,fun _ h ↦ h.1⟩
      obtain ⟨_,⟨le,⟨t,ht,rfl⟩⟩,diff⟩ := accPt_iff_nhds.mp hp _ hub
      have st : s < t := (Finset.insertNone.le_iff_le.mp le).lt_of_ne (fun h ↦ diff (congrArg f h.symm))
      have hl := Finset.card_lt_card st; have hpos := Finset.card_pos.mpr pos
      change t.card ≤ 1 at ht; omega
    · rintro rfl; refine ⟨accPt_iff_nhds.mpr (fun U hU ↦ ?_),⟨∅,by simp,rfl⟩⟩
      obtain ⟨V,op,inc,sub⟩ := (neighborhood (X := OnePoint D) _ _).mp hU
      have b := ((OnePoint.isOpen_iff_of_mem (inc Finset.none_mem_insertNone)).mp op).2.finite_of_discrete
      obtain ⟨d,hd⟩ := b.exists_notMem
      refine ⟨f {d},⟨sub ⟨Finset.insertNone.monotone (Finset.empty_subset _),?_⟩,⟨{d},by simp,rfl⟩⟩,?_⟩
      · intro x hx; induction x using OnePoint.rec with
        | infty => exact inc Finset.none_mem_insertNone
        | coe x =>
          have e : x = d := Finset.mem_singleton.mp (Finset.some_mem_insertNone.mp hx)
          subst x; exact not_not.mp hd
      · exact fun h ↦ Finset.singleton_ne_empty d (Finset.insertNone.injective h)
  refine ⟨hc,hc',one,?_⟩; change Kᵈ[2] = ∅
  rw [show (2 : Ordinal) = 1+1 by norm_num,iteratedDerivedSet_succ,one]
  apply eq_empty_iff_forall_notMem.mpr; rintro _ ⟨h,rfl⟩
  obtain ⟨_,⟨_,rfl⟩,ne⟩ := accPt_iff_nhds.mp h univ univ_mem; exact ne rfl

-- Dropping T₁ genuinely invalidates the scatteredness conclusion. With an indiscrete
-- infinite base, all finite extensions of a fixed nonempty support form a compact family
-- without any isolated point.
example : let _ : TopologicalSpace ℕ := ⊤
    let K := {s : Finset ℕ | 0 ∈ s}
    IsCompact K ∧ Preperfect K ∧ K.Nonempty := by
  let _ : TopologicalSpace ℕ := ⊤
  let K := {s : Finset ℕ | 0 ∈ s}
  have up {s : Finset ℕ} (hs : s ∈ K) {U : Set (Finset ℕ)} (hU : U ∈ 𝓝 s) :
      ∀ t : Finset ℕ, s ⊆ t → t ∈ U := by
    obtain ⟨V,op,inc,sub⟩ := (neighborhood _ _).mp hU
    rcases (TopologicalSpace.isOpen_top_iff _).mp op with emp | all
    · exact False.elim (show 0 ∈ (∅ : Set ℕ) from emp ▸ inc hs)
    · intro t h; exact sub ⟨h,all ▸ subset_univ _⟩
  have h0 : ({0} : Finset ℕ) ∈ K := Finset.mem_singleton_self _
  refine ⟨isCompact_iff_finite_subcover.mpr (fun U op cover ↦ ?_),fun s hs ↦ ?_,⟨_,h0⟩⟩
  · obtain ⟨i,hi⟩ := mem_iUnion.mp (cover h0)
    exact ⟨{i},fun t ht ↦ mem_iUnion₂.mpr ⟨i,Finset.mem_singleton_self _,
      up h0 ((op i).mem_nhds hi) t (Finset.singleton_subset_iff.mpr ht)⟩⟩
  · apply accPt_iff_nhds.mpr; intro U hU; obtain ⟨n,hn⟩ := s.exists_notMem
    exact ⟨insert n s,⟨up hs hU _ (Finset.subset_insert ..),Finset.mem_insert_of_mem hs⟩,
      fun eq ↦ hn (eq ▸ Finset.mem_insert_self n s)⟩

-- The two-element support {3,5} has rank 3 - 2 = 1, not the singleton rank 2 at label 3.
open MathlibExt.Combinatorics.Enumerative.SchreierTypeSetsWanted (IsSchreier) in
example : let f := id (α := Finset ℕ → Finset (OnePoint ℕ)) Finset.insertNone
    let S := f '' {s | IsSchreier s}
    f {3,5} ∈ Sᵈ[1] ∧ f {3,5} ∉ Sᵈ[2] := by
  classical
  obtain ⟨_,st,_,_⟩ := schreier_layers
  have h₁ := st 1; have h₂ := st 2; norm_num at h₁ h₂
  dsimp only; rw [h₁,h₂]; constructor
  · exact ⟨{3,5},by intro i hi; simp only [Finset.mem_insert,Finset.mem_singleton] at hi
                    rcases hi with rfl | rfl <;> decide,rfl⟩
  · rintro ⟨t,ht,eq⟩; have he := Finset.insertNone.injective eq; subst t
    have h := ht 3 (by decide); norm_num at h

end PixleyRoyTest
