/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AccessibleSetsFurstenbergWeissCorrespondence
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Equiv.Bool
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Tests for Furstenberg–Weiss correspondence

Pairs of distinct integers of equal parity give positive examples for two colors;
pairs of opposite parity give negative examples. Both equivalences transfer these examples.
The Boolean flip tests a concrete minimal system with a two-set clopen cover, and an explicit
intersection includes both positive and negative iteration indices.

Source: Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25 (2025), Article A64,
Lemma 1.
-/

namespace MathlibExtTest.Combinatorics.AccessibleSetsFurstenbergWeissCorrespondence

open MetaMathlibExt

private def evenPairs : Set (Finset ℤ) :=
  {A | ∃ a b : ℤ, a ≠ b ∧ a % 2 = b % 2 ∧ A = {a, b}}

private def oddPairs : Set (Finset ℤ) :=
  {A | ∃ a b : ℤ, a % 2 ≠ b % 2 ∧ A = {a, b}}

private theorem evenPairs_translation (A : Finset ℤ) (hA : A ∈ evenPairs) (t : ℤ) :
    A.image (fun a => a + t) ∈ evenPairs := by
  obtain ⟨a, b, hne, hpar, rfl⟩ := hA
  refine ⟨a + t, b + t, by omega, ?_, by simp⟩
  omega

private theorem oddPairs_translation (A : Finset ℤ) (hA : A ∈ oddPairs) (t : ℤ) :
    A.image (fun a => a + t) ∈ oddPairs := by
  obtain ⟨a, b, hpar, rfl⟩ := hA
  refine ⟨a + t, b + t, ?_, by simp⟩
  omega

private theorem evenPairs_coloring (c : ℤ → Fin 2) :
    ∃ i : Fin 2, ∃ A ∈ evenPairs, ∀ a ∈ A, c a = i := by
  obtain ⟨a, b, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j : Fin 3 => c (2 * (j.val : ℤ))) (by simp)
  refine ⟨c (2 * (a.val : ℤ)), {2 * (a.val : ℤ), 2 * (b.val : ℤ)}, ?_, ?_⟩
  · refine ⟨2 * (a.val : ℤ), 2 * (b.val : ℤ), ?_, by omega, rfl⟩
    intro hab
    apply hne
    apply Fin.ext
    omega
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl
    · rfl
    · exact he.symm

private theorem oddPairs_not_coloring :
    ¬ ∀ c : ℤ → Fin 2, ∃ i : Fin 2, ∃ A ∈ oddPairs, ∀ a ∈ A, c a = i := by
  intro h
  let c (n : ℤ) : Fin 2 := ⟨(n % 2).toNat, by omega⟩
  obtain ⟨i, A, hA, hm⟩ := h c
  obtain ⟨a, b, hpar, rfl⟩ := hA
  have he := congrArg Fin.val ((hm a (by simp)).trans (hm b (by simp)).symm)
  change (a % 2).toNat = (b % 2).toNat at he
  omega

private theorem evenPairs_open (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (T : X ≃ₜ X) (U : Fin 2 → Set X) (ho : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) :
    ∃ i : Fin 2, ∃ A ∈ evenPairs,
      (⋂ a : A, iteratePreimage T (a : ℤ) (U i)).Nonempty := by
  exact (furstenberg_weiss_correspondence evenPairs evenPairs_translation 2 (by decide)).1.mp
    evenPairs_coloring X T U ho hcover

example (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (T : X ≃ₜ X) (hT : IsMinimalSystem T) (U : Fin 2 → Set X)
    (ho : ∀ i, IsClopen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i) :
    ∃ i : Fin 2, ∃ A ∈ evenPairs,
      (⋂ a : A, iteratePreimage T (a : ℤ) (U i)).Nonempty := by
  exact (furstenberg_weiss_correspondence evenPairs evenPairs_translation 2 (by decide)).2.mp
    evenPairs_open X T hT U ho hcover

example : ¬ ∀ (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (T : X ≃ₜ X) (U : Fin 2 → Set X),
    (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
    ∃ i : Fin 2, ∃ A ∈ oddPairs,
      (⋂ a : A, iteratePreimage T (a : ℤ) (U i)).Nonempty := by
  intro h
  exact oddPairs_not_coloring
    ((furstenberg_weiss_correspondence oddPairs oddPairs_translation 2 (by decide)).1.mpr h)

example : ¬ ∀ (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (T : X ≃ₜ X), IsMinimalSystem T → ∀ U : Fin 2 → Set X,
    (∀ i, IsClopen (U i)) → (∀ x, ∃ i, x ∈ U i) →
    ∃ i : Fin 2, ∃ A ∈ oddPairs,
      (⋂ a : A, iteratePreimage T (a : ℤ) (U i)).Nonempty := by
  intro h
  have he := furstenberg_weiss_correspondence oddPairs oddPairs_translation 2 (by decide)
  exact oddPairs_not_coloring (he.1.mpr (he.2.mpr h))

private def flip : Bool ≃ₜ Bool := Equiv.boolNot.toHomeomorphOfDiscrete

private theorem flip_minimal :
    @IsMinimalSystem Bool (TopologicalSpace.metrizableSpaceMetric Bool) inferInstance flip := by
  rintro ⟨K, _, ⟨x, hx⟩, hproper, hinv⟩
  have hflip : (!x) ∈ K := by
    rw [← hinv]
    exact ⟨x, hx, rfl⟩
  apply hproper
  refine Set.eq_univ_of_forall fun y => ?_
  cases x <;> cases y <;> assumption

example :
    ∃ i : Fin 2, ∃ A ∈ evenPairs,
      (⋂ a : A, iteratePreimage flip (a : ℤ) {x : Bool | x = decide (i = 1)}).Nonempty := by
  let : MetricSpace Bool := TopologicalSpace.metrizableSpaceMetric Bool
  have h := furstenberg_weiss_correspondence evenPairs evenPairs_translation 2 (by decide)
  apply h.2.mp evenPairs_open Bool flip flip_minimal
  · intro i
    exact ⟨isClosed_discrete _, isOpen_discrete _⟩
  · intro x
    cases x
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

example : ({(-2 : ℤ), 2} : Finset ℤ) ∈ evenPairs ∧
    (⋂ a : ({(-2 : ℤ), 2} : Finset ℤ), iteratePreimage flip (a : ℤ) {false}).Nonempty := by
  refine ⟨⟨-2, 2, by decide, by decide, rfl⟩, false, Set.mem_iInter.mpr ?_⟩
  intro a
  obtain ha := a.property
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with ha | ha
  · change (flip ^ (a : ℤ)) false ∈ ({false} : Set Bool)
    rw [ha, zpow_neg, zpow_ofNat, pow_two]
    rfl
  · change (flip ^ (a : ℤ)) false ∈ ({false} : Set Bool)
    rw [ha, zpow_ofNat, pow_two]
    rfl

end MathlibExtTest.Combinatorics.AccessibleSetsFurstenbergWeissCorrespondence
