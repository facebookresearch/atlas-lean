/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquarefullSums.SlopeRelation
import Mathlib.Tactic.Ring

/-!
# Disjoint blocks of equal labels in a principal product

Use a finite set of oriented primes, so a prime occurring in both
orientations is represented by two distinct elements. Greedy replacement
allows repeated labels in the reference list.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.SquarefullSums

open NumberField Finset

namespace Imaginary

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (E : Imaginary p K)

/-- For the field `E` and p prime, each label in l occurs on at least n slots
of the finite set s of pairs of natural numbers and orientations. -/
def supply (l : List (ℕ × Bool)) (s : Finset (ℕ × Bool)) (n : ℕ) : Prop :=
  ∀ i ∈ l, ∃ t ⊆ s, n ≤ #t ∧ ∀ j ∈ t, label E.coord (E.side i) = label E.coord (E.side j)

variable {l : List (ℕ × Bool)} {s : Finset (ℕ × Bool)}

private theorem supply_sdiff {m n : ℕ} (h : E.supply l s n)
    {t : Finset (ℕ × Bool)} (ht : m + #t ≤ n) : E.supply l (s \ t) m := by
  intro i hi
  obtain ⟨u, hu, hn, he⟩ := h i hi
  refine ⟨u \ t, sdiff_subset_sdiff hu (Subset.refl t), ?_, fun j hj => he j (mem_sdiff.mp hj).1⟩
  exact (show m ≤ #u - #t by omega).trans (le_card_sdiff t u)

/-- For prime p and J of norm coprime to p, suppose J times the product
of the oriented list l in `E` is principal. If each label in l has at least
l.length occurrences in s, the list can be replaced by a subset of s of
the same size with no change in slope or class. -/
theorem extract_block (h : E.supply l s l.length) (J : away p (𝓞 K))
    (hc : idealClass p (𝓞 K) (J * (l.map E.side).prod) = 1) :
    ∃ t ⊆ s, #t = l.length ∧ idealClass p (𝓞 K) (J * ∏ i ∈ t, E.side i) = 1 ∧
      slope E.coord (J * ∏ i ∈ t, E.side i) = slope E.coord (J * (l.map E.side).prod) := by
  induction l generalizing s J with
  | nil => exact ⟨∅, by simp [show idealClass p (𝓞 K) J = 1 by simpa using hc]⟩
  | cons i l ih =>
    obtain ⟨u, hu, hn, he⟩ := h i (by simp)
    obtain ⟨j, hj⟩ := card_pos.mp (show 0 < #u by simp at hn; omega)
    have h' := E.supply_sdiff h (t := {j}) (m := l.length) (by simp)
    rw [sdiff_singleton_eq_erase] at h'
    have hl : E.supply l (s.erase j) l.length :=
      fun a ha => h' a (List.mem_cons_of_mem _ ha)
    let A := (l.map E.side).prod
    have h₁ : J * ((i :: l).map E.side).prod = J * A * E.side i := by
      simp only [List.map_cons, List.prod_cons, A]
      ac_rfl
    rw [h₁] at hc
    obtain ⟨hd, hs⟩ := replace_factor E.coord (he j hj) hc
    rw [mul_right_comm J A] at hd hs
    obtain ⟨t, ht, hn', hd', hs'⟩ := ih hl (J * E.side j) hd
    have hjt : j ∉ t := fun hj' => (mem_erase.mp (ht hj')).1 rfl
    refine ⟨insert j t, insert_subset (hu hj) (ht.trans (erase_subset _ _)), ?_, ?_⟩
    · rw [card_insert_of_notMem hjt, hn', List.length_cons]
    · rw [prod_insert hjt, ← mul_assoc, h₁]
      exact ⟨hd', hs'.trans hs⟩

private def opposite (i : ℕ × Bool) : away p (𝓞 K) := E.side (i.1, !i.2)

private theorem complement (hs : ∀ i ∈ s, Split p i.1) :
    (((∏ i ∈ s, E.side i) * (∏ i ∈ s, E.opposite i) : away p (𝓞 K)) : Ideal (𝓞 K)) =
      Ideal.span {((∏ i ∈ s, i.1 : ℕ) : 𝓞 K)} ∧
    Ideal.absNorm ((∏ i ∈ s, E.side i : away p (𝓞 K)) : Ideal (𝓞 K)) = ∏ i ∈ s, i.1 ∧
    Ideal.absNorm ((∏ i ∈ s, E.opposite i : away p (𝓞 K)) : Ideal (𝓞 K)) = ∏ i ∈ s, i.1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨h, ha, hb⟩ := ih (fun j hj => hs j (mem_insert_of_mem hj))
    obtain ⟨h₁, h₂, h₃⟩ := E.pair_spec (hs i (mem_insert_self _ _))
    have hp : ((E.side i * E.opposite i : away p (𝓞 K)) : Ideal (𝓞 K)) =
        Ideal.span {(i.1 : 𝓞 K)} ∧
        Ideal.absNorm (E.side i : Ideal (𝓞 K)) = i.1 ∧
        Ideal.absNorm (E.opposite i : Ideal (𝓞 K)) = i.1 := by
      cases he : i.2
      · simp only [opposite, side, he, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
        rw [mul_comm]
        exact ⟨h₁, h₃, h₂⟩
      · simp only [opposite, side, he, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
        exact ⟨h₁, h₂, h₃⟩
    rw [prod_insert hi, prod_insert hi, prod_insert hi, mul_mul_mul_comm,
      Submonoid.coe_mul, hp.1, h, Ideal.span_singleton_mul_span_singleton, Nat.cast_mul]
    simp only [Submonoid.coe_mul, map_mul, hp.2.1, hp.2.2, ha, hb, and_self]

/-- For p prime, the product of selected sides in `E` has norm the product
of their split rational primes, counting both sides when both occur. -/
theorem norm_sides (hs : ∀ i ∈ s, Split p i.1) :
    Ideal.absNorm ((∏ i ∈ s, E.side i : away p (𝓞 K)) : Ideal (𝓞 K)) = ∏ i ∈ s, i.1 :=
  (E.complement hs).2.1

/-- Fix a list with principal product of slope one in `E` for p prime. If a
set of oriented split primes has at least k times the list length in each
required label, then k block exchanges preserve the norm of a principal
product with any fixed factor J of norm coprime to p and subtract 2k
from its slope. -/
theorem flip_many (hl : idealClass p (𝓞 K) (l.map E.side).prod = 1)
    (h₁ : slope E.coord (l.map E.side).prod = 1)
    (k : ℕ) (J : away p (𝓞 K)) (hs : ∀ i ∈ s, Split p i.1)
    (h : E.supply l s (k * l.length))
    (hc : idealClass p (𝓞 K) (J * ∏ i ∈ s, E.side i) = 1) :
    ∃ I : away p (𝓞 K), idealClass p (𝓞 K) I = 1 ∧
      Ideal.absNorm (I : Ideal (𝓞 K)) =
        Ideal.absNorm ((J * ∏ i ∈ s, E.side i : away p (𝓞 K)) : Ideal (𝓞 K)) ∧
      slope E.coord I = slope E.coord (J * ∏ i ∈ s, E.side i) - k * 2 := by
  induction k generalizing s J with
  | zero => exact ⟨_, hc, rfl, by simp⟩
  | succ k ih =>
    rw [Nat.succ_mul] at h
    have h' : E.supply l s l.length := by
      intro i hi
      obtain ⟨u, hu, hn, he⟩ := h i hi
      exact ⟨u, hu, by omega, he⟩
    obtain ⟨t, ht, hn, ht₁, ht₂⟩ := E.extract_block h' 1 (by simpa using hl)
    rw [one_mul] at ht₁
    rw [one_mul, one_mul, h₁] at ht₂
    have hr := E.supply_sdiff h (t := t) (m := k * l.length) (by rw [hn])
    obtain ⟨hprod, hA, hB⟩ := E.complement (s := t) (fun i hi => hs i (ht hi))
    rw [← prod_sdiff ht, ← mul_assoc] at hc ⊢
    obtain ⟨hc', hsl⟩ := flip_block E.coord hc ht₁ hprod
    rw [ht₂, mul_one, mul_right_comm J] at hsl
    rw [mul_right_comm J] at hc'
    obtain ⟨I, hi, hn', hs'⟩ := ih _ (fun i h => hs i (mem_sdiff.mp h).1) hr hc'
    refine ⟨I, hi, hn'.trans ?_, hs'.trans ?_⟩
    · simp only [Submonoid.coe_mul, map_mul, hA, hB]
      ac_rfl
    · rw [hsl, Nat.cast_succ]
      ring

end Imaginary

end MathlibExt.NumberTheory.SquarefullSums
