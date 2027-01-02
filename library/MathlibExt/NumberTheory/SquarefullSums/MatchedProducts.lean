/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquarefullSums.NormOrientation
import Mathlib.Data.Nat.Squarefree

/-!
# Products matched by ideal class

Put each member of the first set in the first orientation and each
member of the second set in the other orientation. The two slots of
a common prime remain distinct.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.SquarefullSums

open Finset NumberField

open Classical in
/-- The finite set U meets each member of a finite family A at least k times. -/
def meets (A : Finset (Set ℕ)) (k : ℕ) (U : Finset ℕ) : Prop :=
  ∀ S ∈ A, k ≤ #{q ∈ U | q ∈ S}

namespace Imaginary

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (E : Imaginary p K)

/-- For a prime p and field `E`, the class of the product of first orientations
over U. Primes outside the split set contribute the unit ideal. -/
def firstClass (U : Finset ℕ) : ClassGroup (𝓞 K) :=
  idealClass p (𝓞 K) (∏ q ∈ U, (E.pair q).1)

private def slots (U V : Finset ℕ) : Finset (ℕ × Bool) :=
  U ×ˢ {true} ∪ V ×ˢ {false}

private theorem slot_product {M : Type*} [CommMonoid M] (U V : Finset ℕ) (f : ℕ × Bool → M) :
    ∏ i ∈ slots U V, f i = (∏ q ∈ U, f (q, true)) * ∏ q ∈ V, f (q, false) := by
  have hd : Disjoint (U ×ˢ ({true} : Finset Bool)) (V ×ˢ {false}) := by
    apply disjoint_left.mpr
    simp
  rw [slots, prod_union hd, prod_product, prod_product]
  simp

variable {U V : Finset ℕ}

private theorem slots_principal (hv : ∀ q ∈ V, Split p q) (he : E.firstClass U = E.firstClass V) :
    idealClass p (𝓞 K) (∏ i ∈ slots U V, E.side i) = 1 := by
  rw [slot_product, map_mul]
  simp only [side, ite_true, Bool.false_eq_true, ite_false]
  unfold firstClass at he
  rw [he, ← map_mul, ← prod_mul_distrib, map_prod]
  exact prod_eq_one fun q hq => idealClass_natCast (E.pair_spec (hv q hq)).1

private theorem slots_nonsquare (hu : ∀ q ∈ U, q.Prime) (hv : ∀ q ∈ V, q.Prime)
    (hne : U ≠ V) : ¬IsSquare ((∏ q ∈ U, q) * ∏ q ∈ V, q) := by
  have hU := Nat.squarefree_prod_primeFactors (∏ q ∈ U, q)
  have hV := Nat.squarefree_prod_primeFactors (∏ q ∈ V, q)
  rw [Nat.primeFactors_prod hu] at hU
  rw [Nat.primeFactors_prod hv] at hV
  intro h
  have he := associated_iff_eq.mp (hU.associated_of_isSquare_mul hV h)
  exact hne ((Nat.primeFactors_prod hu).symm.trans
    ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod hv)))

open Classical in
private theorem slots_supply {k : ℕ} {l : List (ℕ × Bool)}
    (h : ∀ i ∈ l, k ≤ #{q ∈ U | q ∈ E.fiber i.1})
    (h' : ∀ i ∈ l, k ≤ #{q ∈ V | q ∈ E.fiber i.1}) :
    E.supply l (slots U V) k := by
  classical
  intro i hi
  let W := if i.2 then U else V
  let t := {q ∈ W | q ∈ E.fiber i.1}
  have ht : k ≤ #t := by
    unfold t W
    split
    · exact h i hi
    · exact h' i hi
  refine ⟨t ×ˢ {i.2}, ?_, by simpa, ?_⟩
  · intro a ha
    obtain ⟨ha, hb⟩ := mem_product.mp ha
    have hw : a.1 ∈ W := (mem_filter.mp ha).1
    have he := mem_singleton.mp hb
    cases h₂ : i.2
    · exact mem_union_right _ (mem_product.mpr
        ⟨by simpa [W, h₂] using hw, mem_singleton.mpr (he.trans h₂)⟩)
    · exact mem_union_left _ (mem_product.mpr
        ⟨by simpa [W, h₂] using hw, mem_singleton.mpr (he.trans h₂)⟩)
  · intro j hj
    obtain ⟨ha, hb⟩ := mem_product.mp hj
    exact E.label_side (mem_filter.mp ha).2.2.symm (mem_singleton.mp hb).symm

/-- For p an odd prime, there are finitely many rich sets of split primes
in `E` and a positive threshold k with the following property. If distinct
finite sets U and V of split primes meet each of those sets at least k times
and have equal first classes, their two products multiply to a sum of two
positive squarefull integers. -/
theorem matching_rule (hp : p ≠ 2) :
    ∃ (A : Finset (Set ℕ)) (k : ℕ), 0 < k ∧ (∀ S ∈ A, Rich S ∧ ∀ q ∈ S, Split p q) ∧
      ∀ U V : Finset ℕ, (∀ q ∈ U, Split p q) → (∀ q ∈ V, Split p q) →
        meets A k U → meets A k V → U ≠ V → E.firstClass U = E.firstClass V →
        ∃ a b, Nat.IsKFull 2 a ∧ Nat.IsKFull 2 b ∧ (∏ q ∈ U, q) * (∏ q ∈ V, q) = a + b := by
  classical
  obtain ⟨l, hl, hc, h₁⟩ := E.slope_relation hp
  let A := l.toFinset.image (fun i => E.fiber i.1)
  refine ⟨A, p * l.length + 1, Nat.succ_pos _, ?_, ?_⟩
  · intro S hS
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hS
    exact ⟨(hl i (List.mem_toFinset.mp hi)).2, fun _ h => h.1⟩
  intro U V hu hv ha hb hne he
  have hs (i) (hi : i ∈ slots U V) : Split p i.1 :=
    (mem_union.mp hi).elim (fun h => hu _ (mem_product.mp h).1)
      (fun h => hv _ (mem_product.mp h).1)
  have hm (i) (hi : i ∈ l) : E.fiber i.1 ∈ A :=
    mem_image_of_mem _ (List.mem_toFinset.mpr hi)
  have hprod := slot_product U V Prod.fst
  have hn := slots_nonsquare (fun q h => (hu q h).1) (fun q h => (hv q h).1) hne
  rw [← hprod] at hn ⊢
  exact E.squarefull_of_supply hp hc h₁ hs
    (E.slots_supply (fun i hi => (ha _ (hm i hi)).trans' (Nat.le_succ _))
      (fun i hi => (hb _ (hm i hi)).trans' (Nat.le_succ _))) (E.slots_principal hv he) hn

end Imaginary

end MathlibExt.NumberTheory.SquarefullSums
