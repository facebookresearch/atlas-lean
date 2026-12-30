/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Orientations of split pairs

When exactly one endpoint of each disjoint pair is selected and everything else is fixed,
the selections form a Boolean cube. Every integer weight level is an antichain if moving
to the second endpoint strictly increases the weight in each pair.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- The sample obtained from the fixed outside set `R` by selecting the `true` endpoint in the
pairs indexed by `A` and the `false` endpoint in all other pairs. -/
@[expose] public def pairChoice {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (e : (ι × Bool) ↪ V) (R : Finset V) (A : Finset ι) : Finset V :=
  R ∪ univ.image (fun i => e (i, decide (i ∈ A)))

/-- In a pair choice with outside set disjoint from the endpoints, membership of endpoint `(i,b)`
is equivalent to orientation `b` at `i`. -/
public theorem endpoint_mem_pairChoice {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (e : (ι × Bool) ↪ V) (R : Finset V) (hR : ∀ i b, e (i, b) ∉ R) {A : Finset ι} {i : ι}
    {b : Bool} : e (i, b) ∈ pairChoice e R A ↔ decide (i ∈ A) = b := by
  simp only [pairChoice, mem_union, hR, false_or, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨rfl, hb⟩ := Prod.mk.inj (e.injective hj)
    exact hb
  · intro h
    exact ⟨i, congrArg e (Prod.ext rfl h)⟩

/-- The number of distinct choices of one endpoint in each of a collection of disjoint pairs,
together with a fixed outside set disjoint from their endpoints, is `2` to the number of pairs. -/
public theorem card_pairChoices {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (e : (ι × Bool) ↪ V) (R : Finset V) (hR : ∀ i b, e (i, b) ∉ R) :
    (univ.image (pairChoice e R)).card = 2 ^ Fintype.card ι := by
  have hinj : Function.Injective (pairChoice e R) := by
    intro A B h
    ext i
    have htest := congrArg (e (i, true) ∈ ·) h
    simpa only [endpoint_mem_pairChoice e R hR, decide_eq_true_eq, eq_iff_iff] using htest
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_finset]

/-- A choice in disjoint pairs adds one vertex per pair to the disjoint outside set. -/
public theorem card_pairChoice {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (e : (ι × Bool) ↪ V) (R : Finset V) (hR : ∀ i b, e (i, b) ∉ R) (A : Finset ι) :
    (pairChoice e R A).card = R.card + Fintype.card ι := by
  have hd : Disjoint R (univ.image (fun i => e (i, decide (i ∈ A)))) := by
    apply disjoint_left.mpr
    intro v hv he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    exact hR i _ hv
  rw [pairChoice, card_union_of_disjoint hd, card_image_of_injective, card_univ]
  intro i j hij
  exact (Prod.mk.inj (e.injective hij)).1

private theorem weight_choice {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (e : (ι × Bool) ↪ V) (R : Finset V) (hR : ∀ i b, e (i, b) ∉ R) (A : Finset ι) (w : V → ℤ) :
    ∑ v ∈ pairChoice e R A, w v = ∑ v ∈ R, w v + ∑ i, w (e (i, decide (i ∈ A))) := by
  have hd : Disjoint R (univ.image (fun i => e (i, decide (i ∈ A)))) := by
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨i, _, rfl⟩ := mem_image.mp hw
    exact hR i _ hv
  rw [pairChoice, sum_union hd, sum_image]
  intro i _ j _ h
  exact (Prod.mk.inj (e.injective h)).1

/-- Among endpoint choices in disjoint pairs with a fixed outside set disjoint from the pairs,
if the `true` endpoint in every pair has strictly higher integer weight, each total weight
occurs at most the middle binomial coefficient many times. -/
public theorem card_pairChoices_weight {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (e : (ι × Bool) ↪ V) (R : Finset V) (hR : ∀ i b, e (i, b) ∉ R) (w : V → ℤ)
    (hw : ∀ i, w (e (i, false)) < w (e (i, true))) (t : ℤ) :
    ((univ.image (pairChoice e R)).filter fun x => ∑ v ∈ x, w v = t).card ≤
      (Fintype.card ι).choose (Fintype.card ι / 2) := by
  let U := univ.filter fun A : Finset ι => ∑ v ∈ pairChoice e R A, w v = t
  have hanti : IsAntichain (· ⊆ ·) (U : Set (Finset ι)) := by
    intro A hA B hB hne hsub
    have ha := (mem_filter.mp hA).2
    have hb := (mem_filter.mp hB).2
    rw [weight_choice e R hR] at ha hb
    obtain ⟨i, hiB, hiA⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    have hlt : ∑ j, w (e (j, decide (j ∈ A))) < ∑ j, w (e (j, decide (j ∈ B))) := by
      refine sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ _, ?_⟩
      · by_cases h : j ∈ A
        · simp [h, hsub h]
        · by_cases h' : j ∈ B
          · simpa [h, h'] using (hw j).le
          · simp [h, h']
      · simpa only [hiA, hiB, decide_false, decide_true] using hw i
    omega
  apply le_trans _ hanti.sperner
  apply le_trans _ (card_image_le (s := U) (f := pairChoice e R))
  apply card_le_card
  intro x hx
  obtain ⟨hmem, hval⟩ := mem_filter.mp hx
  obtain ⟨A, _, rfl⟩ := mem_image.mp hmem
  exact mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, hval⟩, rfl⟩

end MathlibExt.GraphTheory.RamseyInducedSizes
