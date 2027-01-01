/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A lopsided local lemma, by counting

The lopsided form of the Lovász local lemma asks only that each event be negatively dependent on
the events that it does not conflict with, rather than independent of them. This file proves a
counting version for events on a finite set, with an explicit lower bound for the proportion of
the elements that avoid every event. It suits uniform random permutations and perfect matchings,
where exchanges give negative dependence but not independence. The form with independence is in
`MathlibExt.Probability.Combinatorics.LovaszLocalLemmaGeneral`. The version in this file, with its
constants, is derived here.
-/

@[expose] public section

namespace MathlibExt.Probability.Combinatorics

open Finset

variable {Ω ι : Type*} {A : Finset Ω} {bad : ι → Ω → Prop}
  [∀ i, DecidablePred (bad i)] {C : ι → ι → Prop} {q : ι → ℝ} {I : Finset ι}

-- The elements of `A` at which no event of `J` occurs.
private def avoid (A : Finset Ω) (bad : ι → Ω → Prop) [∀ i, DecidablePred (bad i)]
    (J : Finset ι) : Finset Ω := A.filter fun ω => ∀ j ∈ J, ¬ bad j ω

private theorem mem_avoid {J : Finset ι} {ω : Ω} :
    ω ∈ avoid A bad J ↔ ω ∈ A ∧ ∀ j ∈ J, ¬ bad j ω := mem_filter

private theorem card_bad_avoid_le [DecidableRel C]
    (hneg : ∀ i ∈ I, ∀ J ⊆ I, (∀ j ∈ J, ¬ C i j) →
      (#((avoid A bad J).filter (bad i)) : ℝ) ≤ q i * #(avoid A bad J))
    (hq : ∀ i ∈ I, 0 ≤ q i) (hsum : ∀ i ∈ I, ∑ j ∈ I with C i j, q j ≤ 1 / 4)
    (J : Finset ι) (hJ : J ⊆ I) : ∀ i ∈ I,
      (#((avoid A bad J).filter (bad i)) : ℝ) ≤ 2 * q i * #(avoid A bad J) := by
  classical
  induction hN : #J using Nat.strong_induction_on generalizing J with
  | _ N ih =>
  subst hN
  intro i hi
  set J₁ := J.filter fun j => C i j with hJ₁
  set J₂ := J.filter fun j => ¬ C i j with hJ₂
  have hsub : avoid A bad J ⊆ avoid A bad J₂ := fun ω hω =>
    mem_avoid.2 ⟨(mem_avoid.1 hω).1, fun j hj => (mem_avoid.1 hω).2 j (mem_filter.1 hj).1⟩
  have h1 : (#((avoid A bad J).filter (bad i)) : ℝ) ≤ q i * #(avoid A bad J₂) :=
    (by exact_mod_cast card_le_card (filter_subset_filter _ hsub) :
      (#((avoid A bad J).filter (bad i)) : ℝ) ≤ #((avoid A bad J₂).filter (bad i))).trans
      (hneg i hi J₂ ((filter_subset _ _).trans hJ) fun j hj => (mem_filter.1 hj).2)
  have h2 : (#(avoid A bad J₂) : ℝ) ≤ 2 * #(avoid A bad J) := by
    rcases eq_or_ne J₁ ∅ with h3 | h3
    · have h4 : J₂ = J := filter_true_of_mem fun j hj hC => by
        have : j ∈ J₁ := mem_filter.2 ⟨hj, hC⟩
        rw [h3] at this
        exact notMem_empty _ this
      rw [h4]
      have : (0 : ℝ) ≤ #(avoid A bad J) := Nat.cast_nonneg _
      linarith
    · obtain ⟨j₀, hj₀⟩ := nonempty_iff_ne_empty.2 h3
      have h4 : #J₂ < #J := card_lt_card <| by
        rw [ssubset_iff_of_subset (filter_subset _ _)]
        exact ⟨j₀, (mem_filter.1 hj₀).1, fun h => (mem_filter.1 h).2 (mem_filter.1 hj₀).2⟩
      have h5 : avoid A bad J₂ ⊆ avoid A bad J ∪
          J₁.biUnion fun j => (avoid A bad J₂).filter (bad j) := by
        intro ω hω
        by_cases h6 : ω ∈ avoid A bad J
        · exact mem_union_left _ h6
        · refine mem_union_right _ (mem_biUnion.2 ?_)
          rw [mem_avoid] at h6
          push Not at h6
          obtain ⟨j, hj, hb⟩ := h6 (mem_avoid.1 hω).1
          refine ⟨j, mem_filter.2 ⟨hj, ?_⟩, mem_filter.2 ⟨hω, hb⟩⟩
          by_contra hC
          exact (mem_avoid.1 hω).2 j (mem_filter.2 ⟨hj, hC⟩) hb
      have h6 : (#(avoid A bad J₂) : ℝ) ≤ #(avoid A bad J) +
          ∑ j ∈ J₁, (#((avoid A bad J₂).filter (bad j)) : ℝ) := by
        exact_mod_cast (card_le_card h5).trans
          ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
      have h7 : ∑ j ∈ J₁, (#((avoid A bad J₂).filter (bad j)) : ℝ) ≤
          ∑ j ∈ J₁, 2 * q j * #(avoid A bad J₂) := sum_le_sum fun j hj =>
        ih _ h4 J₂ ((filter_subset _ _).trans hJ) rfl j (hJ (mem_filter.1 hj).1)
      have h8 : ∑ j ∈ J₁, q j ≤ 1 / 4 := by
        refine (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hJ) ?_).trans (hsum i hi)
        exact fun j hj _ => hq j (mem_filter.1 hj).1
      rw [← sum_mul, ← mul_sum] at h7
      have h9 : (0 : ℝ) ≤ #(avoid A bad J₂) := Nat.cast_nonneg _
      nlinarith
  calc _ ≤ q i * #(avoid A bad J₂) := h1
    _ ≤ q i * (2 * #(avoid A bad J)) := mul_le_mul_of_nonneg_left h2 (hq i hi)
    _ = _ := by ring

/-- **Lopsided local lemma**, counting form. Let `A` be a finite set, let `bad i` for `i` in a
finite set `I` be events on `A`, let `C` be a relation on the indices, read as `C i j`: the events
`i` and `j` conflict, and let `q i` be real numbers with `0 ≤ q i ≤ 1 / 4` for `i ∈ I`. Suppose
that for every `i ∈ I`:

* for every `J ⊆ I` without an event in conflict with `i`, among the elements of `A` at which no
  event of `J` occurs, the event `bad i` has proportion at most `q i`;
* the numbers `q j` of the events `j ∈ I` in conflict with `i` have sum at most `1 / 4`.

Then no event of `I` occurs at a proportion at least `exp (-4 * ∑ i ∈ I, q i)` of the elements of
`A`. -/
theorem exp_mul_card_le_card_forall_not [DecidableRel C]
    (hneg : ∀ i ∈ I, ∀ J ⊆ I, (∀ j ∈ J, ¬ C i j) →
      (#((A.filter fun ω => ∀ j ∈ J, ¬ bad j ω).filter (bad i)) : ℝ) ≤
        q i * #(A.filter fun ω => ∀ j ∈ J, ¬ bad j ω))
    (hq : ∀ i ∈ I, 0 ≤ q i) (hq' : ∀ i ∈ I, q i ≤ 1 / 4)
    (hsum : ∀ i ∈ I, ∑ j ∈ I with C i j, q j ≤ 1 / 4) :
    Real.exp (-4 * ∑ i ∈ I, q i) * #A ≤ #(A.filter fun ω => ∀ j ∈ I, ¬ bad j ω) := by
  classical
  have key : ∀ J ⊆ I, Real.exp (-4 * ∑ i ∈ J, q i) * #A ≤ #(avoid A bad J) := by
    intro J
    induction J using Finset.induction_on with
    | empty => intro _; simp [avoid]
    | insert i J hiJ ih =>
      intro hJ
      have hi : i ∈ I := hJ (mem_insert_self _ _)
      have hJ' : J ⊆ I := (subset_insert _ _).trans hJ
      have h1 := card_bad_avoid_le hneg hq hsum J hJ' i hi
      have h2 : #(avoid A bad (insert i J)) + #((avoid A bad J).filter (bad i)) =
          #(avoid A bad J) := by
        rw [add_comm, ← card_filter_add_card_filter_not (s := avoid A bad J) (bad i)]
        congr 2
        ext ω
        simp only [avoid, mem_filter, mem_insert, forall_eq_or_imp]
        tauto
      have h2' : (#(avoid A bad (insert i J)) : ℝ) =
          #(avoid A bad J) - #((avoid A bad J).filter (bad i)) := by
        rw [← h2]; push_cast; ring
      have h3 : Real.exp (-4 * q i) ≤ 1 - 2 * q i := by
        have h4 := hq i hi
        have h5 := hq' i hi
        have h6 : 1 + 4 * q i ≤ Real.exp (4 * q i) := by
          linarith [Real.add_one_le_exp (4 * q i)]
        rw [show -4 * q i = -(4 * q i) by ring, Real.exp_neg]
        have h7 : (0 : ℝ) < 1 + 4 * q i := by linarith
        calc (Real.exp (4 * q i))⁻¹ ≤ (1 + 4 * q i)⁻¹ := inv_anti₀ h7 h6
          _ ≤ 1 - 2 * q i := by
            rw [inv_le_iff_one_le_mul₀ h7]
            nlinarith
      rw [sum_insert hiJ, mul_add, Real.exp_add, mul_assoc, h2']
      have h4 : (0 : ℝ) ≤ #(avoid A bad J) := Nat.cast_nonneg _
      calc Real.exp (-4 * q i) * (Real.exp (-4 * ∑ x ∈ J, q x) * #A)
          ≤ Real.exp (-4 * q i) * #(avoid A bad J) :=
            mul_le_mul_of_nonneg_left (ih hJ') (Real.exp_pos _).le
        _ ≤ (1 - 2 * q i) * #(avoid A bad J) := mul_le_mul_of_nonneg_right h3 h4
        _ ≤ _ := by linarith
  exact key I subset_rfl

end MathlibExt.Probability.Combinatorics
