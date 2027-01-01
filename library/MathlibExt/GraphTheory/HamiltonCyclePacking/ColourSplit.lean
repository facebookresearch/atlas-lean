/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.HamiltonicityGameCriticalBias
public import MathlibExt.GraphTheory.HamiltonCyclePacking.Law
public import MathlibExt.GraphTheory.HamiltonCyclePacking.Weighted

import Mathlib.Tactic

/-!
# The random graph as a random set of pairs, exposed in rounds
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

/-- Sampling at rate `ρ₁` and then at rate `ρ₂` on the remaining elements gives the product law of
rate `1 - (1 - ρ₁) (1 - ρ₂)` on the union. -/
theorem pr_split {α : Type*} [DecidableEq α] (ρ₁ ρ₂ : ℝ) (E : Finset α) (A : Finset α → Prop) :
    ex E ρ₁ (fun S₁ => pr (E \ S₁) ρ₂ fun S₂ => A (S₁ ∪ S₂)) =
      pr E (1 - (1 - ρ₁) * (1 - ρ₂)) A := by
  classical
  rw [← pr_union]
  refine ex_congr fun S₁ hS₁ => ?_
  let f : Finset α → ℝ := fun S₂ => if A (S₁ ∪ S₂) then 1 else 0
  have h1 : pr E ρ₂ (fun S₂ => A (S₁ ∪ S₂)) = exw E (fun _ => ρ₂) fun S₂ => f (S₂ ∩ (E \ S₁)) := by
    rw [pr_eq_ex, ← exw_const]
    refine exw_congr (fun _ _ => rfl) fun S₂ hS₂ => ?_
    have h2 : S₁ ∪ S₂ ∩ (E \ S₁) = S₁ ∪ S₂ := by
      ext x
      simp only [mem_union, mem_inter, mem_sdiff]
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr h.1
      · rintro (h | h)
        · exact .inl h
        · by_cases hx : x ∈ S₁
          · exact .inl hx
          · exact .inr ⟨h, hS₂ h, hx⟩
    simp only [f, h2]
  rw [h1, exw_inter, exw_subset (U := E \ S₁) sdiff_subset (fun e _ he => ite_eq_right he),
    pr_eq_ex, ← exw_const]
  exact exw_congr (fun e he => (ite_eq_left he).symm) fun _ _ => rfl

open Classical in
/-- The edge set of the binomial random graph on `Fin n` has the product law of rate `p` on the
complete board. -/
theorem binomialRandom_real_eq_pr {n : ℕ} (p : unitInterval) (A : Finset (Sym2 (Fin n)) → Prop) :
    (SimpleGraph.binomialRandom (Fin n) p).real
      {G | A ((completeBoard n).filter fun e => e ∈ G.edgeSet)} = pr (completeBoard n) p A := by
  have hdiag : ∀ e ∈ completeBoard n, ¬ e.IsDiag := by
    intro e he
    rw [completeBoard, SimpleGraph.mem_edgeFinset] at he
    exact SimpleGraph.not_isDiag_of_mem_edgeSet _ he
  let 𝒮 : Finset (Finset (Sym2 (Fin n))) := (completeBoard n).powerset.filter A
  let Ev : Finset (Sym2 (Fin n)) → Set (SimpleGraph (Fin n)) := fun S =>
    {G | (completeBoard n).filter (fun e => e ∈ G.edgeSet) = S}
  have hset : {G : SimpleGraph (Fin n) | A ((completeBoard n).filter fun e => e ∈ G.edgeSet)} =
      ⋃ S ∈ 𝒮, Ev S := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Ev]
    constructor
    · exact fun h => ⟨_, mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), h⟩, rfl⟩
    · rintro ⟨S, hS, h⟩
      rw [h]; exact (mem_filter.mp hS).2
  have hEv : ∀ S ⊆ completeBoard n, (SimpleGraph.binomialRandom (Fin n) p).real (Ev S) =
      (p : ℝ) ^ #S * (1 - p : ℝ) ^ (#(completeBoard n) - #S) := by
    intro S hS
    have h1 := prob_cylinder p S (completeBoard n \ S) (fun e he => hdiag e (hS he))
      (fun e he => hdiag e (mem_sdiff.mp he).1) disjoint_sdiff
    rw [card_sdiff_of_subset hS] at h1
    rw [← h1]
    congr 1
    ext G
    simp only [Ev, Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨fun e he => ?_, fun e he hG => ?_⟩
      · rw [← h] at he; exact (mem_filter.mp he).2
      · exact (mem_sdiff.mp he).2 (by rw [← h]; exact mem_filter.mpr ⟨(mem_sdiff.mp he).1, hG⟩)
    · rintro ⟨h2, h3⟩
      ext e
      rw [mem_filter]
      constructor
      · rintro ⟨h4, h5⟩
        by_contra h6
        exact h3 e (mem_sdiff.mpr ⟨h4, h6⟩) h5
      · exact fun h4 => ⟨hS h4, h2 e h4⟩
  rw [hset, MeasureTheory.measureReal_biUnion_finset (fun S _ T _ hST => ?_)
    (fun _ _ => .of_discrete)]
  · unfold pr
    rw [← sum_filter]
    exact sum_congr rfl fun S hS => hEv S (mem_powerset.mp (mem_filter.mp hS).1)
  · rw [Function.onFun, Set.disjoint_left]
    intro G h1 h2
    exact hST (h1.symm.trans h2)

end MathlibExt.GraphTheory.HamiltonCyclePacking
