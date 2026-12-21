/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Combinatorics.Hall.Basic

/-!
# Hall's marriage theorem with multiplicities

If finite sets `S i` (`i : ι`) satisfy `∑ i ∈ J, a i ≤ #(⋃ i ∈ J, S i)` for every `J`, then one
can choose `a i` distinct representatives from each `S i`, all distinct across different `i`.

This is Hall's theorem (`Finset.all_card_le_biUnion_card_iff_exists_injective`) applied to the
family indexed by `Σ i, Fin (a i)` that repeats `S i` exactly `a i` times.

## Main results

* `Finset.exists_injective_sigma_of_sum_le_card_biUnion`: the representatives exist.
-/

@[expose] public section

open Finset

namespace Finset

/-- **Hall's theorem with multiplicities.** If `∑ i ∈ J, a i ≤ #(J.biUnion S)` for every finite
`J`, there is a choice `f i k ∈ S i` (`k < a i`) that is injective on `Σ i, Fin (a i)`. -/
theorem exists_injective_sigma_of_sum_le_card_biUnion {ι α : Type*} [DecidableEq α]
    (S : ι → Finset α) (a : ι → ℕ)
    (h : ∀ J : Finset ι, ∑ i ∈ J, a i ≤ #(J.biUnion S)) :
    ∃ f : (i : ι) → Fin (a i) → α,
      (∀ i k, f i k ∈ S i) ∧ Function.Injective (fun x : Σ i, Fin (a i) => f x.1 x.2) := by
  classical
  let T : (Σ i, Fin (a i)) → Finset α := fun x => S x.1
  have hall :
      ∀ U : Finset (Σ i, Fin (a i)), U.card ≤ (U.biUnion T).card := by
    intro U
    let J : Finset ι := U.image Sigma.fst
    have hsub :
        U ⊆ J.sigma (fun i => (Finset.univ : Finset (Fin (a i)))) := by
      intro x hx
      rw [Finset.mem_sigma]
      constructor
      · exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
      · exact Finset.mem_univ x.2
    have hcard : U.card ≤ ∑ i ∈ J, a i := by
      calc
        U.card ≤
            (J.sigma (fun i => (Finset.univ : Finset (Fin (a i))))).card :=
          Finset.card_le_card hsub
        _ = ∑ i ∈ J, a i := by simp
    have hunion : J.biUnion S = U.biUnion T := by
      ext y
      constructor
      · intro hy
        rcases Finset.mem_biUnion.mp hy with ⟨i, hi, hyi⟩
        rcases Finset.mem_image.mp hi with ⟨x, hx, hxi⟩
        subst i
        exact Finset.mem_biUnion.mpr ⟨x, hx, by simpa [T] using hyi⟩
      · intro hy
        rcases Finset.mem_biUnion.mp hy with ⟨x, hx, hyx⟩
        exact Finset.mem_biUnion.mpr
          ⟨x.1, Finset.mem_image.mpr ⟨x, hx, rfl⟩, by simpa [T] using hyx⟩
    calc
      U.card ≤ ∑ i ∈ J, a i := hcard
      _ ≤ (J.biUnion S).card := h J
      _ = (U.biUnion T).card := by rw [hunion]
  obtain ⟨g, hg_inj, hg_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective T).mp hall
  refine ⟨fun i k => g ⟨i, k⟩, ?_, ?_⟩
  · intro i k
    simpa [T] using hg_mem ⟨i, k⟩
  · intro x y hxy
    apply hg_inj
    simpa using hxy

end Finset
