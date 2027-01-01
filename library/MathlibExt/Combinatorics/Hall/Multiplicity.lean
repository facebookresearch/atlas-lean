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
  obtain ⟨g, hg, hgS⟩ := (all_card_le_biUnion_card_iff_exists_injective
      fun x : Σ i, Fin (a i) => S x.1).mp fun U => calc
    #U ≤ #((U.image Sigma.fst).sigma fun i => (univ : Finset (Fin (a i)))) :=
      card_le_card fun x hx => mem_sigma.mpr ⟨mem_image_of_mem _ hx, mem_univ _⟩
    _ ≤ #(U.biUnion fun x => S x.1) := by simpa [image_biUnion] using h (U.image Sigma.fst)
  exact ⟨fun i k => g ⟨i, k⟩, fun i k => hgS ⟨i, k⟩, hg⟩

end Finset
