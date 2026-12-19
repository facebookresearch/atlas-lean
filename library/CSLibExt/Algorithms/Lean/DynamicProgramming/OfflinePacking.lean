/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.OfflinePacking.Labels

/-!
# Exact offline bin packing with original occurrence witnesses

For every subset retain an actual packing minimizing the pair (number of occupied bins,
load of the open bin). The answer can permute the arrival order: it is an exact offline
optimum rather than an irrevocable online decision. Item sizes and the common capacity
are natural numbers. An oversized occurrence is rejected; no positive-size hypothesis
is required and an empty list needs zero bins.
-/

public section
namespace Cslib.Algorithms.Lean.OfflinePacking
open Finset Online.BinPacking
open MetaMathlibExt.Complexity.NPComplete.BinPacking (BinPackingFeasible)

-- Here a nonempty all-zero input needs one bin even when the capacity is zero.
/-- **Run the subset optimizer and return the minimum count and its original-ID bins.** If every
item is at most `C`, `solve items C` is `some (bs.length, bs)`, where `bs` is the bins that the
subset table `layer items.get C univ items.length` pairs with the set of all positions (`[]` if
none); otherwise it is `none`. Its properties are `solve_spec`.

Source: CSES Problem Set, *Elevator Rides*, task 1653 (problem statement),
https://cses.fi/problemset/task/1653/, the positive-size version of this minimization; witness DP
and its proofs developed here. -/
@[expose] def solve (items : List ℕ) (C : ℕ) : Option (ℕ × Bins (Fin items.length)) :=
  if ∀ a ∈ items, a ≤ C then
    let U : Finset (Fin items.length) := univ
    let bs := ((layer items.get C U items.length).lookup U).getD []
    some (bs.length,bs)
  else none

/-- **Attainment, exact bin count and equality to the existing abstract optimum.** `solve items C`
is `some` exactly when every item is at most `C`. If `solve items C = some (k, bs)`, then
`Packs items.get C univ bs`, `sizes items bs` is a packing in the sense of `IsPacking`, `bs` has `k`
bins, every packing of `items` at capacity `C` in the sense of `IsPacking`, empty bins allowed, has
at least `k` bins, and `k = optBins items C`.

Source: exact subset recurrence, occurrence lifting, and the existing minimum/attainment
lemmas of `Online.BinPacking.Basic`. -/
theorem solve_spec (items : List ℕ) (C : ℕ) :
    ((solve items C).isSome ↔ ∀ a ∈ items, a ≤ C) ∧ ∀ k bs, solve items C = some (k,bs) →
      Packs items.get C univ bs ∧ IsPacking items C (sizes items bs) ∧ bs.length = k ∧
      (∀ ds, IsPacking items C ds → k ≤ ds.length) ∧
      ∀ fit : ∀ a ∈ items, a ≤ C, k = optBins items C fit := by
  by_cases fit : ∀ a ∈ items, a ≤ C
  · rw [solve,ite_eq_left fit]; refine ⟨⟨fun _ => fit,fun _ => rfl⟩,?_⟩
    rintro k bs ret; cases ret
    let U : Finset (Fin items.length) := univ
    let out := ((layer items.get C U items.length).lookup U).getD []
    have best : Best items.get C U out := layer_best _ _ _ _ _ (by rfl) (by simp [U])
      (fun i _ => fit _ (List.get_mem ..))
    have valid := isPacking_sizes items C best.1
    have lower (ds) (ok : IsPacking items C ds) : out.length ≤ ds.length := by
      obtain ⟨D,pack,sz⟩ := lift_packing _ _ _ ok
      have lex := (OpenBinScore.key_le_iff (active_le best.1) (active_le pack)).mp (best.2 D pack)
      exact (show out.length ≤ D.length by rcases lex with h|⟨h,_⟩ <;> omega).trans sz
    refine ⟨best.1,valid,rfl,lower,?_⟩; intro hf
    obtain ⟨ds,count,ok⟩ := exists_packing_optBins hf
    exact le_antisymm ((lower _ ok).trans_eq count) (by simpa [sizes] using optBins_le hf valid)
  · simp [solve,fit]

private theorem pad {items : List ℕ} {C bins} (h : IsPacking items C bins) (k : ℕ) :
    IsPacking items C (bins ++ List.replicate k []) := by
  constructor
  · simpa using h.1
  · intro b m; rcases List.mem_append.mp m with m|m
    · exact h.2 b m
    · have eq := (List.mem_replicate.mp m).2; subst b; simp

-- That definition requires exactly K bins while the solver minimizes occupied bins; padding with
-- empty bins bridges the conventions in both directions, including an empty input or zero budget.
-- In particular it fails for every K once an item exceeds C, since solve then returns none.
/-- **Exact threshold for the original `BinPackingFeasible` decision.**
`BinPackingFeasible (items, C, K)` holds exactly when `solve items C = some (k, bs)` for some
`k ≤ K` and some `bs`.

Source: repository's `binPackingFeasible_iff_exists`, and padding proved here. -/
theorem budget_iff (items : List ℕ) (C K : ℕ) :
    (∃ k bs, solve items C = some (k,bs) ∧ k ≤ K) ↔ BinPackingFeasible (items,C,K) := by
  obtain ⟨accept,spec⟩ := solve_spec items C; constructor
  · rintro ⟨k,bs,ret,le⟩; obtain ⟨_,ok,len,_,_⟩ := spec k bs ret
    apply binPackingFeasible_iff_exists.mpr
    refine ⟨_,?_,pad ok (K-k)⟩; simp [sizes,len,Nat.add_sub_of_le le]
  · intro yes; obtain ⟨ds,len,ok⟩ := binPackingFeasible_iff_exists.mp yes
    obtain ⟨⟨k,bs⟩,ret⟩ := Option.isSome_iff_exists.mp (accept.mpr (fits_of_packing ok))
    exact ⟨_,_,ret,((spec _ _ ret).2.2.2.1 ds ok).trans_eq len⟩

end Cslib.Algorithms.Lean.OfflinePacking
