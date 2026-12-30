/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
import MathlibExt.Combinatorics.ParisHarrington

/-!
# Finite Ramsey bounds for subsets of fixed size

A subset of a Paris–Harrington homogeneous set remains homogeneous. Only the empty subset
needs to be colored when the arity is zero.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

/-- **Finite uniform Ramsey theorem.** For every finite palette $C$ and all natural numbers
$r,k$, some initial segment $\{0,\ldots,N-1\}$ has the following property: every coloring of
its $r$-subsets by $C$ extends one color over all the $r$-subsets of a $k$-element set. The
coloring is represented by a function on finite subsets of the naturals whose other values are
ignored. -/
public theorem finite_uniform_ramsey (C : Type*) [Finite C] (r k : ℕ) :
    ∃ N : ℕ, ∀ χ : Finset ℕ → C, ∃ A ⊆ Finset.range N,
      A.card = k ∧ ∃ c, ∀ s ∈ A.powersetCard r, χ s = c := by
  obtain rfl | hr := Nat.eq_zero_or_pos r
  · refine ⟨k, fun χ ↦ ⟨Finset.range k, Finset.Subset.rfl, Finset.card_range k, χ ∅, ?_⟩⟩
    intro s hs
    rw [Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp hs).2]
  obtain ⟨q, ⟨e⟩⟩ := Finite.exists_equiv_fin C
  cases q with
  | zero => exact ⟨0, fun χ ↦ Fin.elim0 (e (χ ∅))⟩
  | succ q =>
    obtain ⟨N, hN⟩ := MathlibExt.Combinatorics.ParisHarringtonWanted.paris_harrington
      (q + 1) r (k + 1) (Nat.succ_pos _) hr (Nat.succ_pos _)
    refine ⟨N + 1, fun χ ↦ ?_⟩
    obtain ⟨H, _, hH, hsize, _, t, ht⟩ := hN (e ∘ χ)
    obtain ⟨A, hA, hk⟩ := Finset.exists_subset_card_eq ((Nat.le_succ k).trans hsize)
    refine ⟨A, fun x hx ↦ Finset.mem_range_succ_iff.mpr (Finset.mem_Icc.mp (hH (hA hx))).2,
      hk, e.symm t, ?_⟩
    intro s hs
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
    exact e.eq_symm_apply.mpr (ht s (hsub.trans hA) hcard)

end MathlibExt.Combinatorics.ConvexPosition3D
