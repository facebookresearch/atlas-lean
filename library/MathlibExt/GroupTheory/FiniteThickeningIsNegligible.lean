/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import MathlibExt.GroupTheory.RightFolnerSequence
import Mathlib.Algebra.BigOperators.Field

/-!
# Finite thickening along right Følner sequences

In a countable group, any finite thickening of a right Følner sequence has negligible
relative excess. The proof bounds the excess by the sum of the one-sided right-translation
boundaries. No symmetry or identity-element assumption on the thickening set is needed.

## Main results

* `MathlibExt.GroupTheory.FiniteThickeningIsNegligibleWanted.finite_thickening_is_negligible`:
  the cardinality of the excess divided by the original cardinality tends to zero.

## References

* T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*,
  [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), Lemma 5.11 and its proof.
-/

@[expose] public section

open Filter
open scoped Topology Pointwise

namespace MathlibExt.GroupTheory.FiniteThickeningIsNegligibleWanted

/-- Finite thickening is negligible along a right Følner sequence.

For a right Følner sequence `F` in a countable group `G` and any finite set `S`, the
cardinality of `(F n * S) \ F n`, divided by the cardinality of `F n`, tends to zero as `n`
tends to infinity.

Source: T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*,
arXiv:1707.08898v2, Lemma 5.11 and its proof. -/
public theorem finite_thickening_is_negligible {G : Type*} [Group G] [Countable G]
    [DecidableEq G] (F : ℕ → Finset G) (hF : RightFolner.IsRightFolnerSequence F)
    (S : Finset G) :
    Tendsto (fun n ↦ ((((F n * S) \ (F n)).card : ℝ) / (F n).card)) atTop (𝓝 0)
    := by
  have ht (s : G) : Tendsto
      (fun n ↦ ((RightFolner.translate (F n) s \ F n).card : ℝ) / (F n).card)
      atTop (𝓝 0) := by
    refine ((RightFolner.isRightFolnerSequence_iff_sdiff F).mp hF).2 s |>.congr'
      (Eventually.of_forall fun n ↦ ?_)
    dsimp only
    rw [Finset.card_sdiff_comm (RightFolner.card_translate (F n) s)]
  have hsum : Tendsto
      (fun n ↦ ∑ s ∈ S, ((RightFolner.translate (F n) s \ F n).card : ℝ) / (F n).card)
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum S (fun s _ ↦ ht s)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun n ↦ ?_)
  have hcover : (F n * S) \ F n ⊆
      S.biUnion (fun s ↦ RightFolner.translate (F n) s \ F n) := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hx, hnot⟩
    rcases Finset.mem_mul.mp hx with ⟨f, hf, s, hs, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_sdiff.mpr
      ⟨Finset.mem_map.mpr ⟨f, hf, rfl⟩, hnot⟩⟩
  have hcard := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  calc
    (((F n * S) \ F n).card : ℝ) / (F n).card ≤
        (∑ s ∈ S, ((RightFolner.translate (F n) s \ F n).card : ℝ)) / (F n).card :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)
    _ = ∑ s ∈ S, ((RightFolner.translate (F n) s \ F n).card : ℝ) / (F n).card := by
      exact Finset.sum_div _ _ _

end MathlibExt.GroupTheory.FiniteThickeningIsNegligibleWanted
