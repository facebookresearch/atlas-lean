/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.InputWalk
public import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# One-sided error on uniformly random bit strings

The port walk on a parsed edge list uses one block of bits per step. Grouping independent
fair bits into these blocks preserves the number of accepting words. This counts the walk's
random choices; it does not identify walk steps with multitape machine transitions.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (8 January 2007 draft,
  Theorem 7.22, p. 130)][arora2007complexity] (not read; unverified).
-/

@[expose] public section

namespace Cslib.Complexity.USTCON

open MetaMathlibExt.Complexity.KeyTheorems.USTCONInL

/-- **Blocking a finite coin string.** A string of $hk$ bits supplies $h$ successive port
choices of $k$ bits each, including when one of the dimensions is zero. -/
def coinBlocks (h k : ℕ) : (Fin (h * k) → Bool) ≃ (Fin h → Fin k → Bool) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

/-- **The edge-list walk driven by a single coin string.** Partition the coins into blocks
of the binary width of the input length. Use each block as the index for one walk step;
accept exactly when the validated instance's target is visited within the walk horizon. -/
def runWalk (x : List Bool) (r : Fin (walkHorizon x.length * x.length.size) → Bool) : Bool :=
  walkAnswer x (coinBlocks _ _ r)

/-- **No accepting coin strings on a no-instance.** For every input rejected by the
connectivity predicate, the bounded edge-list walk rejects every string of random bits. -/
theorem runWalk_reject (x : List Bool) (hx : ustconDec x = false)
    (r : Fin (walkHorizon x.length * x.length.size) → Bool) : runWalk x r = false := by
  exact Bool.eq_false_iff.mpr fun h => Bool.noConfusion ((walkAnswer_sound x _ h).symm.trans hx)

/-- **Accepting coin strings for the edge-list walk.** For a yes-instance, let $b$ be the
walk horizon times the number of bits per port. At least two thirds of all $2^b$ strings
of length $b$ make the encoded walk accept. -/
theorem runWalk_count (x : List Bool) (hx : ustconDec x = true) :
    2 * 2 ^ (walkHorizon x.length * x.length.size) ≤ 3 * Set.ncard {r | runWalk x r = true} := by
  classical
  let good := {r | walkAnswer x r = true}
  have eqn : {r | runWalk x r = true} = (coinBlocks _ _) ⁻¹' good := rfl
  rw [eqn, Set.ncard_preimage_of_injective_subset_range (coinBlocks _ _).injective
    (by simp)]
  have hs : good = ↑(Finset.univ.filter fun r => walkAnswer x r = true) := by ext; simp [good]
  rw [hs, Set.ncard_coe_finset, Nat.mul_comm (walkHorizon x.length), pow_mul]
  exact walkAnswer_count x hx

end Cslib.Complexity.USTCON
