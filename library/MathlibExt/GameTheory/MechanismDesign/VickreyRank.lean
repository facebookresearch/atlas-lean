/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.VickreyWinner

/-! # Vickrey prices under monotone recoding -/

@[expose] public section

open Set Function
open MathlibExt.Probability.Statistics.Measurement

namespace MathlibExt.GameTheory.MechanismDesign

/-- **Monotone recoding of the Vickrey price.** Let there be at least two bids, all in `S`, and
let `f` be nondecreasing on `S`. Recoding every bid by `f` changes the Vickrey price, the
second-highest bid counted with multiplicity, from `vickreyPrice b` to `f (vickreyPrice b)`.
`f` need not be strictly increasing, so it may create ties. The statement is about the price
only; it does not say that the winning bidder stays the same. -/
theorem vickreyPrice_monotone_transform {m : ℕ} [Nonempty (Fin m)] (hm : 2 ≤ m)
    {b : Fin m → ℝ} {f : ℝ → ℝ} {S : Set ℝ} (hf : MonotoneOn f S) (hb : ∀ i, b i ∈ S) :
    vickreyPrice (fun i => f (b i)) = f (vickreyPrice b) := by
  rw [vickreyPrice_eq_orderStatistic hm, vickreyPrice_eq_orderStatistic hm]
  let k : Fin m := ⟨m - 2, by omega⟩
  change orderStatistic (f ∘ b) k = f (orderStatistic b k)
  have hcomp : Monotone ((f ∘ b) ∘ Tuple.sort b) := fun i j hij =>
    hf (hb _) (hb _) (Tuple.monotone_sort b hij)
  exact congrFun (Tuple.unique_monotone (Tuple.monotone_sort (f ∘ b)) hcomp) k

end MathlibExt.GameTheory.MechanismDesign
