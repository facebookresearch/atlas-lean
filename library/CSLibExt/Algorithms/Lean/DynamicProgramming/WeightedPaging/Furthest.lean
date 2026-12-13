/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.WeightedPaging

/-!
# Furthest-in-future need not minimize weighted fetching costs

At capacity two, let fetching page `0` cost `M > 1` and every other page one. With cache
`[0,1]`, request `2,1,0`. The next requests to `0` and `1` are distinct, so there is no tie at
the important eviction. Furthest-in-future pays to fetch `0` later. The weighted optimum
instead pays for two cheap fetches and keeps `0` throughout.
-/

public section

namespace Cslib.Algorithms.Lean.WeightedPaging
open OfflineCaching

/-- **Larger fetch prices cannot decrease the cost of a given trace.** Assume the cost order
is preserved by addition. The events, including the identities of the evicted pages, are the
same on both sides.

Source: additivity of the weighted objective in Bansal et al.,
[§1, p. 1](https://arxiv.org/pdf/2011.09076v2#page=1). -/
theorem bill_mono {α C : Type*} [AddCommMonoid C] [Preorder C] [IsOrderedAddMonoid C]
    {u w : α → C} (prices : ∀ p, u p ≤ w p) (es : List (CacheEvent α)) : bill u es ≤ bill w es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have step : charge u e ≤ charge w e := by cases e <;> first | exact le_rfl | apply prices
    simpa [bill] using add_le_add step ih

private theorem greedy_trace : (furthestInFuture 2 [2,1,0] [0,1]).1 =
    [.miss 2 (some 0),.hit 1,.miss 0 (some 2)] := by
  have first := (furthestInFuture_cons 2 2 [1,0] [0,1] (by decide) (by decide)).2.2.2
    (by decide) (by decide) (by decide) 0 (by decide)
  have middle := (furthestInFuture_cons 2 1 [0] [2,1] (by decide) (by decide)).1 (by decide)
  have last := (furthestInFuture_cons 2 0 [] [2,1] (by decide) (by decide)).2.2.2
    (by decide) (by decide) (by decide) 2 (by decide)
  change furthestInFuture 2 [2,1,0] [0,1] = _ at first
  rw [first]; change .miss 2 (some 0) :: (furthestInFuture 2 [1,0] [2,1]).1 = _
  rw [middle,last,furthestInFuture_nil]

private theorem alternative : (cacheLTS 2).MTr [0,1]
    [.miss 2 (some 1),.miss 1 (some 2),.hit 0] [1,0] := by
  apply Cslib.LTS.MTr.stepL (s2 := [2,0])
  · exact ⟨by decide,by decide,rfl,by decide,.rfl⟩
  apply Cslib.LTS.MTr.stepL (s2 := [1,0])
  · exact ⟨by decide,by decide,rfl,by decide,.rfl⟩
  exact .stepL ⟨by decide,.rfl⟩ .refl

/-- **Unbounded weighted gap for the existing furthest-in-future rule from a warm cache.**
Give page `0` cost `M ≥ 1` and the other pages unit cost. At capacity two, starting in
`[0,1]` on requests `[2,1,0]`, the exact offline cost is two, but furthest-in-future
costs `M+1`. It uniquely evicts page zero on the first miss. No additive charge for
initially resident pages is included on either side.

Source: unweighted optimality versus weighted fetching costs in Bansal et al.,
[§1](https://arxiv.org/pdf/2011.09076v2#page=1); this parametric example is verified here. -/
theorem warm_gap (M : ℕ) (positive : 1 ≤ M) :
    let w := fun p : ℕ => if p = 0 then M else 1
    (∃ es d, solve 2 w [0,1] [2,1,0] = some (2, es, d)) ∧
      bill w (furthestInFuture 2 [2,1,0] [0,1]).1 = M+1 := by
  let w := fun p : ℕ => if p = 0 then M else 1
  obtain ⟨accept,ok⟩ := solve_spec 2 w [0,1] [2,1,0]
  obtain ⟨⟨v,es,d⟩,ret⟩ := Option.isSome_iff_exists.mp (accept.mpr ⟨by decide,by decide⟩)
  obtain ⟨tr,req,price,best⟩ := ok _ _ _ ret
  have upper : v ≤ 2 := best.2 ⟨_,_,alternative,rfl,by simp [w,bill,charge]⟩
  have m := furthestInFuture_misses_le 2 [2,1,0] [0,1] (by decide) (by decide) es d tr req
  rw [greedy_trace] at m
  have weights (p : ℕ) : 1 ≤ w p := by dsimp [w]; split <;> omega
  have low := bill_mono weights es; rw [bill_unit,price] at low
  have val : v = 2 := le_antisymm upper ((show 2 ≤ misses es from m).trans low)
  exact ⟨⟨es,d,val ▸ ret⟩,by rw [greedy_trace]; simp [bill,charge,Nat.add_comm]⟩

end Cslib.Algorithms.Lean.WeightedPaging
