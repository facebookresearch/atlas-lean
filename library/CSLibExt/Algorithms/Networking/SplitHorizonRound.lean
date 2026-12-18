/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Networking.DistanceVector

/-!
# A round of split horizon or poison reverse

Fix a destination in a simple graph with natural-number link costs. When routers use only
advertisements from the previous round, omitting an advertisement (split horizon) and advertising
`⊤` (poison reverse) have the same effect on the minimum in `DistanceVector.step`. Both rules
mask a router's estimate only for the recipient it records as its next hop.

## References

* Alex C. Snoeren, *Distance-vector Routing*, Lecture 13 of CSE 123: Computer Networks,
  UC San Diego, Fall 2010, slides 5 and 15.
  <https://cseweb.ucsd.edu/classes/fa10/cse123/lectures/123-fa10-l13.pdf>
-/

@[expose] public section

namespace Cslib.Algorithms.Networking.DistanceVector

variable {V : Type*} [DecidableEq V]

/-- **Split-horizon or poison-reverse round.** For a fixed destination `y`, let `D` be the old
estimates and `hop` the old optional next hops. In the round on `G` with natural-number link
costs `c`, receiver `x` uses `step` with the estimate from `v` replaced by `⊤` exactly when
`hop v = some x`. No earlier advertisement is reused. The new estimate `D' x` is zero at `y`
and otherwise the minimum of link cost plus effective advertisement over the neighbors of `x`,
with the empty minimum equal to `⊤`. The new next hop `hop' x` is absent at `y` and at every
infinite estimate; otherwise it is any neighbor attaining that minimum. The old tables are
inputs, with no requirement that an old next hop is still adjacent after a link failure.

Source: Alex C. Snoeren, *Distance-vector Routing*, CSE 123, Fall 2010, slides 5 and 15. -/
def IsSplitHorizonStep (G : SimpleGraph V) (c : V → V → ℕ) (y : V)
    (D : V → ℕ∞) (hop : V → Option V) (D' : V → ℕ∞) (hop' : V → Option V) : Prop :=
  let advertised := fun x v ↦ if hop v = some x then ⊤ else D v
  ∀ x, D' x = step G c (fun v _ ↦ advertised x v) x y ∧
    if x = y then hop' x = none else
      match hop' x with
      | none => D' x = ⊤
      | some v => G.Adj x v ∧ D' x ≠ ⊤ ∧ D' x = (c x v : ℕ∞) + advertised x v

/-- **Pointwise characterization of a split-horizon or poison-reverse round.** For destination
`y`, after masking each advertisement only to its sender's recorded next hop, add the cost from
receiver to sender to obtain a candidate. The destination has new estimate zero and no next hop.
Off the destination, a receiver with no new next hop has infinite estimate and all adjacent
candidates are infinite (including the case of no neighbors). A receiver with new next hop `v`
has a finite estimate equal to the candidate through `v`, an adjacent vertex, and no larger than
any adjacent candidate. These conditions are necessary and sufficient. -/
theorem isSplitHorizonStep_iff {G : SimpleGraph V} {c : V → V → ℕ} {y : V}
    {D D' : V → ℕ∞} {hop hop' : V → Option V} :
    IsSplitHorizonStep G c y D hop D' hop' ↔
      let candidate := fun x v ↦ (c x v : ℕ∞) + (if hop v = some x then ⊤ else D v)
      ∀ x, if x = y then D' x = 0 ∧ hop' x = none else
        match hop' x with
        | none => D' x = ⊤ ∧ ∀ v, G.Adj x v → candidate x v = ⊤
        | some v => G.Adj x v ∧ D' x ≠ ⊤ ∧ D' x = candidate x v ∧
            ∀ w, G.Adj x w → D' x ≤ candidate x w := by
  simp only [IsSplitHorizonStep, step]
  apply forall_congr'
  intro x
  split_ifs with hx
  · rfl
  · cases hop' x with
    | none =>
      constructor
      · rintro ⟨hd, ht⟩
        refine ⟨ht, fun v hv ↦ top_le_iff.mp ?_⟩
        exact (ht.symm.trans hd).le.trans (iInf₂_le v hv)
      · rintro ⟨ht, hall⟩
        exact ⟨ht.trans (top_unique (le_iInf₂ fun v hv ↦ (hall v hv).ge)).symm, ht⟩
    | some v =>
      constructor
      · rintro ⟨hd, hv, hf, he⟩
        exact ⟨hv, hf, he, fun w hw ↦ hd ▸ iInf₂_le w hw⟩
      · rintro ⟨hv, hf, he, hmin⟩
        exact ⟨le_antisymm (le_iInf₂ hmin) ((iInf₂_le v hv).trans he.ge), hv, hf, he⟩

end Cslib.Algorithms.Networking.DistanceVector
