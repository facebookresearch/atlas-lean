/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import MathlibExt.GraphTheory.RamseyInducedSizes.PetalSwitches
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# A walk of petal families and their unions

Each step is represented by its common family, its entering low petal, and its departing high
petal. The bounds on the common union and the current union apply even when `s = 0`.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- A path through `s`-petal subfamilies of `L ∪ H` from `H` to `L`, equipped at each proper
step with its entering member of `L`, its departing member of `H`, and its common remainder. -/
public structure PetalWalk {V : Type*} [DecidableEq V] (L H : Finset (Finset V)) (s : ℕ) where
  /-- The petal family at a switching index. -/
  chosen : ℕ → Finset (Finset V)
  /-- The family remaining unchanged in this step. -/
  kept : ℕ → Finset (Finset V)
  /-- The entering petal. -/
  enter : ℕ → Finset V
  /-- The departing petal. -/
  leave : ℕ → Finset V
  /-- Initial family. -/
  first : chosen 0 = H
  /-- Terminal family. -/
  last : chosen s = L
  /-- At each valid time, the family is contained in the two groups and has the prescribed size. -/
  state : ∀ i ≤ s, chosen i ⊆ L ∪ H ∧ (chosen i).card = s
  /-- One exchange between the specified groups gives both adjacent states. -/
  step : ∀ i < s, enter i ∈ L ∧ leave i ∈ H ∧ enter i ∉ kept i ∧ leave i ∉ kept i ∧
    chosen i = insert (leave i) (kept i) ∧ chosen (i + 1) = insert (enter i) (kept i)

/-- Disjoint groups of `s` petals admit a complete path of individual exchanges. -/
public theorem petalWalk_nonempty {V : Type*} [DecidableEq V] {L H : Finset (Finset V)} {s : ℕ}
    (hL : L.card = s) (hH : H.card = s) (hd : Disjoint L H) : Nonempty (PetalWalk L H s) := by
  classical
  obtain ⟨T,h0,h1,ht,hs⟩ := exists_petal_switches s L H hL hH hd
  have hc (i : ℕ) : ∃ x y : Finset V, ∃ C : Finset (Finset V), i < s →
      x ∈ L ∧ y ∈ H ∧ x ∉ C ∧ y ∉ C ∧ T i = insert y C ∧ T (i + 1) = insert x C := by
    by_cases hi : i < s
    · obtain ⟨x,hx,y,hy,C,hxc,hyc,hTi,hTi'⟩ := hs i hi
      exact ⟨x,y,C,fun _ => ⟨hx,hy,hxc,hyc,hTi,hTi'⟩⟩
    · exact ⟨∅,∅,∅,fun h => (hi h).elim⟩
  choose x y C h using hc
  exact ⟨⟨T,C,x,y,h0,h1,ht,h⟩⟩

/-- For a family of petals of size at most `k`, the union of any `s` of them has size at most
`s k`, without needing disjointness. -/
public theorem petal_union_card_le {V : Type*} [DecidableEq V] (T : Finset (Finset V)) (k : ℕ)
    (h : ∀ x ∈ T, x.card ≤ k) : (T.biUnion id).card ≤ T.card * k := by
  calc
    _ ≤ ∑ x ∈ T, x.card := card_biUnion_le
    _ ≤ ∑ _x ∈ T, k := sum_le_sum h
    _ = _ := by simp

end MathlibExt.GraphTheory.RamseyInducedSizes
