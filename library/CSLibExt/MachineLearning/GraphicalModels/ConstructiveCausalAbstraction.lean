/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GraphicalModels.StructuralCausalModel
public import Mathlib.Data.Set.Function

/-!
# Constructive causal abstraction

A constructive causal abstraction groups the low-level endogenous variables of a structural
causal model into nonempty blocks, forgets an optional residual block, and maps each retained
block surjectively to one high-level variable. The resulting product map on assignments determines
an alignment relation on hard interventions: a low-level intervention is aligned with a high-level
intervention when the image of its set of extending assignments is exactly the corresponding set
of extending high-level assignments. The high-level intervention is determined only up to equality
of these sets: for a variable with a single value, fixing it and not fixing it have the same one.

`SCM.ExactConstructiveAbstraction` bundles such an alignment, a surjective map on exogenous
settings, and the commuting condition saying that solving after every aligned intervention agrees
with first solving the low-level model and then applying the assignment map.

## References

* [S. Beckers and J. Y. Halpern, *Abstracting Causal Models* (Definitions 3.7, 3.12–3.14
  and 3.17)][beckers2019abstracting].
* [A. Geiger et al., *Causal Abstraction: A Theoretical Foundation for Mechanistic
  Interpretability* (Definitions 25, 31 and 33, Remark 32 and (4)–(5))][geiger2025causal].
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.GraphicalModels.SCM

/-- **Exact constructive causal abstraction between finite structural causal models.**

The nonempty finsets `block y`, one for each high-level node `y`, together with `irrelevant`,
partition the low-level nodes. The surjection `valueMap y` maps assignments on `block y` to values
of `y`; their product is the assignment map `τ`. The surjection `exogenousMap` is the map `τᵁ` on
exogenous settings.

A hard intervention is represented by a target finset `W` and a total assignment `w`, whose values
outside `W` are ignored. Its extending assignments are `{x | ∀ i ∈ W, x i = w i}`. The premise of
`commutes` says that `WL ← wL` and `WH ← wH` are aligned: applying `τ` to the low-level extending
assignments gives exactly the high-level extending assignments. `commutes` compares each aligned
pair: the conclusion requires the solution maps to commute for it.

This structure is the total-map, hard-intervention, pointwise specialization for the finite acyclic
`SCM` API. Beckers–Halpern require total component maps. Geiger et al. Definitions 25 and 31 allow
partial surjective component maps, general interventionals and an order-preserving intervention map;
this structure does not represent those more general features. Instead, it compares deterministic
`SCM.solve` assignments for each exogenous setting and each aligned pair of hard interventions.

Source: [S. Beckers and J. Y. Halpern, *Abstracting Causal Models* (Definitions 3.7, 3.12–3.14
and 3.17)][beckers2019abstracting]; [A. Geiger et al., *Causal Abstraction: A Theoretical Foundation
for Mechanistic Interpretability* (Definitions 25, 31 and 33, Remark 32 and
(4)–(5))][geiger2025causal]. -/
structure ExactConstructiveAbstraction
    {αL βL αH βH : Type*} {nL nH : ℕ}
    (low : SCM αL βL nL) (high : SCM αH βH nH) where
  /-- The nonempty block of low-level nodes aligned with each high-level node. -/
  block : Fin nH → Finset (Fin nL)
  /-- The low-level nodes forgotten by the abstraction. -/
  irrelevant : Finset (Fin nL)
  /-- Every high-level node is represented by at least one low-level node. -/
  block_nonempty : ∀ y, (block y).Nonempty
  /-- Distinct high-level nodes have disjoint low-level blocks. -/
  blocks_disjoint : ∀ {y z}, y ≠ z → Disjoint (block y) (block z)
  /-- The forgotten nodes are disjoint from every retained block. -/
  irrelevant_disjoint : ∀ y, Disjoint (block y) irrelevant
  /-- The retained blocks and forgotten block cover all low-level nodes. -/
  cover : irrelevant ∪ Finset.univ.biUnion block = Finset.univ
  /-- The component map from assignments on a low-level block to its high-level value. -/
  valueMap : (y : Fin nH) → (block y → αL) → αH
  /-- Every component map is surjective. -/
  valueMap_surjective : ∀ y, Function.Surjective (valueMap y)
  /-- The map `τᵁ` from low-level to high-level exogenous settings. -/
  exogenousMap : (Fin nL → βL) → (Fin nH → βH)
  /-- The exogenous-setting map is surjective. -/
  exogenousMap_surjective : Function.Surjective exogenousMap
  /-- The product `τ` of the component maps is surjective on total endogenous assignments. -/
  assignmentMap_surjective :
    Function.Surjective (fun (x : Fin nL → αL) (y : Fin nH) => valueMap y (fun i => x i))
  /-- For every low-level exogenous setting and every aligned pair of hard interventions,
  applying `τ` after solving the intervened low-level model gives the solution of the corresponding
  intervened high-level model at `τᵁ(u)`. -/
  commutes : ∀ (u : Fin nL → βL) (WL : Finset (Fin nL)) (wL : Fin nL → αL)
      (WH : Finset (Fin nH)) (wH : Fin nH → αH),
    Set.image (fun (x : Fin nL → αL) (y : Fin nH) => valueMap y (fun i => x i))
        {x : Fin nL → αL | ∀ i ∈ WL, x i = wL i} =
        {x : Fin nH → αH | ∀ i ∈ WH, x i = wH i} →
      (fun y => valueMap y (fun i => (low.doSet WL wL).solve u i)) =
        (high.doSet WH wH).solve (exogenousMap u)

end Cslib.MachineLearning.GraphicalModels.SCM
