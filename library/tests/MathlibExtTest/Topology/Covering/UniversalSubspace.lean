/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.UniversalSubspace
import MathlibExt.Topology.Covering.Lemmas
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PiOneMapComposition
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.LocallyConvex

open Set Function Topology FundamentalGroup

-- Hatcher's torus slice: each component in the plane above the first coordinate circle
-- covers the entire slice and has no nontrivial loops.
private abbrev S := AddCircle (1 : ℝ)

private abbrev torusMap : ℝ × ℝ → S × S := Prod.map ((↑) : ℝ → S) ((↑) : ℝ → S)

private abbrev slice : Set (S × S) := {v | v.2 = 0}

private def sliceHomeo : S ≃ₜ slice where
  toFun v := ⟨(v, 0), rfl⟩
  invFun v := v.val.1
  left_inv _ := rfl
  right_inv v := Subtype.ext (Prod.ext rfl v.2.symm)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

example (u : torusMap ⁻¹' slice) :
    let q := (connectedComponent u).domRestrict (slice.restrictPreimage torusMap)
    IsCoveringMap q ∧ Surjective q ∧ SimplyConnectedSpace (connectedComponent u) := by
  have hp := (AddCircle.isCoveringMap_coe (1 : ℝ)).prodMap (AddCircle.isCoveringMap_coe (1 : ℝ))
  have hquot := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toIsQuotientMap
  have : ConnectedSpace S := hquot.surjective.connectedSpace hquot.continuous
  have : LocallyPathConnectedSpace S := hquot.locallyPathConnectedSpace
  have := sliceHomeo.surjective.connectedSpace sliceHomeo.continuous
  have := sliceHomeo.locallyPathConnectedSpace
  let a := sliceHomeo 0
  apply hp.universal_preimage_component slice a
  let j := ContinuousMap.subtypeVal slice
  let r : C(S × S, slice) := ⟨fun v ↦ sliceHomeo v.1, sliceHomeo.continuous.comp continuous_fst⟩
  have h : r.comp j = ContinuousMap.id slice :=
    ContinuousMap.ext (fun v ↦ sliceHomeo.apply_symm_apply v)
  have h0 : r (j a) = a := DFunLike.congr_fun h a
  have comp : (mapOfEq r h0).comp (map j a) = MonoidHom.id _ := by
    rw [← mapOfEq_rfl j a, ← mapOfEq_comp j r rfl h0 (DFunLike.congr_fun h a)]
    exact (mapOfEq_congr h _ rfl).trans (mapOfEq_id _ rfl)
  exact (show LeftInverse (mapOfEq r h0) (map j a) from DFunLike.congr_fun comp).injective

-- A homotopy consequence for arbitrary subspaces: paths in one lifted component with the
-- same endpoints are homotopic within that component, not merely in the whole cover.
example {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] [SimplyConnectedSpace E]
    {p : E → X} (hp : IsCoveringMap p) (A : Set X) [ConnectedSpace A]
    [LocallyPathConnectedSpace A] (a : A) (hi : Injective (map (ContinuousMap.subtypeVal A) a))
    (u : p ⁻¹' A) {v w : connectedComponent u} (c d : Path v w) : c.Homotopic d := by
  have := (hp.universal_preimage_component A a hi u).2.2
  exact SimplyConnectedSpace.paths_homotopic c d
