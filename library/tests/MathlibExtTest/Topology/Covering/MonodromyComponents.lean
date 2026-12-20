/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.MonodromyComponents
import Mathlib.Topology.Connected.LocallyPathConnected

open Set Topology

variable {X E : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} (hp : IsCoveringMap p)

-- When path components are components, the correspondence is the usual one with connected
-- components, including its value on each representative of the fibre.
example [PathConnectedSpace X] [LocallyPathConnectedSpace E] (x : X) :
    let := hp.fundamentalGroupMulAction x
    ∃ φ : MulAction.orbitRel.Quotient (FundamentalGroup X x) (p ⁻¹' {x}) ≃ ConnectedComponents E,
      ∀ a : p ⁻¹' {x}, φ ⟦a⟧ = ConnectedComponents.mk a.val := by
  let := hp.fundamentalGroupMulAction x
  exact ⟨(hp.orbitEquivZerothHomotopy x).trans connectedComponentsEquivZerothHomotopy.symm,
    fun a ↦ by
      simp [hp.orbitEquivZerothHomotopy_mk a]
      rfl⟩

-- With discrete total space, even two points of the same fibre cannot be in the same orbit
-- unless they are equal. This does not use path-connectedness of the total space.
example [DiscreteTopology E] {x : X} (a b : p ⁻¹' {x})
    (g : FundamentalGroup X x) (h : hp.monodromy g.asHom a = b) : a = b := by
  have hpath := (hp.joined_iff_exists_monodromy a b).mpr ⟨g, h⟩
  apply Subtype.ext
  have hc := hpath.mem_pathComponent (mem_pathComponent_self a.val)
  exact (show b.val = a.val by simpa [pathComponent_eq_connectedComponent] using hc).symm

-- A simply connected component has trivial stabilizer even if the rest of the cover does not.
example {x : X} (e : p ⁻¹' {x}) [SimplyConnectedSpace (connectedComponent e.val)] :
    let := hp.fundamentalGroupMulAction x
    MulAction.stabilizer (FundamentalGroup X x) e = ⊥ := by
  let := hp.fundamentalGroupMulAction x
  exact (hp.component_range_eq_stabilizer e).symm.trans
    (MonoidHom.range_eq_bot_iff.mpr (Subsingleton.elim ..))
