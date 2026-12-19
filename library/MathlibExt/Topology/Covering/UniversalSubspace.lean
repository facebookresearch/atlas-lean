/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Geometry.Manifold.ChartedSpace
import MathlibExt.Topology.Covering.Lemmas
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality

/-!
# Universal covers over fundamental-group-injective subspaces

If the inclusion of a connected, locally path-connected subspace induces an injection on
fundamental groups, each connected component of its preimage in a universal cover is a
universal cover of the subspace. The components are taken in the preimage, not in the full
total space. It is enough to check injectivity at one point of the subspace.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §1.B,
  preliminary observation in the proof of Theorem 1B.11, p. 94. Page numbers here are those
  of that edition.
-/

open Topology Set Function FundamentalGroup CategoryTheory

namespace IsCoveringMap

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {p : E → X}

private lemma injective_at_of_pathConnected {A : Type*} [TopologicalSpace A] [PathConnectedSpace A]
    (i : C(A, X)) {a : A} (h : Injective (map i a)) (b : A) : Injective (map i b) := by
  let c := PathConnectedSpace.somePath a b
  let F := fundamentalGroupMulEquivOfPath c
  let G := fundamentalGroupMulEquivOfPath (c.map i.continuous)
  have eqn (z : FundamentalGroup A a) : map i b (F z) = G (map i a z) :=
    map_fundamentalGroupMulEquivOfPath i c z
  intro v w he
  obtain ⟨v, rfl⟩ := F.surjective v
  obtain ⟨w, rfl⟩ := F.surjective w
  rw [eqn, eqn] at he
  exact congrArg F (h (G.injective he))

/-- **Each component over a fundamental-group-injective subspace is a universal cover.**
Let $p:E\to X$ be a covering map with $E$ simply connected. Let $A\subseteq X$ be connected
and locally path-connected, and suppose the inclusion induces an injection
$\pi_1(A,a)\to\pi_1(X,a)$ at some $a\in A$. For any $u\in p^{-1}(A)$, let $D$ be its connected
component in $p^{-1}(A)$ with the subspace topology. Then $p|_D:D\to A$ is a surjective
covering map and $D$ is simply connected.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=103),
online edition, §1.B, preliminary observation in the proof of Theorem 1B.11, p. 94, for a
universal cover of the base. Here surjectivity is concluded over $A$ from the chosen point of
its preimage, not assumed over all of $X$. -/
public theorem universal_preimage_component [SimplyConnectedSpace E] (hp : IsCoveringMap p)
    (A : Set X) [ConnectedSpace A] [LocallyPathConnectedSpace A] (a : A)
    (hi : Injective (map (ContinuousMap.subtypeVal A) a)) (u : p ⁻¹' A) :
    let q := (connectedComponent u).domRestrict (A.restrictPreimage p)
    IsCoveringMap q ∧ Surjective q ∧ SimplyConnectedSpace (connectedComponent u) := by
  have hr := hp.restrictPreimage A
  -- Covering charts identify open neighbourhoods in the restricted total space with ones in A.
  let ch (z : p ⁻¹' A) := (hr.isLocalHomeomorph z).choose
  let charts : ChartedSpace A (p ⁻¹' A) :=
    { atlas := range ch
      chartAt := ch
      mem_chart_source := fun z ↦ (hr.isLocalHomeomorph z).choose_spec.1
      chart_mem_atlas := mem_range_self }
  have := ChartedSpace.locallyPathConnectedSpace A (p ⁻¹' A)
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := A)
  have hq := hr.domRestrict_connectedComponent u
  have hpc : PathConnectedSpace (connectedComponent u : Set (p ⁻¹' A)) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((pathComponent_eq_connectedComponent u) ▸ (isPathConnected_pathComponent (x := u)))
  refine ⟨hq, hr.surjective_domRestrict_connectedComponent u, ?_⟩
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨hpc, fun b c ↦ ?_⟩
  let q : C(connectedComponent u, A) := ⟨_, hq.continuous⟩
  let j := (ContinuousMap.subtypeVal (p ⁻¹' A)).comp
    (ContinuousMap.subtypeVal (connectedComponent u))
  let i := ContinuousMap.subtypeVal A
  -- After projection into X the loop is null: it already contracts in E.
  have hc : (c.map j.continuous).Homotopic (Path.refl (j b)) :=
    SimplyConnectedSpace.paths_homotopic ..
  have hcX := hc.map (⟨p, hp.continuous⟩ : C(E, X))
  have hv : map i (q b) (fromPath (.mk (c.map q.continuous))) = 1 := by
    apply End.ext
    change (Path.Homotopic.Quotient.mk (c.map q.continuous)).map i = _
    rw [← Path.Homotopic.Quotient.mk_map]
    exact Path.Homotopic.Quotient.eq.mpr hcX
  have hv' := injective_at_of_pathConnected i hi (q b) (hv.trans (map_one _).symm)
  -- Injectivity first for the subspace and then for the covering recovers nullity upstairs.
  apply Path.Homotopic.Quotient.eq.mp
  apply hq.injective_path_homotopic_map b b
  exact congrArg End.asHom hv'

end IsCoveringMap
