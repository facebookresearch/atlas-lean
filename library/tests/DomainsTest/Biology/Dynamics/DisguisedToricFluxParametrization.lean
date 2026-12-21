/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.DisguisedToricFluxParametrization
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Consequences and a non-vacuity check of the flux parametrization

`simplyConnectedSpace_disguisedToricLocus` and `disguisedToricFluxCone_nonempty` derive
consequences of `WantedExt.Biology.DisguisedToricFluxParametrizationWanted.fluxParametrization`,
and `contractibleSpace_emptyGraph` applies it to the E-graph with no vertices, whose hypotheses
hold.
-/

@[expose] public section

namespace DomainsTest.Biology.Dynamics.DisguisedToricFluxParametrization

open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.DisguisedToricFluxParametrizationWanted

/-- The disguised toric locus is simply connected, as every contractible space is. -/
private theorem simplyConnectedSpace_disguisedToricLocus (n : ℕ) (G : EGraph n)
    (h_nonempty : G.disguisedToricLocus.Nonempty)
    (h_kinetic : ∀ κ : G.Edge → ℝ, Positive κ →
      G.kineticSubspace κ = G.stoichiometricSubspace) :
    SimplyConnectedSpace G.disguisedToricLocus :=
  have := (fluxParametrization n G h_nonempty h_kinetic).2.1
  inferInstance

/-- A nonempty disguised toric locus has a nonempty disguised toric flux cone. -/
private theorem disguisedToricFluxCone_nonempty (n : ℕ) (G : EGraph n)
    (h_nonempty : G.disguisedToricLocus.Nonempty)
    (h_kinetic : ∀ κ : G.Edge → ℝ, Positive κ →
      G.kineticSubspace κ = G.stoichiometricSubspace) :
    G.disguisedToricFluxCone.Nonempty := by
  obtain ⟨Ψ, -⟩ := (fluxParametrization n G h_nonempty h_kinetic).1 (fun _ => 1)
    fun _ => one_pos
  obtain ⟨κ, hκ⟩ := h_nonempty
  exact ⟨_, (Ψ.symm ⟨κ, hκ⟩).2.2⟩

/-- The E-graph with no vertices and no edges. -/
private def emptyGraph (n : ℕ) : EGraph n where
  vertices := ∅
  edges := ∅
  endpoints := by simp
  loopless := by simp

/-- The hypotheses of `fluxParametrization` hold for the empty E-graph, so the theorem applies
to it. -/
private theorem contractibleSpace_emptyGraph (n : ℕ) :
    ContractibleSpace (emptyGraph n).disguisedToricLocus := by
  have hE : IsEmpty (emptyGraph n).Edge := ⟨fun e => by simpa [emptyGraph] using e.2⟩
  have hne : (emptyGraph n).disguisedToricLocus.Nonempty := by
    refine ⟨fun e => (hE.false e).elim, fun e => (hE.false e).elim, emptyGraph n,
      fun e => (hE.false e).elim, fun e => (hE.false e).elim, fun _ => rfl, fun _ => 1,
      fun _ => one_pos, fun z => ?_⟩
    simp [Finset.univ_eq_empty]
  have hk : ∀ κ : (emptyGraph n).Edge → ℝ, Positive κ →
      (emptyGraph n).kineticSubspace κ = (emptyGraph n).stoichiometricSubspace := by
    intro κ _
    have h1 : (emptyGraph n).stoichiometricSubspace = ⊥ := by
      rw [EGraph.stoichiometricSubspace_eq, Submodule.span_eq_bot]
      rintro v ⟨e, -⟩
      exact (hE.false e).elim
    have h2 : ∀ x, (emptyGraph n).massActionField κ x = 0 := by
      intro x
      have h0 : (emptyGraph n).translatedNetwork.massActionField κ x = 0 := by
        funext s
        simp [ReactionNetwork.massActionField]
      simp [EGraph.massActionField, h0]
    rw [h1, EGraph.kineticSubspace, Submodule.span_eq_bot]
    rintro v ⟨x, -, rfl⟩
    exact h2 x
  exact (fluxParametrization n _ hne hk).2.1

end DomainsTest.Biology.Dynamics.DisguisedToricFluxParametrization
