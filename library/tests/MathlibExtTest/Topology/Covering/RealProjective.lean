/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.RealProjective
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.OrderOfElement

open Metric Set FundamentalGroup Projectivization
open scoped LinearAlgebra.Projectivization

-- In projective zero-space the source sphere is disconnected; the cover still has two sheets.
example (x : ℙ ℝ ℝ) : IsCoveringMap (sphereProjection (E := ℝ)) ∧
    Nat.card ((sphereProjection (E := ℝ)) ⁻¹' {x}) = 2 :=
  ⟨isQuotientCoveringMap_sphereProjection.isCoveringMap, natCard_fiber_sphereProjection x⟩

-- In every RP^(n+2), projecting any path between antipodes gives a loop of exact order two.
example {n : ℕ} (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1) (c : Path v (-v)) :
    ∃ γ : Path (sphereProjection v) (sphereProjection v),
      sphereProjection ∘ c = γ ∧ orderOf (fromPath (.mk γ)) = 2 := by
  have hp := isQuotientCoveringMap_sphereProjection (E := EuclideanSpace ℝ (Fin (n + 3)))
  have hv : (-1 : sphere (0 : ℝ) 1) • v = -v := Subtype.ext (neg_one_smul ℝ _)
  have hneg : sphereProjection (-v) = sphereProjection v :=
    (congrArg sphereProjection hv.symm).trans (hp.map_smul (e := v) (-1 : sphere (0 : ℝ) 1))
  let γ := (c.map sphereProjection.continuous).cast rfl hneg.symm
  refine ⟨γ, rfl, ?_⟩
  have hdim : 2 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 3))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 2 < n + 3 by omega)
  obtain ⟨F, hF⟩ := exists_fundamentalGroup_equiv_zmodTwo hdim (sphereProjection v)
  have h := (hF γ c.toContinuousMap rfl).mpr (c.target.trans (congrArg Neg.neg c.source.symm))
  have gen : F (fromPath (.mk γ)) = Multiplicative.ofAdd (1 : ZMod 2) := h
  rw [← F.orderOf_eq (fromPath (.mk γ)), gen]
  apply orderOf_eq_prime_iff.mpr
  decide

-- A closed spherical lift represents the identity, with no assumption on its starting point.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hE : 2 < Module.rank ℝ E)
    {x : ℙ ℝ E} (γ : Path x x) (Γ : C(unitInterval, sphere (0 : E) 1))
    (hl : sphereProjection ∘ Γ = γ) (hcl : Γ 1 = Γ 0) : fromPath (.mk γ) = 1 := by
  obtain ⟨F, hF⟩ := exists_fundamentalGroup_equiv_zmodTwo hE x
  apply F.injective
  rw [map_one]
  have h := (hF γ Γ hl).not.mpr (by rw [hcl]; exact ne_neg_of_mem_unit_sphere ℝ (Γ 0))
  change (F (fromPath (.mk γ))).toAdd = 0
  exact (show ∀ b : ZMod 2, b ≠ 1 → b = 0 by decide) _ h
