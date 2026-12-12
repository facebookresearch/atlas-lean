/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.StableLatticeCompactGroup

open MetaMathlibExt.StableLattice

-- The identity matrix lies in `GL_n(O)`.
example {K : Type*} [Field K] (O : Subring K) : (1 : GL (Fin 2) K) ∈ integralGL O :=
  (integralGL O).one_mem

-- A representation of a finite discrete group over a field with an open principal subring.
example {K : Type*} [Field K] [TopologicalSpace K] (O : Subring K) (hO : IsOpen (O : Set K))
    [IsPrincipalIdealRing O] [IsFractionRing O K] {Φ : Type*} [Group Φ] [TopologicalSpace Φ]
    [DiscreteTopology Φ] [Finite Φ] (ρ : Φ →* GL (Fin 3) K) :
    ∃ P : GL (Fin 3) K, ∀ s : Φ, P⁻¹ * ρ s * P ∈ integralGL O :=
  exists_conj_mem_integralGL O hO ρ continuous_of_discreteTopology
