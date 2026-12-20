/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.RealizabilityFiniteField

open Matrix.GeneralLinearGroup

-- The reversed characteristic polynomial commutes with ring homomorphisms.
example {R S n : Type*} [CommRing R] [CommRing S] [Fintype n] [DecidableEq n]
    (M : Matrix n n R) (f : R →+* S) : (M.map f).charpolyRev = M.charpolyRev.map f :=
  Matrix.charpolyRev_map M f

-- Lemme 6.13: realizability over a subfield containing the coefficients of `det (1 - φ(s) T)`.
example {k K G n : Type*} [Field k] [Field K] [Algebra k K] [Finite K] [Group G] [Fintype n]
    [DecidableEq n] (φ : G →* GL n K)
    [IsSemisimpleModule (MonoidAlgebra K G) (Representation.asModule ((stdRep n K).comp φ))]
    (h : ∀ s : G, (φ s : Matrix n n K).charpolyRev ∈ Set.range (Polynomial.map (algebraMap k K))) :
    ∃ (ρ : G →* GL n k) (g : GL n K), ∀ s : G, φ s = g * map (algebraMap k K) (ρ s) * g⁻¹ :=
  exists_conj_map_of_charpolyRev_mem φ h
