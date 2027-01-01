/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.FiniteQuiverSlicing

open CategoryTheory CategoryTheory.Limits
open MathlibExt.CategoryTheory.DerivedQuiverStability
open WantedExt.CategoryTheory.DerivedQuiverStabilityWanted
open scoped ZeroObject

attribute [local instance] HasDerivedCategory.standard

variable (k V : Type) [Field k] [Quiver V] [Fintype V] (Z : VertexCharges V)

-- The zero object lies in every slice, including at integral phases.
example : slicing k Z 0 0 ∧ slicing k Z 1 0 :=
  ⟨(finite_quiver_slicing k V Z).zero _, (finite_quiver_slicing k V Z).zero _⟩

-- In contrast, no nonzero object can lie in two ordered slices.
example (a b : ℝ) (hlt : b < a) (K : D k V) (ha : slicing k Z a K) (hb : slicing k Z b K) :
    IsZero K := by
  have := (finite_quiver_slicing k V Z).hom_vanishing a b hlt K K ha hb
  exact (IsZero.iff_id_eq_zero K).mpr (Subsingleton.elim _ _)

-- The tower for a nonzero bounded object has an actual first factor.
example (K : D k V) (hk : Bounded k V K) (hn : ¬ IsZero K) :
    ∃ (F : HNFiltration k Z K) (i : Fin F.length), ¬ IsZero (F.pieces i) := by
  obtain ⟨F⟩ := (finite_quiver_slicing k V Z).harderNarasimhan K hk
  exact ⟨F, ⟨0, F.length_pos _ hn⟩, F.nonzero _⟩

-- The support constant remains strictly positive with no vertices.
example [IsEmpty V] : ∃ (C : ℝ) (W : VertexCharges V), 0 < C ∧
    ∀ (a : ℝ) (K : D k V) (hs : slicing k W a K),
      C * numericalNorm k V K hs.1 ≤ ‖derivedCharge k V W.charge K hs.1‖ := by
  let W : VertexCharges V := ⟨isEmptyElim, isEmptyElim⟩
  obtain ⟨C, hc, h⟩ := (finite_quiver_slicing k V W).support
  exact ⟨C, W, hc, h⟩
