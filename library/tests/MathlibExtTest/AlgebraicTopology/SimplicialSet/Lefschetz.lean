/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SimplicialSet.Lefschetz
import Mathlib.Algebra.Field.ZMod

/-! # Fixed simplices, degenerate images and the point of the geometric realization -/

open CategoryTheory Limits Opposite HomologicalComplex
open scoped Simplicial

-- Collapsing an edge to either vertex gives trace zero on normalized one-chains: its image is
-- degenerate and must not contribute a diagonal coefficient.
example (v : (Δ[1] : SSet.{0}) _⦋0⦌) :
    let f : (Δ[1] : SSet.{0}) ⟶ Δ[1] := SSet.const v
    LinearMap.trace ℚ _ ((SSet.normalizedChainComplexMap f (ModuleCat.of ℚ ℚ)).f 1).hom = 0 := by
  intro f
  rw [SSet.trace_normalizedChains_eq_card_fixed]
  have : IsEmpty {x : (Δ[1] : SSet.{0}).nonDegenerate 1 // f.app _ x.val = x.val} :=
    ⟨fun ⟨x, hx⟩ => x.property ⟨0, by decide, SimplexCategory.const ⦋1⦌ ⦋0⦌ 0, v, hx⟩⟩
  simp

-- On Δ[1] the alternating count for the identity is 2 − 1 = 1. Thus over 𝔽₂ the zero trace on
-- vertices does not prevent the realized map from having a fixed point.
example :
    let X := (Δ[1] : SSet.{0})
    let f := 𝟙 X
    let R := ModuleCat.of (ZMod 2) (ZMod 2)
    (∑ n ∈ Finset.range 2, (-1 : ZMod 2) ^ n *
      LinearMap.trace (ZMod 2) _ (homologyMap (SSet.chainComplexMap f R) n).hom) = 1 ∧
      ∃ z : SSet.toTop.obj X, SSet.toTop.map f z = z := by
  intro X f R
  have hc (n : ℕ) : Nat.card {x : X.nonDegenerate n // f.app _ x.val = x.val} =
      (2 : ℕ).choose (n + 1) := by
    let e : {x : X.nonDegenerate n // f.app _ x.val = x.val} ≃ X.nonDegenerate n :=
      ⟨Subtype.val, fun x => ⟨x, rfl⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Nat.card_congr e, Nat.card_congr (SSet.stdSimplex.nonDegenerateEquiv' (n := 1) (d := n)),
      Nat.card_eq_fintype_card]
    exact (Fintype.card_finset_len (α := Fin 2) (n + 1)).trans (by rw [Fintype.card_fin])
  have h := SSet.lefschetz_eq_alternating_fixed_simplices f (ZMod 2) 1
  simp only [hc] at h
  norm_num [Finset.sum_range_succ, Nat.choose] at h
  refine ⟨?_, (SSet.exists_fixed_of_lefschetz_ne_zero f (ZMod 2) 1 ?_).2⟩
  · simpa [Finset.sum_range_succ] using h
  · simp [Finset.sum_range_succ, h]

-- A transposition of two discrete vertices has trace zero over ℚ, despite each column
-- having a nonzero coefficient.
example :
    let X : SSet.{0} := (Functor.const _).obj Bool
    let f : X ⟶ X := (Functor.const _).map (↾Bool.not)
    LinearMap.trace ℚ _ ((SSet.normalizedChainComplexMap f (ModuleCat.of ℚ ℚ)).f 0).hom = 0 := by
  intro X f
  let e : X.nonDegenerate 0 ≃ Bool := ⟨Subtype.val, fun x => ⟨x, by simp⟩, fun _ => rfl,
    fun _ => rfl⟩
  have : Finite (X.nonDegenerate 0) := Finite.of_equiv _ e.symm
  rw [SSet.trace_normalizedChains_eq_card_fixed]
  have : IsEmpty {x : X.nonDegenerate 0 // f.app _ x.val = x.val} := ⟨fun ⟨x, h⟩ => by
    change Bool.not x.val = x.val at h
    exact Bool.not_ne_self x.val h⟩
  simp
