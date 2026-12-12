/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.DiscretePunctures
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Tactic

/-! Infinite puncture sets, accumulation at a missing boundary, and low-dimensional sharpness. -/

noncomputable section
open Set Metric Topology DiscretePunctures
namespace DiscretePuncturesTest
private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev L := Fin 3 → ℤ
private def lattice : L → E :=
  (PiLp.homeomorph 2 (fun _ : Fin 3 ↦ ℝ)).symm ∘ Pi.map (fun _ : Fin 3 ↦ ((↑) : ℤ → ℝ))
private lemma lat : IsClosedEmbedding lattice :=
  (PiLp.homeomorph 2 (fun _ : Fin 3 ↦ ℝ)).symm.isClosedEmbedding.comp
    (IsClosedEmbedding.piMap fun _ : Fin 3 ↦ Real.isClosedEmbedding_intCast)
private lemma dim : 2 < Module.rank ℝ E := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num

-- Integer triples give a genuinely infinite deleted set.
example : (range lattice).Infinite ∧ IsSimplyConnected (range lattice)ᶜ :=
  ⟨infinite_range_of_injective lat.injective,
    closed_discrete_complement dim lat.isClosed_range lat.isInducing.isDiscrete_range⟩

-- Send that lattice into the unit ball by a homeomorphism. Its image is relatively
-- closed, but is now a bounded infinite discrete set and cannot be closed in E.
example : ∃ S : Set E, S.Infinite ∧ ¬ IsClosed S ∧ IsSimplyConnected (ball 0 1 \ S) := by
  let B := ball (0 : E) 1
  let f : L → B := Homeomorph.unitBall ∘ lattice
  have ef : IsClosedEmbedding f := Homeomorph.unitBall.isClosedEmbedding.comp lat
  let S := (Subtype.val : B → E) '' range f
  have pre : (Subtype.val : B → E) ⁻¹' S = range f := Subtype.val_injective.preimage_image _
  have inf : S.Infinite :=
    (infinite_range_of_injective ef.injective).image Subtype.val_injective.injOn
  have disc := ef.isInducing.isDiscrete_range
  refine ⟨S, inf, ?_, ball_relative dim S 0 zero_lt_one (pre ▸ ef.isClosed_range) (pre ▸ disc)⟩
  intro h
  have bound : Bornology.IsBounded S := isBounded_ball.subset fun x ⟨b, _, hb⟩ ↦ hb ▸ b.property
  exact inf ((isCompact_of_isClosed_isBounded h bound).finite (disc.image IsInducing.subtypeVal))

-- The dimension restriction cannot be reduced to two, even for a single puncture.
example : ¬ IsSimplyConnected ({0}ᶜ : Set ℂ) := by
  intro h
  have := (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, zero_lt_one⟩
  let rad := (ContractibleSpace.hequiv_unit (Ioi (0 : ℝ))).some
  let p : ({0}ᶜ : Set ℂ) ≃ₜ Circle × Ioi (0 : ℝ) := homeomorphUnitSphereProd ℂ
  let e := p.toHomotopyEquiv.trans (((ContinuousMap.HomotopyEquiv.refl Circle).prodCongr
    rad).trans (Homeomorph.prodPUnit Circle).toHomotopyEquiv)
  have : SimplyConnectedSpace Circle := e.simplyConnectedSpace_iff.mp h
  have : SimplyConnectedSpace UnitAddCircle :=
    (AddCircle.homeomorphCircle (T := 1) one_ne_zero).toHomotopyEquiv.simplyConnectedSpace
  let w := AddCircle.windingNumberIso (0 : UnitAddCircle)
  have eq := congrArg w (Subsingleton.elim (w.symm (Multiplicative.ofAdd (1 : ℤ)))
    (w.symm (Multiplicative.ofAdd 0)))
  simp only [MulEquiv.apply_symm_apply] at eq
  exact (one_ne_zero : (1 : ℤ) ≠ 0) (congrArg (fun g : Multiplicative ℤ ↦ g.toAdd) eq)

end DiscretePuncturesTest
