/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.OnePoint.PinchedSuspension.Disk
import Mathlib.Tactic

/-!
# The closed infinite strip as a disk pinched at opposite boundary points
-/

public noncomputable section
open Set Topology OnePoint
open scoped unitInterval
open MathlibExt.Topology.ConwayKnotShared.KnotTheory (disk2)
namespace PinchedSuspension

@[expose]
def strip : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (0 : ℝ) 1}

@[expose]
def stripPoint (u : I) (y : ℝ) : strip := ⟨(u.val,y),u.property⟩

@[expose]
def stripProd : strip ≃ₜ I × ℝ where
  toFun p := (⟨p.val.1,p.property⟩,p.val.2)
  invFun z := stripPoint z.1 z.2
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by unfold stripPoint; fun_prop

private def stripBand : strip ≃ₜ I × Ioo (0 : ℝ) 1 :=
  stripProd.trans ((Homeomorph.refl I).prodCongr realHeight)

/-- **The closed infinite strip compactifies to a closed disk with two boundary points identified.**
The one-point compactification of $[0,1]\times\mathbb R$ is homeomorphic to the closed planar
disk with $(0,-1)$ and $(0,1)$ identified and no other points identified.

Source: Posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.5x(3), printed p. 102. -/
def stripHomeomorph : Quotient (identify bottom top) ≃ₜ OnePoint strip :=
  (coordinates chord chord_presentation.1 _ (merged_kernel chord bottom top chord_presentation.2
    chord_bottom chord_top)).trans stripBand.symm.onePointCongr

lemma strip_finite (u : I) (y : ℝ) : stripHomeomorph ⟦chord (u,time (realHeight y))⟧ =
    OnePoint.some (stripPoint u y) := by
  unfold stripHomeomorph; rw [Homeomorph.trans_apply, coordinates_mk, cap_finite]
  exact congrArg OnePoint.some (stripBand.symm_apply_apply (stripPoint u y))

lemma strip_infty : stripHomeomorph ⟦bottom⟧ = ∞ ∧ stripHomeomorph ⟦top⟧ = ∞ := by
  constructor
  · refine (congrArg (fun z : disk2 => stripHomeomorph (Quotient.mk _ z))
      (chord_bottom 0).symm).trans ?_
    unfold stripHomeomorph
    rw [Homeomorph.trans_apply, coordinates_mk, cap_end _ (Or.inl rfl)]; rfl
  · refine (congrArg (fun z : disk2 => stripHomeomorph (Quotient.mk _ z))
      (chord_top 0).symm).trans ?_
    unfold stripHomeomorph
    rw [Homeomorph.trans_apply, coordinates_mk, cap_end _ (Or.inr rfl)]; rfl

end PinchedSuspension
