/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.LensSpace
import Mathlib.GroupTheory.OrderOfElement

open Metric Set FundamentalGroup WeightedLensSpace

-- Unequal weights, composite modulus: the generator rotates the two axes by different phases.
private def three : (ZMod 8)ˣ := ⟨3, 3, by decide, by decide⟩
private def weights : Fin 2 → (ZMod 8)ˣ := ![1, three]

example (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    let u := rotate weights 1 v
    u.val 0 = Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) / 8) * v.val 0 ∧
      u.val 1 = Complex.exp (2 * Real.pi * Complex.I * (3 : ℤ) / 8) * v.val 1 := by
  dsimp only
  constructor
  · change ZMod.stdAddChar ((1 : ZMod 8) * 1) * _ = _
    rw [mul_one]
    exact congrArg (· * v.val 0) (ZMod.stdAddChar_coe (N := 8) 1)
  · change ZMod.stdAddChar ((3 : ZMod 8) * 1) * _ = _
    rw [mul_one]
    exact congrArg (· * v.val 1) (ZMod.stdAddChar_coe (N := 8) 3)

-- Any spherical path to the second translate projects to a class of order four, not eight.
example (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) (c : Path v (rotate weights 2 v)) :
    ∃ γ : Path (projection weights v) (projection weights v), projection weights ∘ c = γ ∧
      orderOf (fromPath (.mk γ)) = 4 := by
  have ht := (projection_eq_iff weights (rotate weights 2 v) v).mpr ⟨2, rfl⟩
  let γ := (c.map (projection weights).continuous).cast rfl ht.symm
  refine ⟨γ, rfl, ?_⟩
  obtain ⟨F, hF⟩ := exists_fundamentalGroup_equiv weights (by decide) (projection weights v)
  have h := (hF γ c.toContinuousMap rfl 2).mpr
    (c.target.trans (congrArg (rotate weights 2) c.source.symm))
  have hh : F (fromPath (.mk γ)) = Multiplicative.ofAdd (2 : ZMod 8) := h
  rw [← F.orderOf_eq, hh]
  change addOrderOf (2 : ZMod 8) = 4
  exact ZMod.addOrderOf_coe 2 (n := 8) (by decide)

-- The cover still has degree m in complex dimension one, where the sphere is not simply connected.
example {m : ℕ} [NeZero m] (w : Fin 1 → (ZMod m)ˣ) (x : WeightedLensSpace w) :
    Nat.card (projection w ⁻¹' {x}) = m := (isCoveringMap_and_natCard_fiber w).2 x
