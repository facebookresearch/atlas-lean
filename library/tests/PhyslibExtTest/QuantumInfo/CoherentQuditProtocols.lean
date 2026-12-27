/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.CoherentQuditProtocols
import Mathlib.Tactic.NormNum.RealSqrt

noncomputable section

open CoherentQudit Complex Matrix
open scoped Matrix Kronecker Real

namespace CoherentQuditExamples

-- Check every entry of both completed qubit circuits: teleportation has four positive branches.
example (a b j k u v x y : ZMod 2) :
    denseCircuit 2 ((a, b), (j, k)) (u, v) =
        (if a = u ∧ b = v ∧ j = u ∧ k = v then 1 else 0) ∧
      teleportCircuit 2 ((a, b), ((j, k), y)) x =
        (if a = j ∧ b = k ∧ y = x then 1 / 2 else 0) := by
  constructor
  · rw [(coherent_dense_coding 2).2]
    simp only [coherentCopy, Matrix.of_apply, Prod.mk.injEq, and_assoc]
  · rw [(coherent_teleportation 2).2]
    simp only [twoPairsAndData, Matrix.of_apply, Ket.MES, ZMod.card, Matrix.one_apply]
    split_ifs <;> simp_all [one_div, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt]

-- Before correction the XZ branch genuinely has a negative entry on |1⟩: no phase was discarded.
example : bellBranch 2 ((1, 1), 0) 1 = -(1 / 2 : ℂ) := by
  have sign : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
    have h := ZMod.stdAddChar_coe (N := 2) (1 : ℤ)
    norm_num at h
    convert h.trans ?_ using 1
    convert Complex.exp_pi_mul_I using 1
    congr 1
    ring
  rw [bell_branch_entry]
  norm_num [weyl, sign]
  decide

-- Teleport one half of a qutrit MES. The output is three independent MES factors, including
-- the original reference paired with Bob's data. This checks all entries, not only one marginal.
example : (Ket.MES (ZMod 3)).IsEntangled ∧
    ∀ (r a b j k y : ZMod 3),
      (((1 : Matrix (ZMod 3) (ZMod 3) ℂ) ⊗ₖ teleportCircuit 3) *ᵥ (Ket.MES (ZMod 3)).vec)
          (r, ((a, b), ((j, k), y))) =
        if a = j ∧ b = k ∧ r = y then (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) ^ 3 else 0 := by
  refine ⟨Ket.MES_isEntangled, ?_⟩
  intro r a b j k y
  rw [teleport_with_reference]
  simp only [Ket.MES, ZMod.card]
  split_ifs <;> simp_all [one_div, pow_succ, mul_assoc]

end CoherentQuditExamples
