/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.CuspTiles

open UpperHalfPlane MeasureTheory ModularGroup
open scoped MatrixGroups

#check @isFundamentalDomain_strip
#check @isFundamentalDomain_cuspTiles

-- `Γ∞` contains `T`, `-1` and `-T⁵`, and not `S`.
example : T ∈ GammaInf := zpow_one T ▸ T_zpow_mem_GammaInf 1
example : (-1 : SL(2, ℤ)) ∈ GammaInf := neg_one_mem_GammaInf
example : -T ^ (5 : ℤ) ∈ GammaInf := mem_GammaInf_iff.2 ⟨5, Or.inr rfl⟩
example : S ∉ GammaInf := by simp [CongruenceSubgroup.Gamma0_mem, S]

-- The point `i` lies in the strip, and its translate `i + 1` does not: the right end is open.
example : UpperHalfPlane.I ∈ strip := by simp [strip]
example : T • UpperHalfPlane.I ∉ strip := by
  rw [strip, Set.mem_ofPred_eq, re_T_smul]; norm_num

-- A `1`-periodic function has the same integral over the tiles and over the strip.
example (f : ℍ → ENNReal) (hf : ∀ z, f (T • z) = f z) :
    ∫⁻ z in cuspTiles, f z = ∫⁻ z in strip, f z :=
  setLIntegral_cuspTiles_eq_strip hf
