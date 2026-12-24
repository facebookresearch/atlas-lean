/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FunctionSpaces.CubeSmoothnessUnitBall
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Data.Sym.Card
import Mathlib.Topology.Order.Basic

open MetaMathlibExt Set
open scoped Topology

-- The zeroth-order term counts once, and equality at the boundary is allowed.
example (q m : ℕ+) (c : ℝ) :
    ContinuousMap.const ↥(Icc (-1 : Fin q → ℝ) 1) c ∈ cubeSmoothnessUnitBall q m ↔ |c| ≤ 1 := by
  constructor
  · rintro ⟨_, _, _, D, _, h⟩
    let z : Icc (-1 : Fin q → ℝ) 1 := ⟨0, neg_nonpos.mpr zero_le_one, zero_le_one⟩
    rw [← Real.norm_eq_abs]
    exact ((ContinuousMap.const _ c).norm_coe_le_norm z).trans
      ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans h)
  · intro hc
    refine ⟨fun _ => c, fun _ => rfl, contDiffOn_const, fun _ _ => 0, ?_, ?_⟩
    · intro k i x _
      simp [iteratedFDeriv_succ_const]
    · simp only [norm_zero, Finset.sum_const_zero, add_zero]
      exact (ContinuousMap.norm_le _ zero_le_one).mpr fun _ => by simpa using hc

-- A coordinate projection has sup norm one but also a first partial of norm one.
example (q m : ℕ+) (j : Fin q) :
    (⟨fun x => x.val j, (continuous_apply j).comp continuous_subtype_val⟩ :
      C(↥(Icc (-1 : Fin q → ℝ) 1), ℝ)) ∉ cubeSmoothnessUnitBall q m := by
  rintro ⟨f, hf, _, D, hD, h⟩
  have hI : Icc (-1 : Fin q → ℝ) 1 ∈ 𝓝 0 :=
    pi_Icc_mem_nhds (fun _ => neg_one_lt_zero) (fun _ => zero_lt_one)
  let z : Icc (-1 : Fin q → ℝ) 1 := ⟨0, mem_of_mem_nhds hI⟩
  have he : f =ᶠ[𝓝 0] fun x => x j := Filter.mem_of_superset hI fun x hx => hf ⟨x, hx⟩
  let k : Fin m := ⟨0, m.2⟩
  let α := Sym.ofVector (List.Vector.ofFn (fun _ : Fin 1 => j))
  have hd : D k α z = 1 := by
    rw [hD k (fun _ => j) z (mem_interior_iff_mem_nhds.mpr hI)]
    simp [k, z, he.fderiv_eq, (hasFDerivAt_apply (𝕜 := ℝ) j (0 : Fin q → ℝ)).fderiv]
  have hlo : 1 ≤ ∑ l, ∑ a, ‖D l a‖ := calc
    1 = D k α z := hd.symm
    _ ≤ ‖D k α‖ := (D k α).apply_le_norm z
    _ ≤ ∑ a, ‖D k a‖ := Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ α)
    _ ≤ _ := Finset.single_le_sum (f := fun l => ∑ a, ‖D l a‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  have ht := norm_le_zero_iff.mp (add_le_iff_nonpos_left.mp (h.trans hlo))
  let u : Icc (-1 : Fin q → ℝ) 1 := ⟨1, (neg_nonpos.mpr zero_le_one).trans zero_le_one, le_rfl⟩
  exact one_ne_zero (α := ℝ) (DFunLike.congr_fun ht u)

-- In two variables the order-two sum counts xx, xy and yy, not yx a second time.
example : Fintype.card (Sym (Fin 2) 2) = 3 := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fin]
  decide
