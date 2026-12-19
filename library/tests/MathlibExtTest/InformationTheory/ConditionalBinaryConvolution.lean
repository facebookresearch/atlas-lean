/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ConditionalBinaryConvolution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

open InformationTheory Real
open scoped ENNReal NNReal

namespace MathlibExtTest.InformationTheory.ConditionalBinaryConvolution

-- The side bit is fair. On one branch the observed bit is deterministic, and on the other
-- branch it is fair. The conditional entropy is thus 1/2, unlike the marginal bit entropy.
private noncomputable def mass (z : Bool × Bool) : ℝ≥0 :=
  if z.1 then 1 / 4 else if z.2 then 0 else 1 / 2

private noncomputable def law : PMF (Bool × Bool) :=
  PMF.ofFintype (fun z ↦ (mass z : ℝ≥0∞)) (by
    have h : ∑ z, mass z = 1 := by norm_num [mass, Fintype.sum_prod_type, Fintype.sum_bool]
    exact_mod_cast h)

private lemma entropy_law : finiteConditionalEntropy law = 1 / 2 := by
  unfold finiteConditionalEntropy
  simp only [PMF.toReal_map_fst_apply, Fintype.sum_bool, law, PMF.ofFintype_apply,
    ENNReal.coe_toReal, mass, ite_true, Bool.false_eq_true, ite_false]
  norm_num [logb]
  rw [one_div (2 : ℝ), log_inv, neg_div, div_self (log_pos one_lt_two).ne']
  norm_num

example : 1 / 2 < finiteConditionalEntropy ((prodJoint law law).map
    (fun z ↦ ((z.1.1, z.2.1), xor z.1.2 z.2.2))) := by
  obtain ⟨θ, hθ, h⟩ := exists_conditionalEntropy_xor_iid_gain (1 / 2) (by norm_num)
  have hh := h law (by rw [entropy_law]) (by rw [entropy_law]; norm_num)
  rw [entropy_law] at hh
  linarith

end MathlibExtTest.InformationTheory.ConditionalBinaryConvolution
