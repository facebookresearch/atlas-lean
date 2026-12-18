/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.ConditionalMutualInformation
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace InformationTheory

open Finset Real
open scoped ENNReal

/-- **Conditioning can increase or decrease mutual information by a full bit.**
There are two laws of three binary variables. In the first, $X$ and $Z$ are independent fair
bits and $Y$ is their parity: $I(X;Y)=0$ but $I(X;Y\mid Z)=1$. In the second law all three
bits are copies of one fair bit, giving $I(X;Y)=1$ and $I(X;Y\mid Z)=0$. Here all four
information quantities use base-two logarithms.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §3.4, Remark 3.2, pp. 52–53, with a fair copy in the second example.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem conditioning_information_reversal :
    ∃ p q : PMF (Bool × Bool × Bool),
      (∀ t, p t = if t.2.1 = xor t.1 t.2.2 then (1:ℝ≥0∞)/4 else 0) ∧
      (∀ t, q t = if t.1=t.2.1 ∧ t.2.1=t.2.2 then (1:ℝ≥0∞)/2 else 0) ∧
      finiteMutualInformation (p.map fun a => (a.1,a.2.1)) = 0 ∧
      finiteConditionalMutualInformation p = 1 ∧
      finiteMutualInformation (q.map fun a => (a.1,a.2.1)) = 1 ∧
      finiteConditionalMutualInformation q = 0 := by
  classical
  let a := fun t : Bool × Bool × Bool => if t.2.1 = xor t.1 t.2.2 then (1:ℝ≥0∞)/4 else 0
  let b := fun t : Bool × Bool × Bool => if t.1=t.2.1 ∧ t.2.1=t.2.2 then (1:ℝ≥0∞)/2 else 0
  have an : ∑ t, a t = 1 := by
    apply (ENNReal.toReal_eq_toReal_iff' _ ENNReal.one_ne_top).mp
    · norm_num [a,Fintype.sum_prod_type,Fintype.sum_bool,ENNReal.toReal_add]
    · simp [a,Fintype.sum_prod_type]
  have bn : ∑ t, b t = 1 := by
    apply (ENNReal.toReal_eq_toReal_iff' _ ENNReal.one_ne_top).mp
    · norm_num [b,Fintype.sum_prod_type,Fintype.sum_bool,ENNReal.toReal_add]
    · simp [b,Fintype.sum_prod_type]
  let p := PMF.ofFintype a an; let q := PMF.ofFintype b bn
  have log4 : log 4 = 2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num
  have log2 := (log_pos (by norm_num : (1:ℝ)<2)).ne'
  refine ⟨p,q,fun _ => rfl,fun _ => rfl,?_,?_,?_,?_⟩
  all_goals first | rw [finiteMutualInformation_eq] | rw [finiteConditionalMutualInformation_eq]
  all_goals
    simp only [shannonEntropy,p,q,PMF.map_comp,Function.comp_def,PMF.map_apply,tsum_fintype,
      PMF.ofFintype_apply,Fintype.sum_prod_type,Fintype.sum_bool,a,b]
  all_goals norm_num [negMulLog_def,ENNReal.toReal_div,ENNReal.toReal_mul,log4,log_inv]
  all_goals ring_nf
  all_goals norm_num [ENNReal.toReal_mul,log4,log_inv,log2]
  all_goals field_simp [log2]
  all_goals simp only [one_div,log_inv,log4]
  all_goals ring

end InformationTheory
