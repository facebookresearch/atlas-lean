/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.StockoutTailProfitEnvelope
import Mathlib.Tactic

open Finset Set InformationTheory

-- Each additional sale earns one and unsold units have zero salvage. With stockout chance
-- one half, tail mean four, cap ten, and cost one fifth, all expansion sizes tie in the
-- worst case. Halfway between the two extremal laws, adding three units yields expected
-- incremental profit 9/20.
example : ∃ p x : Fin 3 → ℝ,(∑ i,p i)=1 ∧ (∑ i,p i*x i)=4 ∧
    (1/2:ℝ)*(∑ i,p i*min (x i) 3)-(1/5:ℝ)*3=9/20 := by
  have h := (stockout_tail_profit_envelope 10 4 (1/2) (1/5) (by norm_num)
    (by constructor <;> norm_num) (by norm_num)).2.1 (1/2) (by constructor <;> norm_num)
  obtain ⟨p,x,_,mass,avg,fit⟩ := h
  exact ⟨p,x,mass,avg,by convert fit 3 (by constructor <;> norm_num) using 1; norm_num⟩
