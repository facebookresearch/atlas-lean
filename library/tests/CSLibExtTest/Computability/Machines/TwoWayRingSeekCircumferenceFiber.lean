/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.TwoWayRingSeekCircumferenceFiber
public meta import CSLibExt.Computability.Machines.TwoWayRingSeekCircumferenceFiber

import Mathlib.Tactic
open RingSurvey
private noncomputable def u : Fin 3 → ℝ := ![1/2,-1/2,0]
private noncomputable def v : Fin 3 → ℝ := ![0,0,1/3]
example (i : Fin 3) (b : Bool) : reading 1 4 u v b i=reading 2 4 u v b i := by
  have z : ∑ j,u j=0 := by norm_num [u,Fin.sum_univ_succ,Matrix.cons_val_succ]
  have o : v 0=0 := by norm_num [v]
  have c : ∑ j,u j*v j=0 := by norm_num [u,v,Fin.sum_univ_succ,Matrix.cons_val_succ]
  have p := (fiber 1 2 4 4 u v u v (by norm_num) (by norm_num) z z o o).mpr ⟨rfl,rfl,rfl,.inr c⟩ i
  cases b; exact p.2; exact p.1
