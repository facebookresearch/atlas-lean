/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BracketedTiePoolIsometry
import Mathlib.Tactic

open InformationTheory Set

-- At a 2-to-1 weighted pooling, an exact pooled match pins both missing ties individually.
example (U V : Fin 4 → ℝ) (positive : ∀ i,0<U i ∧ 0<V i) :
    let u : Fin 4 → ℝ := ![2,5,1,3]; let v : Fin 4 → ℝ := fun _ => 1
    let J := fun (x y : Fin 4 → ℝ) i j => x i*y j+y i*x j
    let K := fun i => (U i*V 2-U 2*V i)*(U i*V 3-U 3*V i)
    (K 0<0 ∧ 0<K 1) → (∀ i j,i≠j → J u v i j=J U V i j) →
      2*J U V 0 0+J U V 1 1=18 → J U V 0 0=4 ∧ J U V 1 1=10 := by
  intro u v J K bracket off pooled
  have h := bracketed_tie_pool_isometry u v U V 2 1 (by norm_num) (by
    intro i; refine ⟨?_,by norm_num [v],positive i⟩; fin_cases i <;> norm_num [u])
    (by norm_num [u,v]) bracket off
  have e0 : J u v 0 0=4 := by norm_num [J,u,v]
  have e1 : J u v 1 1=10 := by norm_num [J,u,v]
  change |2*(J u v 0 0-J U V 0 0)+1*(J u v 1 1-J U V 1 1)|=
    2*|J u v 0 0-J U V 0 0|+1*|J u v 1 1-J U V 1 1| at h
  rw [e0,e1] at h
  change |2*(4-J U V 0 0)+1*(10-J U V 1 1)|=2*|4-J U V 0 0|+1*|10-J U V 1 1| at h
  rw [show 2*(4-J U V 0 0)+1*(10-J U V 1 1)=0 by linarith only [pooled],abs_zero] at h
  have z : |4-J U V 0 0|=0 := by
    linarith only [h,abs_nonneg (4-J U V 0 0),abs_nonneg (10-J U V 1 1)]
  have zz:=abs_eq_zero.mp z; constructor <;> linarith only [zz,pooled]
