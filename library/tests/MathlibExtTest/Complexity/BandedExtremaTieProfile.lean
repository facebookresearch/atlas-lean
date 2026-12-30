/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BandedExtremaTieProfile
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Both interior sites can individually use up their full tie capacity, but
-- not at once: doing so would leave the first row reaching three steps away.
example :
    let p : Fin 4 → ℝ := ![1/3,1/3,1/3,0]; let q : Fin 4 → ℝ := ![0,1/3,1/3,1/3]
    let ok := fun (d : Fin 4 → ℝ) => ∃ w : Fin 4 → Fin 4 → ℝ,
      (∀ i j,0≤w i j) ∧ (∀ i,(∑ j,w i j)=p i) ∧ (∀ j,(∑ i,w i j)=q j) ∧
      (∀ i,w i i=d i) ∧ ∀ i j,w i j≠0 → i≤j ∧ j.val ≤ i.val+2
    ok ![0,1/3,0,0] ∧ ok ![0,0,1/3,0] ∧ ¬ok ![0,1/3,1/3,0] := by
  intro p q ok
  have law : (∑ i,p i)=1 ∧ (∑ i,q i)=1 := by norm_num [p,q,Fin.sum_univ_four]
  have crit (d : Fin 4 → ℝ) := banded_extrema_tie_profile 4 2 p q d law
  refine ⟨(crit _).mpr ?_,(crit _).mpr ?_,fun z => ?_⟩
  · norm_num [p,q,Fin.forall_fin_succ,Fin.sum_univ_four,Pi.sub_apply]
  · norm_num [p,q,Fin.forall_fin_succ,Fin.sum_univ_four,Pi.sub_apply]
  · have e := (crit _).mp z
    norm_num [p,q,Fin.forall_fin_succ,Fin.sum_univ_four,Pi.sub_apply] at e
