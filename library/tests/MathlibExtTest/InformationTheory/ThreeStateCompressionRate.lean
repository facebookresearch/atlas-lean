/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ThreeStateCompressionRate

open InformationTheory Finset

-- Starting at state 2 forces the first transition. Even with that known start, twenty
-- transitions need at least sixteen bits on average for one-to-one descriptions.
example : let p := fun i : Fin 3 => if i=2 then (1:ℝ) else 0
    let K := fun i j : Fin 3 => if i=0 then (if j=0 then (1:ℝ)/2 else 1/4)
      else if i=1 then (if j=0 then 0 else 1/2) else (if j=0 then 1 else 0)
    let T := Nat.rec (motive := fun n => Fin 3 → (Fin n → Fin 3) → ℝ) (fun _ _ => 1)
      (fun _ rec i w => K i (w 0)*rec (w 0) (Fin.tail w))
    let M := fun n (w : Fin 3 × (Fin n → Fin 3)) => p w.1 * T n w.1 w.2
    let L := fun n => sInf {l | ∃ c : (Fin 3 × (Fin n → Fin 3)) → List Bool,
      Set.InjOn c {w | 0 < M n w} ∧ (∑ w,M n w*(c w).length)=l}
    (16:ℝ) ≤ L 20 := by
  intro p K T M L
  have h := (three_state_compression_rate p (by intro i;dsimp [p];split <;> norm_num)
    (by norm_num [p,Fin.sum_univ_three])).1 20
  exact (show (16:ℝ) = (20:ℝ)-4 by norm_num) ▸ h.1
