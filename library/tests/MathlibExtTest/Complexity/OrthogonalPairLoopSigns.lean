/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OrthogonalPairLoopSigns
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Construct standardized signals on four independent fair signs. The three positive
-- and one negative correlations can occur, but changing only the last sign cannot.
example :
    let E := fun f : ℚ → ℚ => (f 1+f (-1))/2
    let avg := fun f : ℚ → ℚ → ℚ → ℚ → ℚ => E fun a => E fun b => E fun c => E fun d => f a b c d
    let y := fun a b c : ℚ => (2*a+2*b+c)/3; let z := fun a b d : ℚ => (2*a-2*b+d)/3
    avg (fun a b c _ => y a b c^2)=1 ∧ avg (fun a b _ d => z a b d^2)=1 ∧
      avg (fun a b c d => y a b c*z a b d)=0 ∧ avg (fun a b c _ => a*y a b c)=2/3 ∧
      avg (fun a b _ d => b*z a b d)= -2/3 ∧
        ¬∃ x y z w : ℝ,(2/3)^2+(2/3)^2+x^2+y^2=1 ∧ (2/3)^2+(2/3)^2+z^2+w^2=1 ∧
          (2/3)*(2/3)+(2/3)*(2/3)+x*z+y*w=0 := by
  intro E avg y z
  have fails := (orthogonal_pair_loop_signs (2/3) (2/3) (2/3) (2/3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num [E,avg,y,z] at fails ⊢; exact fails
