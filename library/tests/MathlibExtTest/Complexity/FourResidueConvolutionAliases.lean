/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FourResidueConvolutionAliases
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let h := fun a b c d : ℚ => (a^2+2*b*d+c^2,2*(a*b+c*d),b^2+2*a*c+d^2,2*(a*d+b*c))
    h (7/20) (6/25) (1/4) (4/25)=h (1/4) (17/50) (3/20) (13/50) ∧
      ¬∃ A B C D : ℝ,0<A ∧ 0<B ∧ 0<C ∧ 0<D ∧ A+B+C+D=1 ∧ A+C≠4/5 ∧
        (A^2+2*B*D+C^2,2*(A*B+C*D),B^2+2*A*C+D^2,2*(A*D+B*C))=
        ((103/200:ℝ),11/50,33/200,1/10) := by
  intro h; refine ⟨by norm_num [h],?_⟩
  have z := (four_residue_convolution_aliases (7/10) (3/20) (1/10) (1/20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2
  norm_num at z; convert z using 1; norm_num
