/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CollisionPoolingDisplacement
import Mathlib.Tactic

/-! # Directional error of pooling before collision conditioning

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), Foundations and Trends in Theoretical Computer Science 7 (2012), published December 2012 version, §6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan compares event probabilities of finite laws. The extremal displacement caused by reordering two sampling operations is local. -/

namespace CollisionPoolingDisplacementTest
open MathlibExt.Probability.CollisionPoolingDisplacement

example : let p := fun (_ : Fin 1) (_ : Fin 4) ↦ (1:ℝ)
    collision true p=16 ∧ collision false p=4 := by norm_num [collision,Fin.sum_univ_succ]

end CollisionPoolingDisplacementTest
