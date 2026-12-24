/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ParityLabelRegretLottery
import Mathlib.Tactic

open InformationTheory Set

-- When the noisier bit is one third worse, both nonzero parity contrasts must be used.
example : let R:=fun x y t : ℝ=>x*t/4+y*(t+3*(1/3)/4)-min 0 (min (t/4) (t+3*(1/3)/4))
    (∀ t∈Icc (-1:ℝ) 1,R (5/6) (1/6) t≤5/12) ∧ R (5/6) (1/6) 1=5/12 := by
  intro R; have h:=parity_label_regret_lottery (1/3) (by norm_num)
  have ok:=(h.2.1 (5/6) (1/6)).mpr (by norm_num)
  constructor
  · intro t ht; have le:=ok.2.2.2 t ht; dsimp only [R]; convert le using 1; norm_num
  · dsimp only [R]; convert h.2.2.2 _ _ ok using 1; norm_num
