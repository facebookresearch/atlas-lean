/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.RenyiProductChannelDiameter

open InformationTheory

-- Two uses and a binary input: all correlated input-word laws enter the final comparison.
example := renyi_product_channel_diameter (I := Fin 2) (X := Bool) (Y := Bool)
  (fun _ _ _ => (1:ℝ)/2) (fun _ _ y => if y then 1/3 else 2/3) (by norm_num)
  (by intros; split <;> norm_num) (by norm_num) (by norm_num) (by norm_num : (1:ℝ) < 2)
