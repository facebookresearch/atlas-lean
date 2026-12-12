/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.OrderedCommonParseCrop
public meta import CSLibExt.Computability.Languages.OrderedCommonParseCrop

open CommonCrop FreeMagma
#guard best (mul (of 1) (of 2)) (mul (of 2) (of 1)) == 1
#guard best (mul (of 1) (of 1)) (mul (of 1) (of 1)) == 2
#guard best (of 0) (of 1) == 0
private def x := mul (of true) (mul (of false) (of true))
private def y := mul (mul (of false) (of true)) (of false)
#guard best x y == 2
example : ∃ z,Crop z x ∧ Crop z y ∧ z.length=2 := by
  exact ⟨mul (of false) (of true),.right (.both (.leaf _) (.leaf _)),
    .left (.both (.leaf _) (.leaf _)),rfl⟩
