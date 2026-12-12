/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FirstTwoRemainderNormShellsOverFourteen

open MetaMathlibExt

example : ((⟨1, 1⟩ : Zsqrtd 14) - 2 * (-2)).norm = 11 :=
  square_root_fourteen_first_two_remainder_shells.2.1

example : ((⟨1, 1⟩ : Zsqrtd 14) - 2 * (⟨-2, 1⟩ : Zsqrtd 14)).norm = 11 := by
  decide
