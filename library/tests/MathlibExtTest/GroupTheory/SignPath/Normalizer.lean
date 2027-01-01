/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SignPath.Normalizer

open MathlibExt.GroupTheory.SignPath

example (d : D) : Normalizes (MulAut.conj (diag d)) id := by
  intro e
  rw [conj_diag]
  simp [diag]

example (α : MulAut G) : (α (lift X)).s = 1 := image_sign α X
