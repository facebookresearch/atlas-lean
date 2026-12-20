/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ErdosTuranSidon

open MathlibExt.NumberTheory

example : erdosTuranSidonSet 5 = {11, 24, 34, 41} := by decide

example : (erdosTuranSidonSet 2 : Set ℕ).IsSidon := (erdosTuranSidonSet_spec 2 (by decide)).1

#print axioms erdosTuranSidonSet_spec
