/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AnonymousFallbackMarkup
import Mathlib.Tactic

open MathlibExt.GameTheory.AnonymousFallbackMarkup

example : extra 3 2 (fun i => (i + 1) % 3)=4 := by decide
