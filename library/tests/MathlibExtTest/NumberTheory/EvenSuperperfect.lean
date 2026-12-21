/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenSuperperfect

open MetaMathlibExt ArithmeticFunction

example : sigma 1 (sigma 1 16) = 32 :=
  (even_superperfect_iff 16 (by decide) (by decide)).mpr ⟨5,by decide,by decide,rfl⟩
