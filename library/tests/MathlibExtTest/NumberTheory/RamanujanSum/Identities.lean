/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RamanujanSum.Identities

open MetaMathlibExt

example (t : ℤ) : ramanujanSum 12 t = ramanujanSum 3 t * ramanujanSum 4 t :=
  ramanujanSum_coprime_mul (m := 3) (n := 4) (by decide) t

#print axioms ramanujanSum_coprime_mul
