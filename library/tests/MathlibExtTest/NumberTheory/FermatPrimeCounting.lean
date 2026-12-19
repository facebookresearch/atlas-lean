/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FermatPrimeCounting

open MetaMathlibExt

example : Nat.nth Nat.Prime 2 ≤ 16 := nth_prime_le_two_pow_two_pow 2
