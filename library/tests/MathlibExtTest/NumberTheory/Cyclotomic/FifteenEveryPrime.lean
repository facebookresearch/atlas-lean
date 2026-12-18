/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Cyclotomic.FifteenEveryPrime

example : ¬ Irreducible (Polynomial.cyclotomic 15 (ZMod 2)) :=
  Polynomial.cyclotomic_fifteen_every_prime.2.2.2.1 2
