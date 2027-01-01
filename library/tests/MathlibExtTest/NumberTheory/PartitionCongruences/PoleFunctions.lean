/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.PoleFunctions

/-!
# Two pole calculations for eta quotients
-/

open MathlibExt.PartitionCongruences PowerSeries

example (S : Subring ℂ) :
    Pole S 11 5 5 6 (Eta.quotient 11 ^ 12) (X ^ 5 * etaUnit 11 ^ 12) :=
  parameter_pole (by decide) Eta.prime_tables.2.2 (by decide)

example (S : Subring ℂ) :
    Pole S 7 2 2 4 ((Eta.quotient 7 ^ 4) ^ 2) ((X ^ 1 * etaUnit 7 ^ 4) ^ 2) :=
  (parameter_pole (p := 7) (d := 2) (i := 1) (by decide) Eta.prime_tables.2.1 (by decide)).pow 2
