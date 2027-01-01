/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MaynardSieve.GPYPrimeGaps

/-!
# Infinitely many prime gaps of at most 16 under Elliott–Halberstam
-/

open MathlibExt.NumberTheory WantedExt.NumberTheory

example (hEH : Polymath8b.ElliottHalberstam) : {n : ℕ | primeGap n ≤ 16}.Infinite :=
  (primeGapLiminf_le_iff_infinite 16).mp (PrimeGapBounds.gpyElliottHalberstamUpperBound hEH)
