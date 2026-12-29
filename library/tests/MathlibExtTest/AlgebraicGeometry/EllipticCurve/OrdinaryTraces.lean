/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.OrdinaryTraces

open MetaMathlibExt

-- An ordinary trace over a prime field.
example {F : Type*} [Field F] [Finite F] (hq : Nat.card F = 7 ^ 1) :
    ∃ W : WeierstrassCurve F, W.IsElliptic ∧ W.toAffine.frobeniusTrace = 5 :=
  exists_isElliptic_frobeniusTrace_eq_of_not_dvd (by decide) hq (by norm_num) (by decide)

-- An ordinary trace near the lower end of the Hasse interval, in characteristic two.
example {F : Type*} [Field F] [Finite F] (hq : Nat.card F = 2 ^ 3) :
    ∃ W : WeierstrassCurve F, W.IsElliptic ∧ W.toAffine.frobeniusTrace = -5 :=
  exists_isElliptic_frobeniusTrace_eq_of_not_dvd Nat.prime_two hq (by norm_num) (by decide)

-- An ordinary trace over a field with nine elements, in characteristic three.
example {F : Type*} [Field F] [Finite F] (hq : Nat.card F = 3 ^ 2) :
    ∃ W : WeierstrassCurve F, W.IsElliptic ∧ W.toAffine.frobeniusTrace = 4 :=
  exists_isElliptic_frobeniusTrace_eq_of_not_dvd Nat.prime_three hq (by norm_num) (by decide)

-- Negating a trace twice gives the trace back, over every finite field.
example {F : Type*} [Field F] [Finite F] {β : ℤ}
    (h : ∃ W : WeierstrassCurve F, W.IsElliptic ∧ W.toAffine.frobeniusTrace = β) :
    ∃ W : WeierstrassCurve F, W.IsElliptic ∧ W.toAffine.frobeniusTrace = β := by
  simpa using exists_isElliptic_frobeniusTrace_eq_neg (exists_isElliptic_frobeniusTrace_eq_neg h)

-- Negating an ordinary trace over a field with four elements.
example {F : Type*} [Field F] [Finite F] (hq : Nat.card F = 2 ^ 2) :
    ∃ W : WeierstrassCurve F, W.IsElliptic ∧ W.toAffine.frobeniusTrace = -3 :=
  exists_isElliptic_frobeniusTrace_eq_neg
    (exists_isElliptic_frobeniusTrace_eq_of_not_dvd Nat.prime_two hq (by norm_num) (by decide))
