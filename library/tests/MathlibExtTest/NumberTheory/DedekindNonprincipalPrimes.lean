/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DedekindNonprincipalPrimes

open MetaMathlibExt

example (R : Type*) [CommRing R] [IsDedekindDomain R] (h : ¬ IsPrincipalIdealRing R) :
    ¬ Set.Finite {P : Ideal R | P.IsPrime ∧ ¬ P.IsPrincipal} :=
  fun hf ↦ h ((dedekind_finite_nonprincipal_primes_iff_pid R).2.mp
    ((dedekind_finite_nonprincipal_primes_iff_pid R).1.mp hf))
