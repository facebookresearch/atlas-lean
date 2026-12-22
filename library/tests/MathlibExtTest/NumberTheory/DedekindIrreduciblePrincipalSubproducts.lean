/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DedekindIrreduciblePrincipalSubproducts

open Ideal MetaMathlibExt

example {R : Type*} [CommRing R] [IsDedekindDomain R] (x : R) (hx : x ≠ 0)
    (hu : ¬ IsUnit x) (P : Ideal R) (hp : P ≠ ⊥) (hP : P.IsPrime) (e : span {x} = P ^ 2)
    (hn : ¬ P.IsPrincipal) : Irreducible x := by
  apply (dedekind_irreducible_principal_subproducts R x hx hu).2 P 2 hp hP e
  intro k hk hlt; have : k = 1 := by omega
  simpa only [this, pow_one] using hn
