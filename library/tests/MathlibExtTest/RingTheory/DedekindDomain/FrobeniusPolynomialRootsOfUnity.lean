/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.DedekindDomain.FrobeniusPolynomialRootsOfUnity

open Polynomial

/-- Over `ℤ`, with `A = 1`: a polynomial reducing to `det (1 - g T)` for `g` in the trivial
subgroup modulo every prime is `(1 - T)²`. -/
example {P : ℤ[X]} (r : ∀ ℓ : ℕ, ℤ →+* ZMod ℓ)
    (hP : ∀ ℓ ∈ {ℓ : ℕ | ℓ.Prime}, ∃ g ∈ (⊥ : Subgroup (GL (Fin 2) (ZMod ℓ))),
      (g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpolyRev = P.map (r ℓ)) :
    ∃ α ∈ ({1} : Multiset ℤ), ∃ β ∈ ({1} : Multiset ℤ),
      P = (1 - C α * X) * (1 - C β * X) :=
  exists_roots_of_unity_of_forall_charpolyRev_mem (A := 1) (by simp) Nat.infinite_setOfPred_prime
    (fun _ h => h) (fun ℓ _ => r ℓ) (fun _ => ⊥) (fun _ _ => by simp) hP
