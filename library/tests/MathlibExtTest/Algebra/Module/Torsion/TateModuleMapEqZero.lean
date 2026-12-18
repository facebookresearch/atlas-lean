/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Module.Torsion.TateModuleMapEqZero

/-!
# Additive maps that vanish on Tate modules: API checks
-/

open MathlibExt.Algebra.Module.Torsion

#check @TateModule.map_eq_zero_iff
#check @_root_.TateModule.exists_proj_eq_of_natCard_torsionBy_pow_eq

/-- The zero map induces the zero map of Tate modules, as `map_eq_zero_iff` predicts. -/
example {p : ℕ} [Fact p.Prime] {A B : Type} [AddCommGroup A] [AddCommGroup B] {r : ℕ}
    (hcard : ∀ n : ℕ, Nat.card (Submodule.torsionBy ℤ A ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r) :
    TateModule.map (p := p) (0 : A →+ B) = 0 :=
  (TateModule.map_eq_zero_iff hcard 0).2 fun _ _ _ => rfl

/-- Under the torsion counts `#A[pⁿ] = (pⁿ)^r`, a map with zero Tate-module map kills every
`p`-power torsion point. -/
example {p : ℕ} [Fact p.Prime] {A B : Type} [AddCommGroup A] [AddCommGroup B] {r : ℕ}
    (hcard : ∀ n : ℕ, Nat.card (Submodule.torsionBy ℤ A ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r)
    (f : A →+ B) (hf : TateModule.map (p := p) f = 0) {n : ℕ} {a : A}
    (ha : a ∈ Submodule.torsionBy ℤ A ((p ^ n : ℕ) : ℤ)) : f a = 0 :=
  (TateModule.map_eq_zero_iff hcard f).1 hf n a ha
