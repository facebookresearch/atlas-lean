/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.FiniteLengthTor

open CategoryTheory CategoryTheory.Limits

variable {R : Type} [CommRing R] (M N : ModuleCat.{0} R)

example [Projective N] (n : ℕ) :
    IsZero (((Tor (ModuleCat.{0} R) (n + 1)).obj M).obj N) :=
  ModuleCat.isZero_Tor_of_hasProjectiveDimensionLE M N 0 _ (Nat.succ_pos n)

example [IsNoetherianRing R] [Module.Finite R M] [Module.Finite R N] :
    Module.Finite R (((Tor (ModuleCat.{0} R) 0).obj M).obj N) :=
  ModuleCat.finite_Tor M N 0

example (r : R) (hr : r ∈ Module.annihilator R M) (n : ℕ)
    (x : ((Tor (ModuleCat.{0} R) n).obj M).obj N) : r • x = 0 :=
  Module.mem_annihilator.mp ((le_sup_left.trans
    (ModuleCat.sup_annihilator_le_annihilator_Tor M N n)) hr) x

example [IsNoetherianRing R] [Module.Finite R M] [Module.Finite R N]
    (h : ∀ p : PrimeSpectrum R, Module.annihilator R N ≤ p.asIdeal → p.asIdeal.IsMaximal) :
    Module.length R (((Tor (ModuleCat.{0} R) 1).obj M).obj N) ≠ ⊤ :=
  ModuleCat.length_Tor_ne_top M N (fun p _ ↦ h p) 1
