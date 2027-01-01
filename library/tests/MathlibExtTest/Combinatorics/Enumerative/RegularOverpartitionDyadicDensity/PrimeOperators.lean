/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.PrimeOperators

open MetaMathlibExt.RegularOverpartitionDyadicDensity UpperHalfPlane CongruenceSubgroup
open ModularForm PowerSeries

-- In weight two at level six, test divisibility by four at squarefree indices.
example (ε : DirichletCharacter ℤ 6) (f : ModularForm (Gamma1 6) 2)
    (hf : HasNebentypus (ε.ringHomComp (Int.castRingHom ℂ)) f) (a : PowerSeries ℤ)
    (ha : qExpansion 1 f = PowerSeries.map (Int.castRingHom ℂ) a)
    (h1 : PowerSeries.map (Int.castRingHom (ZMod 2)) a = 1) :
    ∃ r : ℕ, ∀ n : ℕ, Squarefree n → n.Coprime 6 → r ≤ n.primeFactors.card →
      (4 : ℤ) ∣ coeff n a := by
  obtain ⟨B, hB⟩ := simple_prime_divisibility (M := 2) (k := 2)
    ⟨1, by decide⟩ (by decide) ε f hf a ha h1
  refine ⟨2 * B, fun n hn hc hcard => hB 2 n n.primeFactors hcard ?_⟩
  intro p hp
  obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
  exact ⟨hpr, hc.of_dvd_left hd, hd, by
    rw [sq]
    exact fun h => hpr.not_isUnit (hn p h)⟩
