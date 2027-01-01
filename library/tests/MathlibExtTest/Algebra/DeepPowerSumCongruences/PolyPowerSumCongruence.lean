/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.DeepPowerSumCongruences.PadicInt
import MathlibExt.Algebra.DeepPowerSumCongruences.PolyPowerSumCongruence

/-! # Deep congruences over the p-adic integers -/

open MetaMathlibExt Polynomial

-- At N = p the conclusion gains a full factor of p, even for different degrees.
example {p : ℕ} [hp : Fact p.Prime] {P Q : ℤ_[p][X]} (hP : P.Monic) (hQ : Q.Monic)
    (h : ∀ i, 1 ≤ i → i ≤ p → (p : ℤ_[p]) ∣ polyElemSymm P i - polyElemSymm Q i) :
    (p : ℤ_[p]) ^ 2 ∣ polyPowerSum P p - polyPowerSum Q p := by
  have hA (n : ℕ) (hn : ¬ p ∣ n) : IsUnit (n : ℤ_[p]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hn))
  obtain ⟨c, hc, he⟩ := polyPowerSum_sub_mem_of_polyElemSymm_sub_mem hA
    (isDividedPowerIdeal_span_prime_padicInt p) hP hQ hp.out.pos
    (fun i hi hip => Ideal.mem_span_singleton.mpr (h i hi hip))
  rw [he, sq]
  exact mul_dvd_mul_left _ (Ideal.mem_span_singleton.mp hc)
