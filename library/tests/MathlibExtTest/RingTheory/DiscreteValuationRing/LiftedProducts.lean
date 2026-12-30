/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.DiscreteValuationRing.LiftedProducts
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.PowerSeries.Inverse

/-! # The lifted products at `n = q = 2` over the binary power series ring -/

open IsLocalRing Polynomial LiftFamily

private abbrev V := PowerSeries (ZMod 2)
private abbrev K := FractionRing V

-- The unit product gives h a nonzero linear coefficient. The zero shift forces H(0) = 0.
open scoped Classical in
example :
    letI : Fintype (ResidueField V) := Fintype.ofEquiv (ZMod 2)
      PowerSeries.residueFieldOfPowerSeries.symm.toEquiv
    ∃ (rep : ResidueField V → V) (lift : Family (ResidueField V) 2 → V[X])
        (θ h H : V[X]) (F : K[X]),
      construction V K PowerSeries.X 2 rep lift = (θ, h, H, F) ∧
      θ.Monic ∧ h.coeff 1 ≠ 0 ∧ H.eval 0 = 0 ∧
      C (algebraMap V K PowerSeries.X ^ 2) * F = (H * θ ^ 2).map (algebraMap V K) := by
  let e : ResidueField V ≃+* ZMod 2 := PowerSeries.residueFieldOfPowerSeries
  let _ := Fintype.ofEquiv (ZMod 2) e.symm.toEquiv
  have hq := (Fintype.card_congr e.toEquiv).trans (ZMod.card 2)
  obtain ⟨rep, lift, hr, hs, hl, θ, h, H, F, ht, hθ, hh, hH, _, _, clear⟩ :=
    products V K PowerSeries.X PowerSeries.maximalIdeal_eq_span_X 2 le_rfl
  refine ⟨rep, lift, θ, h, H, F, ht, ?_, ?_, ?_, by simpa only [hq] using clear⟩
  · rw [hθ]
    exact monic_prod_of_monic _ _ (fun p _ => (hl p).2.2.pow _)
  · rw [hh, show 2 - 1 = 1 by rfl, pow_one, coeff_X_mul _ 0, coeff_zero_eq_eval_zero,
      eval_prod, Finset.prod_ne_zero_iff]
    intro a _
    have ha : rep a ≠ 0 := by
      intro he
      exact a.ne_zero (by rw [← hs a, he, map_zero])
    simpa using mul_ne_zero PowerSeries.X_ne_zero ha
  · rw [hH, eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (0 : ResidueField V))
    simp [hr, hh]
