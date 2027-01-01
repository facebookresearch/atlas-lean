/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.LaurentSeries

/-!
# Leading data of a Laurent series

`LaurentStart.start` records the first term without assigning a leading term to zero.
`LaurentStart.rules` describes the corresponding expansion and power series unit.
-/

open HahnSeries
open scoped LaurentSeries

namespace LaurentStart

variable {K : Type*} [Field K]

/-- **Leading term of a Laurent series.** Over a field $K$ of any characteristic, the zero
series in $K((t))$, the fraction field of $K[[t]]$, has no leading term. For a nonzero
series $f$, return the least exponent $N \in \mathbb Z$ with nonzero coefficient $a_N$,
the coefficient $a_N$ and the monomial $a_N t^N$. The exponent may be negative.

Source: [Y. Hu, *The Pythagoras number and the u-invariant of Laurent series fields in several
variables* (arXiv:1303.1005v2, notation on p. 3 and power series order immediately before
Theorem 5.1, p. 13)][hu2015pythagoras] (not read; unverified). -/
@[expose] public noncomputable def start (f : K⸨X⸩) : Option (ℤ × K × K⸨X⸩) := by
  classical
  exact if f = 0 then none else some (f.order, f.leadingCoeff, single f.order f.leadingCoeff)

/-- **Expansion at the first nonzero coefficient.** `start f` is absent exactly for zero.
For a nonzero Laurent series over a field, the first exponent $N$ is unique, and there is a
unique sequence $a$ with $a_0 \ne 0$ giving $f=t^N\sum_{j\ge 0}a_jt^j$. The leading data
are $N$, the coefficient of $t^N$ and the corresponding monomial. The normalized series
$t^{-N}f$ is a power series unit. Its coefficient at $j$ is the coefficient of $f$ at
$N+j$, so its constant term is the leading coefficient of $f$.

Source: [The Mathlib Community, *Mathlib* (HahnSeries.leadingCoeff_eq,
LaurentSeries.single_order_mul_powerSeriesPart, LaurentSeries.ofPowerSeries_powerSeriesPart,
LaurentSeries.powerSeriesPart_coeff and PowerSeries.isUnit_iff_constantCoeff)][mathlib-v4-36-0]
(not read; unverified). -/
public theorem rules (f : K⸨X⸩) :
    (start f = none ↔ f = 0) ∧ (f ≠ 0 →
      (∃! N : ℤ, f.coeff N ≠ 0 ∧ ∀ j < N, f.coeff j = 0) ∧
      (∃! a : ℕ → K, a 0 ≠ 0 ∧ single f.order 1 * ofPowerSeries ℤ K (PowerSeries.mk a) = f) ∧
      start f = some (f.order, f.coeff f.order, single f.order (f.coeff f.order)) ∧
      (∀ j : ℕ, PowerSeries.coeff j f.powerSeriesPart = f.coeff (f.order + j)) ∧
      ofPowerSeries ℤ K f.powerSeriesPart = single (-f.order) 1 * f ∧
      PowerSeries.constantCoeff f.powerSeriesPart = f.coeff f.order ∧
      IsUnit f.powerSeriesPart) := by
  refine ⟨by simp [start], ?_⟩
  intro hf
  have hn : f.coeff f.order ≠ 0 := coeff_order_eq_zero.not.mpr hf
  have hc : PowerSeries.constantCoeff f.powerSeriesPart = f.coeff f.order := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff]
    simp
  refine ⟨?_, ?_, by simp [start, hf, leadingCoeff_eq], f.powerSeriesPart_coeff,
    f.ofPowerSeries_powerSeriesPart, hc, ?_⟩
  · refine ⟨f.order, ⟨hn, fun _ hj ↦ coeff_eq_zero_of_lt_order hj⟩, ?_⟩
    rintro N ⟨hN, hz⟩
    exact le_antisymm (le_of_not_gt fun h ↦ hn (hz _ h)) (order_le_of_coeff_ne_zero hN)
  · refine ⟨fun j ↦ f.coeff (f.order + j), ⟨by simpa using hn, f.single_order_mul_powerSeriesPart⟩,
      ?_⟩
    rintro a ⟨_, ha⟩
    funext j
    have h := congrArg (fun g : K⸨X⸩ ↦ g.coeff (j + f.order)) ha
    change a j = f.coeff (f.order + j)
    rw [add_comm f.order]
    simpa only [coeff_single_mul_add, one_mul, ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
      using h
  · rw [PowerSeries.isUnit_iff_constantCoeff, hc]
    exact isUnit_iff_ne_zero.mpr hn

end LaurentStart
