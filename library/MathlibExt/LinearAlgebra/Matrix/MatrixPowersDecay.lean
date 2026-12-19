/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Decay of powers of complex matrices

The powers of a finite complex square matrix tend to zero exactly when its spectral radius
is less than one. The proof uses the induced infinity operator norm, Gelfand's formula and
a geometric bound on the norms of the powers.

## References

* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §1.8.4,
  Theorem 1.10 (p. 20) for the matrix criterion. Saad's sufficiency proof uses Jordan form.
  <https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>
-/

public section

open Filter
open scoped Matrix.Norms.Operator Topology

namespace Matrix

/-- The powers of a finite complex square matrix converge to zero in the topology of the
induced infinity operator norm (the maximum absolute row sum) if and only if its spectral
radius is strictly less than one. In positive dimension the algebra spectrum is the set of
eigenvalues, and the radius is their maximum modulus. An empty index type is allowed: its
matrix algebra is trivial and its spectral radius is zero.

Source: Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003,
§1.8.4, Theorem 1.10, p. 20. Saad uses Jordan form for sufficiency; the proof here uses
Gelfand's formula and a geometric bound on the norms of the powers. -/
theorem tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    Tendsto (fun n : ℕ ↦ A ^ n) atTop (𝓝 0) ↔ spectralRadius ℂ A < 1 := by
  rw [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.ofReal_lt_one]
  constructor
  · intro h
    have hnorm : Tendsto (fun n : ℕ ↦ ‖A ^ n‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp h
    have hsmall : ∀ᶠ n : ℕ in atTop, ‖A ^ n‖ < 1 := hnorm.eventually_lt_const zero_lt_one
    obtain ⟨n, hn0, hn⟩ := ((eventually_ne_atTop (0 : ℕ)).and hsmall).exists
    refine lt_of_not_ge fun hρ ↦ ?_
    have hpow : 1 ≤ gelfandRadius A ^ n := one_le_pow₀ hρ
    exact hn.not_ge (hpow.trans (gelfandRadius_pow_le_norm_pow A hn0))
  · intro h
    obtain ⟨r, hAr, hr1⟩ := exists_between h
    have hr0 : 0 < r := (gelfandRadius_nonneg A).trans_lt hAr
    obtain ⟨C, _, hbound⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt A hAr
    have hgeom : Tendsto (fun n : ℕ ↦ C * r ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul C
    exact squeeze_zero_norm' (Eventually.of_forall hbound) hgeom

end Matrix
