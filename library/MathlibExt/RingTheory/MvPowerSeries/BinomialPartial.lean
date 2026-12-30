/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Finsupp.Fin
public import Mathlib.Data.Finset.Powerset
public import Mathlib.RingTheory.PowerSeries.Basic

/-! # Binomial partial derivatives of bivariate formal power series -/

namespace BinomialPartial

@[expose] public noncomputable section

/-- The exponent vector of `X^i Y^j`, using Mathlib's `finTwoArrowEquiv'`. -/
abbrev pair (i j : ℕ) : Fin 2 →₀ ℕ := (finTwoArrowEquiv' ℕ).symm (i, j)

variable {K : Type*} [Field K]

/-- The coefficient of `Y^j` in `P`, regarded as a formal power series in `X`. -/
def slice (P : MvPowerSeries (Fin 2) K) (j : ℕ) : PowerSeries K :=
  PowerSeries.mk fun i => MvPowerSeries.coeff (pair i j) P

/-- The binomial partial derivative of order `m` in `Y` over a field of any characteristic.
Each term `aⱼ(X) Y^j` with `j ≥ m` contributes `j.choose m` copies of `aⱼ(X) Y^(j-m)`.
Terms with `j < m` contribute nothing. This uses repeated addition, not factorial division.

Source: [Yining Hu, *Implicit Function Theorem for Formal Power Series*
(Integers 18A (2018), A9, Definition 1, p. 2)][hu2018implicit] (not read; unverified). -/
def partialY (m : ℕ) (P : MvPowerSeries (Fin 2) K) : MvPowerSeries (Fin 2) K :=
  fun d => (d 1 + m).choose m • MvPowerSeries.coeff (pair (d 0) (d 1 + m)) P

/-- Over any field, `PowerSeries.coeff_mk` identifies the coefficients of the `Y`-slices.
The derivative leaves the `X` index unchanged and moves slice `j ≥ m` to `j - m`, scaled
by `j.choose m`. This number counts the `m`-element subsets of `Fin j` by
`Finset.card_powersetCard`. Order zero is the identity by `Nat.choose_zero_right`. -/
theorem rules (P : MvPowerSeries (Fin 2) K) (m : ℕ) :
    (∀ i j, PowerSeries.coeff i (slice P j) = MvPowerSeries.coeff (pair i j) P) ∧
    (∀ i j, MvPowerSeries.coeff (pair i j) (partialY m P) =
      (j + m).choose m • MvPowerSeries.coeff (pair i (j + m)) P) ∧
    (∀ j, m ≤ j → slice (partialY m P) (j - m) = j.choose m • slice P j) ∧
    (∀ j, ((Finset.univ : Finset (Fin j)).powersetCard m).card = j.choose m) ∧
    partialY 0 P = P := by
  have hs (Q : MvPowerSeries (Fin 2) K) (i j : ℕ) :
      PowerSeries.coeff i (slice Q j) = MvPowerSeries.coeff (pair i j) Q :=
    PowerSeries.coeff_mk _ _
  have hd (i j : ℕ) : MvPowerSeries.coeff (pair i j) (partialY m P) =
      (j + m).choose m • MvPowerSeries.coeff (pair i (j + m)) P := rfl
  refine ⟨hs P, hd, ?_, fun j => by simp, ?_⟩
  · intro j hj
    apply PowerSeries.ext
    intro i
    rw [hs, hd, Nat.sub_add_cancel hj, map_nsmul, hs]
  · apply MvPowerSeries.ext
    intro d
    have h : pair (d 0) (d 1) = d := (finTwoArrowEquiv' ℕ).symm_apply_apply d
    change (d 1 + 0).choose 0 • MvPowerSeries.coeff (pair (d 0) (d 1 + 0)) P = _
    simp [h]

end

end BinomialPartial
