/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.KineticProofreadingLeErrorFractionOfEquilibrium
import Mathlib.Tactic.LinearCombination

/-!
# Two-stage kinetic proofreading error fraction

`WantedExt.Biology.Biophysics.KineticProofreadingWanted.TwoStageSteady` describes the
steady-state equations of scheme [4] for one substrate.
With all eleven rates and the free site concentration strictly positive,
`WantedExt.Biology.Biophysics.KineticProofreadingWanted.twoStage_errorFraction` computes
the product flux ratio for two substrates satisfying these equations, allowing unequal
on-rates.
`WantedExt.Biology.Biophysics.KineticProofreadingWanted.twoStage_balance` eliminates the
first-stage concentration and establishes positivity of the second-stage concentration
when all seven rates and the free site concentration are strictly positive. The two
balances and nonzero denominators give the flux ratio by cross multiplication.

## Main results

* `WantedExt.Biology.Biophysics.KineticProofreadingWanted.twoStage_errorFraction`
  identifies the product flux ratio with
  `Domains.Biology.Biophysics.KineticProofreading.errorFraction`.

Sources: J. J. Hopfield, "Kinetic proofreading: a new mechanism for reducing errors in
biosynthetic processes requiring high specificity", Proc. Natl. Acad. Sci. USA 71 (1974)
4135–4139, Eqs. [4]–[5].
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.KineticProofreadingWanted

/-- The steady-state equations of scheme [4] for one substrate `S`: the complexes `Sc`
(concentration `x`) and `Sc*` (concentration `y`) satisfy
`k'_S c - k_S x - m' x + m y = 0` and `m' x - m y - l_S y + l'_S c - W y = 0`. -/
def TwoStageSteady (kOn kOff m' m l l' W c x y : ℝ) : Prop :=
  kOn * c - kOff * x - m' * x + m * y = 0 ∧ m' * x - m * y - l * y + l' * c - W * y = 0

private theorem twoStage_balance (kOn kOff m' m l l' W c x y : ℝ)
    (hkOn : 0 < kOn) (hkOff : 0 < kOff) (hm' : 0 < m') (hm : 0 < m)
    (hl : 0 < l) (hl' : 0 < l') (hW : 0 < W) (hc : 0 < c)
    (h : TwoStageSteady kOn kOff m' m l l' W c x y) :
    0 < y ∧ ((kOff + m') * (W + l) + kOff * m) * y =
      (l' * (kOff + m') + m' * kOn) * c := by
  let A := l' * (kOff + m') + m' * kOn
  let D := (kOff + m') * (W + l) + kOff * m
  have hA : 0 < A := add_pos (mul_pos hl' (add_pos hkOff hm')) (mul_pos hm' hkOn)
  have hD : 0 < D :=
    add_pos (mul_pos (add_pos hkOff hm') (add_pos hW hl)) (mul_pos hkOff hm)
  have hbalance : D * y = A * c := by
    dsimp [D, A]
    linear_combination -m' * h.1 - (kOff + m') * h.2
  exact ⟨(mul_pos_iff_of_pos_left hD).mp (hbalance.symm ▸ mul_pos hA hc), hbalance⟩

open Domains.Biology.Biophysics.KineticProofreading in
/-- **Two-stage error fraction** (Hopfield 1974, Eqs. [4]–[5]). Let all rates
`k'_C, k'_D, k_C, k_D, m', m, l_C, l_D, l'_C, l'_D, W > 0` and the free site concentration
`c > 0`: the full scheme [4], with every step present. Let `(x_C, y_C)` and `(x_D, y_D)` satisfy
the steady-state equations of scheme [4] for `C` and `D`. Then the product flux ratio
`W y_D / (W y_C)` equals Eq. [5], which the source gives as the error fraction of "the full
reaction of Eq. [4]", with no special supposition about the on-rates.

Source: Hopfield (1974), Eq. [5]. -/
public theorem twoStage_errorFraction (kC kD kOnC kOnD m' m lC lD l'C l'D W c xC yC xD yD : ℝ)
    (hkC : 0 < kC) (hkD : 0 < kD) (hkOnC : 0 < kOnC) (hkOnD : 0 < kOnD) (hm' : 0 < m')
    (hm : 0 < m) (hlC : 0 < lC) (hlD : 0 < lD) (hl'C : 0 < l'C) (hl'D : 0 < l'D) (hW : 0 < W)
    (hc : 0 < c) (hC : TwoStageSteady kOnC kC m' m lC l'C W c xC yC)
    (hD : TwoStageSteady kOnD kD m' m lD l'D W c xD yD) :
    W * yD / (W * yC) = errorFraction kC kD kOnC kOnD m' m lC lD l'C l'D W
    := by
  have hC' := twoStage_balance kOnC kC m' m lC l'C W c xC yC
    hkOnC hkC hm' hm hlC hl'C hW hc hC
  have hD' := twoStage_balance kOnD kD m' m lD l'D W c xD yD
    hkOnD hkD hm' hm hlD hl'D hW hc hD
  have hdenD : 0 < (kD + m') * (W + lD) + kD * m :=
    add_pos (mul_pos (add_pos hkD hm') (add_pos hW hlD)) (mul_pos hkD hm)
  have hnumC : 0 < l'C * (kC + m') + m' * kOnC :=
    add_pos (mul_pos hl'C (add_pos hkC hm')) (mul_pos hm' hkOnC)
  unfold errorFraction
  apply (div_eq_div_iff (mul_ne_zero hW.ne' hC'.1.ne')
    (mul_ne_zero hdenD.ne' hnumC.ne')).mpr
  linear_combination
    W * (l'C * (kC + m') + m' * kOnC) * hD'.2 -
      W * (l'D * (kD + m') + m' * kOnD) * hC'.2

end WantedExt.Biology.Biophysics.KineticProofreadingWanted
