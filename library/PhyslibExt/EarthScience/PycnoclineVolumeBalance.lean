/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cubic volume balance for the Atlantic pycnocline

The four volume transports determine a cubic equation for the pycnocline depth.

## i. Overview

A single positive depth `D` describes the Atlantic pycnocline and the thickness of the
northward flow. The prescribed density contrast `Δρ` is the northern density minus the
lower-latitude density, evaluated at depth `D` or deeper. The sign of `Δρ` is unrestricted.
Admissible solutions must have nonnegative northern transport.

For fixed coefficients the depth dependence reduces to four terms. Northern sinking is
`A * D ^ 2`, the eddy return is `B * D`, Ekman upwelling is `W` and tropical upwelling is
`U / D`. All quantities are numerical values in fixed units. At one unit of depth the
removal and supply rates are `A + B` and `W + U`. Their signs indicate whether each side
has any active transport when the coefficients are nonnegative.

## ii. Key results

- `volume_balance_iff` gives the cubic and its converse at positive depth.
- `isBalanced_iff` identifies which roots obey the northern transport constraint.
- `classify_depths` distinguishes a unique depth, every positive depth and no depth.

## iii. Table of contents

- A. Volume conservation and the cubic
- B. Existence and uniqueness for fixed coefficients
- C. Classification including vanishing transports

## iv. References

- [A. Levermann and A. Griesel, *Solution of a model for the oceanic pycnocline depth:
  Scaling of overturning strength and meridional pressure difference* (§1, paragraph 3,
  pp. 1–2, (1)–(5), and §2, paragraph 4, p. 2, (8))][levermann2004pycnocline].
- [A. Levermann and J. J. Fürst, *Atlantic pycnocline theory scrutinized using a coupled
  climate model* (§1, p. 1, paragraphs 2–3, text after (1))][levermann2010pycnocline]
  for the prescribed density contrast and the sampling depth.
- [J. J. Fürst and A. Levermann, *A minimal model for wind- and mixing-driven overturning:
  threshold behavior for both driving mechanisms* (§2.1, p. 241, (2) and text after
  (5))][fuerst2012overturning] for the Coriolis magnitude and the order of subtraction.
-/

namespace PhyslibExt.EarthScience.PycnoclineVolumeBalance

open Set

variable {A B W U D : ℝ}

/-! ## A. Volume conservation and the cubic -/

private lemma balance_iff_cubic (hD : 0 < D) :
    A * D ^ 2 + B * D = W + U / D ↔ A * D ^ 3 + B * D ^ 2 - W * D - U = 0 := by
  have h : (A * D ^ 2 + B * D - (W + U / D)) * D =
      A * D ^ 3 + B * D ^ 2 - W * D - U := by
    rw [sub_mul, add_mul, add_mul, div_mul_cancel₀ _ hD.ne']
    ring
  rw [← h, mul_eq_zero, or_iff_left hD.ne', sub_eq_zero]

/-- At positive depth `D`, northern sinking plus the Gent–McWilliams eddy return equals
Ekman plus tropical upwelling exactly when the Atlantic pycnocline cubic holds.
Assume nonnegative northern transport for the chosen signed density contrast `Δρ`.
The Coriolis magnitude `f`, density `ρ`, length `Lx`, gravity `g` and area `Au` are positive.
The coefficients, diffusivity `Kv` and stress `τ` are nonnegative. The underscored hypotheses
record the physical domain and parameter conventions. Clearing the denominator needs
only positive depth and the transport formulas.

Source: [A. Levermann and A. Griesel, *Solution of a model for the oceanic pycnocline depth:
Scaling of overturning strength and meridional pressure difference* (§1, paragraph 3,
pp. 1–2, (1)–(5))][levermann2004pycnocline]. -/
public theorem volume_balance_iff {g Δρ γn γe γgm γu Kv Au Lx τ ρ f Tn Te Tgm Tu : ℝ}
    (hD : 0 < D) (_hg : 0 < g) (_hn : 0 ≤ γn) (_he : 0 ≤ γe) (_hgm : 0 ≤ γgm)
    (_hu : 0 ≤ γu) (_hKv : 0 ≤ Kv) (_hAu : 0 < Au) (_hmix : γu = Kv * Au)
    (_hLx : 0 < Lx) (_hτ : 0 ≤ τ) (_hρ : 0 < ρ) (_hf : 0 < f)
    (hTn : Tn = γn * g * Δρ * D ^ 2) (_hpos : 0 ≤ Tn)
    (hTe : Te = Lx * τ / (ρ * f)) (hwind : Lx * τ / (ρ * f) = 2 * γe)
    (hTgm : Tgm = γgm * D) (hTu : Tu = γu / D) :
    Tn + Tgm = Te + Tu ↔ γn * g * Δρ * D ^ 3 + γgm * D ^ 2 - 2 * γe * D - γu = 0 := by
  rw [hTn, hTe, hwind, hTgm, hTu]
  exact balance_iff_cubic hD

/-- A positive depth with nonnegative northern transport and conserved volume.
The coefficients are `A = γn * g * Δρ`, `B = γgm`, `W = 2 * γe` and `U = γu`. -/
@[expose] public def IsBalanced (A B W U D : ℝ) : Prop :=
  0 < D ∧ 0 ≤ A * D ^ 2 ∧ A * D ^ 2 + B * D = W + U / D

/-- For arbitrary coefficients a depth is admissible and balanced precisely when it is
a positive root of the cubic and the signed northern coefficient `A` is nonnegative. -/
public lemma isBalanced_iff :
    IsBalanced A B W U D ↔ 0 < D ∧ 0 ≤ A ∧ A * D ^ 3 + B * D ^ 2 - W * D - U = 0 := by
  constructor
  · rintro ⟨hD, hn, h⟩
    exact ⟨hD, nonneg_of_mul_nonneg_left hn (pow_pos hD 2), (balance_iff_cubic hD).mp h⟩
  · rintro ⟨hD, hA, h⟩
    exact ⟨hD, mul_nonneg hA (sq_nonneg D), (balance_iff_cubic hD).mpr h⟩

/-! ## B. Existence and uniqueness for fixed coefficients -/

private lemma residual_strictMonoOn (hA : 0 ≤ A) (hB : 0 ≤ B) (hU : 0 ≤ U)
    (hAB : 0 < A + B) :
    StrictMonoOn (fun d => A * d ^ 2 + B * d - (W + U / d)) (Ioi (0 : ℝ)) := by
  intro x hx y _ hxy
  change 0 < x at hx
  have hp : 0 < A * (y + x) + B := by
    rcases hA.eq_or_lt with ha | ha
    · rw [← ha, zero_mul, zero_add]
      simpa [← ha] using hAB
    · exact add_pos_of_pos_of_nonneg (mul_pos ha (add_pos (hx.trans hxy) hx)) hB
  dsimp only
  linarith only [mul_pos (sub_pos.mpr hxy) hp, div_le_div_of_nonneg_left hU hx hxy.le]

/-- With nonnegative northern, eddy and mixing coefficients, `A + B > 0` and `W + U > 0`
at one unit of depth guarantee a unique positive balanced depth. The total removal
grows strictly with depth, while the total supply is nonincreasing. -/
public lemma existsUnique_depth (hA : 0 ≤ A) (hB : 0 ≤ B) (hU : 0 ≤ U)
    (hAB : 0 < A + B) (hWU : 0 < W + U) : ∃! d, IsBalanced A B W U d := by
  let F (d : ℝ) := A * d ^ 2 + B * d - (W + U / d)
  -- The depths 1 and (W + U) / (A + B) bracket a zero in either order.
  let a := min 1 ((W + U) / (A + B))
  let b := max 1 ((W + U) / (A + B))
  have ha : 0 < a := lt_min zero_lt_one (div_pos hWU hAB)
  have ha₁ : a ≤ 1 := min_le_left _ _
  have hb₁ : 1 ≤ b := le_max_left _ _
  have hb := zero_lt_one.trans_le hb₁
  have hlo : F a ≤ 0 := by
    have ht : a * (A + B) ≤ W + U := (le_div_iff₀ hAB).mp (min_le_right _ _)
    have hu : U ≤ U / a := (le_div_iff₀ ha).mpr (mul_le_of_le_one_right hU ha₁)
    dsimp only [F]
    linarith only [ht, hu, mul_nonneg (mul_nonneg hA ha.le) (sub_nonneg.mpr ha₁)]
  have hhi : 0 ≤ F b := by
    have ht : W + U ≤ b * (A + B) := (div_le_iff₀ hAB).mp (le_max_right _ _)
    have hu : U / b ≤ U := (div_le_iff₀ hb).mpr (le_mul_of_one_le_right hU hb₁)
    dsimp only [F]
    linarith only [ht, hu, mul_nonneg (mul_nonneg hA hb.le) (sub_nonneg.mpr hb₁)]
  have hc : ContinuousOn F (Icc a b) := by
    have hs : Continuous (fun d : ℝ => A * d ^ 2 + B * d) := by fun_prop
    have hu : ContinuousOn (fun d => U / d) (Icc a b) :=
      continuousOn_const.div continuousOn_id fun _ hd => (ha.trans_le hd.1).ne'
    exact hs.continuousOn.sub (continuousOn_const.add hu)
  obtain ⟨d, hd, he⟩ := intermediate_value_Icc (ha₁.trans hb₁) hc
    (show 0 ∈ Icc (F a) (F b) from ⟨hlo, hhi⟩)
  have hp := ha.trans_le hd.1
  refine ⟨d, ⟨hp, mul_nonneg hA (sq_nonneg d), sub_eq_zero.mp he⟩, ?_⟩
  intro y hy
  exact (residual_strictMonoOn (W := W) hA hB hU hAB).injOn hy.1 hp
    ((sub_eq_zero.mpr hy.2.2).trans he.symm)

/-! ## C. Classification including vanishing transports -/

/-- For nonnegative eddy, wind and mixing coefficients and signed `A`, exactly one positive
depth is admissible when `A ≥ 0` and each side has at least one positive coefficient.
Every positive depth works if all four coefficients vanish. All other cases lack a solution.
This classification is derived directly from the balance with fixed density contrast. -/
public lemma classify_depths (hB : 0 ≤ B) (hW : 0 ≤ W) (hU : 0 ≤ U) :
    if 0 ≤ A ∧ 0 < A + B ∧ 0 < W + U then ∃! d, IsBalanced A B W U d
    else if A = 0 ∧ B = 0 ∧ W = 0 ∧ U = 0 then ∀ d, IsBalanced A B W U d ↔ 0 < d
    else ¬∃ d, IsBalanced A B W U d := by
  split_ifs with h hzero
  · exact existsUnique_depth h.1 hB hU h.2.1 h.2.2
  · rcases hzero with ⟨rfl, rfl, rfl, rfl⟩
    simp [IsBalanced]
  · rintro ⟨d, hd, hn, he⟩
    have hA := nonneg_of_mul_nonneg_left hn (pow_pos hd 2)
    have hiff : A = 0 ∧ B = 0 ↔ W = 0 ∧ U = 0 := by
      have hz : A * d ^ 2 + B * d = 0 ↔ W + U / d = 0 := by rw [he]
      rw [add_eq_zero_iff_of_nonneg hn (mul_nonneg hB hd.le),
        add_eq_zero_iff_of_nonneg hW (div_nonneg hU hd.le)] at hz
      simpa [mul_eq_zero, div_eq_zero_iff, hd.ne'] using hz
    by_cases hx : A = 0 ∧ B = 0
    · exact hzero ⟨hx.1, hx.2, hiff.mp hx⟩
    have hy := mt hiff.mpr hx
    apply h
    exact ⟨hA, lt_of_le_of_ne (add_nonneg hA hB)
      (Ne.symm (mt (add_eq_zero_iff_of_nonneg hA hB).mp hx)),
      lt_of_le_of_ne (add_nonneg hW hU)
      (Ne.symm (mt (add_eq_zero_iff_of_nonneg hW hU).mp hy))⟩

end PhyslibExt.EarthScience.PycnoclineVolumeBalance
