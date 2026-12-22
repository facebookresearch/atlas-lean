/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Interval predictors for positive discrete-time systems

An interval predictor propagates a lower and an upper bound that enclose every trajectory of a
system whose parameters, inputs and initial state are only known to lie in given intervals.

## Main results

* `Matrix.mulVec_mem_Icc`: for a constant matrix `A` and `xLo ≤ x ≤ xHi`, the vector `A x`
  lies between `A⁺ xLo - A⁻ xHi` and `A⁺ xHi - A⁻ xLo`, where `A⁺ = max 0 A` and `A⁻ = A⁺ - A`
  elementwise.
* `IntervalPredictor.scalar_mem_Icc`: the lower and upper recursions
  `xLo (t + 1) = aLo t * xLo t + dLo t` and `xHi (t + 1) = aHi t * xHi t + dHi t` enclose every
  nonnegative trajectory of `x (t + 1) = a t * x t + d t` with `a t ∈ [aLo t, aHi t]`,
  `0 ≤ aLo t` and `d t ∈ [dLo t, dHi t]`.
* `IntervalPredictor.scalar_bounded`: both recursions stay bounded when `aHi t ≤ 1 - ε` for some
  `ε ∈ (0, 1)` and the input bounds are bounded.

## References

* D. Efimov and R. Ushirobira, *On an interval prediction of COVID-19 development based on a
  SEIR epidemic model*, Annual Reviews in Control 51 (2021), Section 5.1 (Lemma 1, Eq. (5),
  and the scalar predictor), <https://doi.org/10.1016/j.arcontrol.2021.01.006>.
-/

@[expose] public section

namespace Matrix

variable {m n R : Type*} [Fintype n] [Ring R] [LinearOrder R] [IsOrderedRing R]

/-- **Interval bound for a matrix–vector product.** Let `A` be a constant matrix and write
`A⁺ = max 0 A` and `A⁻ = A⁺ - A` elementwise. If `xLo ≤ x ≤ xHi` elementwise, then
`A⁺ xLo - A⁻ xHi ≤ A x ≤ A⁺ xHi - A⁻ xLo` elementwise, that is, `A x` lies in the interval
`[A⁺ xLo - A⁻ xHi, A⁺ xHi - A⁻ xLo]` of the elementwise order.

Source: D. Efimov and R. Ushirobira, *On an interval prediction of COVID-19 development based on
a SEIR epidemic model*, Annual Reviews in Control 51 (2021), Section 5.1, Lemma 1 (1), Eq. (5),
quoting D. Efimov and T. Raïssi (2016), <https://doi.org/10.1016/j.arcontrol.2021.01.006>. -/
theorem mulVec_mem_Icc (A : Matrix m n R) {xLo x xHi : n → R} (hlo : xLo ≤ x)
    (hhi : x ≤ xHi) :
    A *ᵥ x ∈ Set.Icc (A.map (max 0) *ᵥ xLo - (A.map (max 0) - A) *ᵥ xHi)
      (A.map (max 0) *ᵥ xHi - (A.map (max 0) - A) *ᵥ xLo) := by
  refine ⟨fun i => ?_, fun i => ?_⟩ <;>
    simp only [Pi.sub_apply, mulVec, dotProduct, map_apply, ← Finset.sum_sub_distrib] <;>
    refine Finset.sum_le_sum fun j _ => ?_
  · have h₁ : 0 ≤ max 0 (A i j) := le_max_left _ _
    have h₂ : 0 ≤ max 0 (A i j) - A i j := sub_nonneg.mpr (le_max_right _ _)
    calc max 0 (A i j) * xLo j - (max 0 (A i j) - A i j) * xHi j
        ≤ max 0 (A i j) * x j - (max 0 (A i j) - A i j) * x j :=
          sub_le_sub (mul_le_mul_of_nonneg_left (hlo j) h₁)
            (mul_le_mul_of_nonneg_left (hhi j) h₂)
      _ = A i j * x j := by rw [sub_mul, sub_sub_cancel]
  · have h₁ : 0 ≤ max 0 (A i j) := le_max_left _ _
    have h₂ : 0 ≤ max 0 (A i j) - A i j := sub_nonneg.mpr (le_max_right _ _)
    calc A i j * x j = max 0 (A i j) * x j - (max 0 (A i j) - A i j) * x j := by
          rw [sub_mul, sub_sub_cancel]
      _ ≤ max 0 (A i j) * xHi j - (max 0 (A i j) - A i j) * xLo j :=
          sub_le_sub (mul_le_mul_of_nonneg_left (hhi j) h₁)
            (mul_le_mul_of_nonneg_left (hlo j) h₂)

end Matrix

namespace IntervalPredictor

variable {R : Type*}

/-- **Interval predictor for a positive scalar recursion.** Let `x (t + 1) = a t * x t + d t`
with `0 ≤ x t` for all `t`, `a t ∈ [aLo t, aHi t]` with `0 ≤ aLo t`, `d t ∈ [dLo t, dHi t]`, and
`x 0 ∈ [xLo 0, xHi 0]` with `0 ≤ xLo 0`. If `xLo (t + 1) = aLo t * xLo t + dLo t` and
`xHi (t + 1) = aHi t * xHi t + dHi t`, then `x t ∈ [xLo t, xHi t]` for all `t`.

The source assumes `0 ≤ xLo 0`; the enclosure holds without it, so `_hxLo₀` is unused.

Source: D. Efimov and R. Ushirobira, *On an interval prediction of COVID-19 development based on
a SEIR epidemic model*, Annual Reviews in Control 51 (2021), Section 5.1 (the scalar case after
Lemma 1), <https://doi.org/10.1016/j.arcontrol.2021.01.006>. -/
theorem scalar_mem_Icc [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {x a d aLo aHi dLo dHi xLo xHi : ℕ → R}
    (hx : ∀ t, x (t + 1) = a t * x t + d t) (hx₀ : ∀ t, 0 ≤ x t)
    (ha : ∀ t, a t ∈ Set.Icc (aLo t) (aHi t)) (haLo : ∀ t, 0 ≤ aLo t)
    (hd : ∀ t, d t ∈ Set.Icc (dLo t) (dHi t))
    (_hxLo₀ : 0 ≤ xLo 0) (hinit : x 0 ∈ Set.Icc (xLo 0) (xHi 0))
    (hLo : ∀ t, xLo (t + 1) = aLo t * xLo t + dLo t)
    (hHi : ∀ t, xHi (t + 1) = aHi t * xHi t + dHi t) :
    ∀ t, x t ∈ Set.Icc (xLo t) (xHi t) := by
  intro t
  induction t with
  | zero => exact hinit
  | succ t ih =>
    rw [hx, hLo, hHi]
    exact ⟨add_le_add ((mul_le_mul_of_nonneg_left ih.1 (haLo t)).trans
        (mul_le_mul_of_nonneg_right (ha t).1 (hx₀ t))) (hd t).1,
      add_le_add ((mul_le_mul_of_nonneg_left ih.2 ((haLo t).trans (ha t).1)).trans
        (mul_le_mul_of_nonneg_right (ha t).2 ((hx₀ t).trans ih.2))) (hd t).2⟩

/-- One step of a contracting affine recursion keeps a sufficiently large bound. -/
private theorem abs_affine_le [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {ε c M y z u : R} (hε : 0 < ε) (hc₀ : 0 ≤ c) (hc : c ≤ 1 - ε)
    (hy : |y| ≤ max z (M / ε)) (hu : |u| ≤ M) : |c * y + u| ≤ max z (M / ε) := by
  set K := max z (M / ε)
  have hMK : M ≤ ε * K := by
    have := le_max_right z (M / ε)
    rw [div_le_iff₀ hε] at this
    linarith
  calc |c * y + u| ≤ |c * y| + |u| := abs_add_le _ _
    _ = c * |y| + |u| := by rw [abs_mul, abs_of_nonneg hc₀]
    _ ≤ (1 - ε) * K + M := by
        have hK : 0 ≤ K := (abs_nonneg y).trans hy
        nlinarith [mul_le_mul hc hy (abs_nonneg y) (by linarith)]
    _ ≤ K := by linarith

/-- **Boundedness of the scalar interval predictor.** Let `0 ≤ aLo t ≤ aHi t ≤ 1 - ε` for all
`t`, with `0 < ε < 1`, and let the input bounds be bounded: `|dLo t| ≤ M` and `|dHi t| ≤ M` for
all `t`. Then the recursions `xLo (t + 1) = aLo t * xLo t + dLo t` and
`xHi (t + 1) = aHi t * xHi t + dHi t` are bounded: there is `C` with `|xLo t| ≤ C` and
`|xHi t| ≤ C` for all `t`.

The source assumes `ε < 1`; the bound holds for every `ε > 0`, so `_hε₁` is unused.

Source: D. Efimov and R. Ushirobira, *On an interval prediction of COVID-19 development based on
a SEIR epidemic model*, Annual Reviews in Control 51 (2021), Section 5.1 (the scalar case after
Lemma 1), <https://doi.org/10.1016/j.arcontrol.2021.01.006>. -/
theorem scalar_bounded [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {aLo aHi dLo dHi xLo xHi : ℕ → R} {ε M : R} (hε : 0 < ε) (_hε₁ : ε < 1)
    (haLo : ∀ t, 0 ≤ aLo t) (ha : ∀ t, aLo t ≤ aHi t) (haHi : ∀ t, aHi t ≤ 1 - ε)
    (hdLo : ∀ t, |dLo t| ≤ M) (hdHi : ∀ t, |dHi t| ≤ M)
    (hLo : ∀ t, xLo (t + 1) = aLo t * xLo t + dLo t)
    (hHi : ∀ t, xHi (t + 1) = aHi t * xHi t + dHi t) :
    ∃ C, ∀ t, |xLo t| ≤ C ∧ |xHi t| ≤ C := by
  refine ⟨max (max |xLo 0| |xHi 0|) (M / ε), fun t => ?_⟩
  induction t with
  | zero => exact ⟨le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _)⟩
  | succ t ih =>
    rw [hLo, hHi]
    exact ⟨abs_affine_le hε (haLo t) ((ha t).trans (haHi t)) ih.1 (hdLo t),
      abs_affine_le hε ((haLo t).trans (ha t)) (haHi t) ih.2 (hdHi t)⟩

end IntervalPredictor
