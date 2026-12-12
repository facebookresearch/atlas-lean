/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Constant-pressure cake filtration

With positive constant area, pressure drop, viscosity and medium resistance, and nonnegative
constant specific cake resistance and solids concentration, the cake resistance is proportional to
filtrate volume. For a nonnegative volume history starting at zero, continuous on `[0, H]` for
`H ≥ 0` and satisfying the stipulated resistance-law ODE on `(0, H)`, the elapsed time is a
quadratic in the volume. This quadratic is strictly increasing on nonnegative volumes and has a
unique nonnegative inverse value for every nonnegative time, including the linear zero-cake case.

## References

- Monica Lamm and Laura Jarboe, *Chemical Engineering Separations: A Handbook for Students*,
  LibreTexts, §1.6, “Resistance from Filter Cake” and “Operation with Constant Pressure”,
  equations (26.3)–(26.6).
  <https://eng.libretexts.org/Bookshelves/Chemical_Engineering/Chemical_Engineering_Separations%3A_A_Handbook_for_Students_(Lamm_and_Jarboe)/01%3A_Chapters/1.06%3A_Membranes>
-/

namespace Domains.Physics.FluidMechanics

/-- **Constant-pressure cake filtration.** For positive real filter area `A`,
pressure drop `ΔP`, filtrate viscosity `μ` and medium resistance `Rₘ`, and nonnegative
specific cake resistance `α` and solids concentration `c`, put
$a = \mu\alpha c/(2A^2\Delta P)$, $b = \mu R_m/(A\Delta P)$ and $T(v) = av^2+bv$.
For any `H ≥ 0`, suppose `V` is continuous and nonnegative on `[0, H]`, with `V 0 = 0`,
and has derivative $A\Delta P/(\mu(R_m+\alpha c V(s)/A))$ at each `s ∈ (0, H)`.
Then $T(V(s))=s$ throughout `[0, H]`, including both endpoints.

The map `T` is strictly increasing on `[0, ∞)`. For each `t ≥ 0`, the unique `v ≥ 0`
with `T v = t` is $t/b$ if $\alpha c = 0$, and $(\sqrt{b^2+4at}-b)/(2a)$ otherwise.
The latter is the plus-square-root branch, which also gives zero at `t = 0`.
The ODE is assumed, not derived; zero medium resistance and compressible cakes are excluded.

Source: Monica Lamm and Laura Jarboe, *Chemical Engineering Separations: A Handbook for Students*,
LibreTexts, §1.6, equations (26.3)–(26.6). The polynomial form includes zero initial volume and
zero cake buildup without dividing by either. -/
public theorem constant_pressure_cake_filtration {A ΔP μ Rₘ α c : ℝ}
    (hA : 0 < A) (hP : 0 < ΔP) (hμ : 0 < μ) (hR : 0 < Rₘ) (hα : 0 ≤ α) (hc : 0 ≤ c) :
    let a := μ * (α * c) / (2 * A ^ 2 * ΔP)
    let b := μ * Rₘ / (A * ΔP)
    let T (v : ℝ) := a * v ^ 2 + b * v
    let volume (t : ℝ) :=
      if α * c = 0 then t / b else (Real.sqrt (b ^ 2 + 4 * a * t) - b) / (2 * a)
    (∀ H ≥ 0, ∀ V : ℝ → ℝ, V 0 = 0 → ContinuousOn V (Set.Icc 0 H) →
      (∀ s ∈ Set.Icc 0 H, 0 ≤ V s) →
      (∀ s ∈ Set.Ioo 0 H, HasDerivAt V (A * ΔP / (μ * (Rₘ + α * c * V s / A))) s) →
      ∀ s ∈ Set.Icc 0 H, T (V s) = s) ∧
    StrictMonoOn T (Set.Ici 0) ∧
    ∀ t ≥ 0, ∀ v : ℝ, (0 ≤ v ∧ T v = t) ↔ v = volume t := by
  intro a b T volume
  have ha : 0 ≤ a := div_nonneg (mul_nonneg hμ.le (mul_nonneg hα hc)) (by positivity)
  have hb : 0 < b := div_pos (mul_pos hμ hR) (mul_pos hA hP)
  have hmono : StrictMonoOn T (Set.Ici 0) := by
    intro u hu v _ huv
    exact add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huv.le 2) ha)
      (mul_lt_mul_of_pos_left huv hb)
  refine ⟨?_, hmono, ?_⟩
  · intro H _ V hV₀ hVcont hVnonneg hV' s hs
    have hstart : T (V 0) = 0 := by simp [T, hV₀]
    rcases hs.1.eq_or_lt with h | hs₀
    · simpa only [← h] using hstart
    have hT' (v : ℝ) : HasDerivAt T (2 * a * v + b) v := by
      convert (((hasDerivAt_id v).pow 2).const_mul a).add ((hasDerivAt_id v).const_mul b)
        using 1
      · rfl
      · simp only [id_eq, Nat.reduceSubDiff, pow_one, mul_one]
        ring
    have hTcont : Continuous T := continuous_iff_continuousAt.mpr fun v ↦ (hT' v).continuousAt
    have hcont : ContinuousOn (T ∘ V) (Set.Icc 0 s) :=
      hTcont.comp_continuousOn (hVcont.mono (Set.Icc_subset_Icc_right hs.2))
    have hcomp (r : ℝ) (hr : r ∈ Set.Ioo 0 s) : HasDerivAt (T ∘ V) 1 r := by
      have hrH : r ∈ Set.Ioo 0 H := ⟨hr.1, hr.2.trans_le hs.2⟩
      have hVr := hVnonneg r (Set.Ioo_subset_Icc_self hrH)
      have hden : 0 < μ * (Rₘ + α * c * V r / A) := by positivity
      have hslope : 2 * a * V r + b = μ * (Rₘ + α * c * V r / A) / (A * ΔP) := by
        dsimp only [a, b]
        field_simp [hA.ne', hP.ne']
        ring
      have hcancel : (2 * a * V r + b) * (A * ΔP / (μ * (Rₘ + α * c * V r / A))) = 1 := by
        rw [hslope, div_mul_div_comm, mul_comm (A * ΔP), div_self]
        exact mul_ne_zero hden.ne' (mul_ne_zero hA.ne' hP.ne')
      simpa only [hcancel] using (hT' (V r)).comp r (hV' r hrH)
    obtain ⟨_, _, heq⟩ := exists_hasDerivAt_eq_slope (T ∘ V) (fun _ ↦ 1) hs₀ hcont hcomp
    have hslope : (1 : ℝ) = T (V s) / s := by
      simpa only [Function.comp_apply, hstart, sub_zero] using heq
    simpa only [one_mul] using ((eq_div_iff hs₀.ne').mp hslope).symm
  · intro t ht v
    have hroot : 0 ≤ volume t ∧ T (volume t) = t := by
      dsimp only [volume]
      by_cases hzero : α * c = 0
      · have haz : a = 0 := by simp [a, hzero]
        rw [ite_eq_left hzero]
        refine ⟨div_nonneg ht hb.le, ?_⟩
        simp only [T, haz, zero_mul, zero_add, mul_div_cancel₀ _ hb.ne']
      · rw [ite_eq_right hzero]
        have hac : 0 < α * c := lt_of_le_of_ne (mul_nonneg hα hc) (Ne.symm hzero)
        have ha' : 0 < a := div_pos (mul_pos hμ hac) (by positivity)
        let D := b ^ 2 + 4 * a * t
        have hbD : b ^ 2 ≤ D := le_add_of_nonneg_right (by positivity)
        have hD : 0 ≤ D := (sq_nonneg b).trans hbD
        have hd : discrim a b (-t) = Real.sqrt D * Real.sqrt D := by
          rw [Real.mul_self_sqrt hD]
          simp only [discrim, mul_neg, sub_neg_eq_add, D]
        refine ⟨div_nonneg (sub_nonneg.mpr (Real.le_sqrt_of_sq_le hbD)) (by positivity), ?_⟩
        let w := (Real.sqrt D - b) / (2 * a)
        have hw : a * (w * w) + b * w + -t = 0 :=
          (quadratic_eq_zero_iff ha'.ne' hd w).mpr (Or.inl (by rw [← sub_eq_neg_add]))
        change a * w ^ 2 + b * w = t
        exact sub_eq_zero.mp (by simpa only [pow_two, sub_eq_add_neg] using hw)
    constructor
    · rintro ⟨hv, hvT⟩
      exact hmono.injOn hv hroot.1 (hvT.trans hroot.2.symm)
    · rintro rfl
      exact hroot

end Domains.Physics.FluidMechanics
