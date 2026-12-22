/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Domains.Biology.Ecology.FisherReproductiveValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fisher's theorem on total reproductive value

This module proves `totalReproductiveValue_eq`: for a continuous life table and a continuous
solution `n(x, t)` of the McKendrick–von Foerster equation in characteristic form with the birth
condition, the total reproductive value `∫_0^ω n(x, t) v(x) dx` equals
`e^{rt} ∫_0^ω n(x, 0) v(x) dx` for every `t ≥ 0`.

The proof follows characteristics: `n(x, t) / l(x)` is constant along the lines `x - t = c`, so
`n(x, t) = M(x - t) l(x)` for one continuous profile `M`. Writing `φ(c) = M(c) e^{rc}` with
primitive `Φ`, the quantity `e^{-rt} V(t)` becomes `∫_0^ω φ(x - t) W(x) dx`, where
`W(x) = ∫_x^ω e^{-ry} l(y) b(y) dy`. Integration by parts turns it into
`∫_0^ω Φ(x - t) e^{-rx} l(x) b(x) dx - Φ(-t)`, and Fubini's theorem on the rectangle
`[0, ω] × [-t, 0]` combined with the birth condition shows that this does not depend on `t`.

## References

* R. A. Fisher, *The Genetical Theory of Natural Selection*, Clarendon Press, Oxford (1930),
  chapter II, section "Reproductive value", pp. 27–30.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.FisherReproductiveValueWanted

open MeasureTheory Set Real
open Domains.Biology.Ecology.FisherReproductiveValue (IsLifeTable reproductiveValue)
open Domains.Biology.Ecology.FisherReproductiveValue (reproductiveValue_eq_intervalIntegral
  reproductiveValue_zero_and_hasDerivAt)

section Helpers

/-- A right derivative of `u ↦ φ (a + u)` at `0` is a right derivative of `φ` at `a`. -/
private lemma hasDerivWithinAt_Ici_of_shift {φ : ℝ → ℝ} {D a : ℝ}
    (h : HasDerivWithinAt (fun u => φ (a + u)) D (Ici 0) 0) :
    HasDerivWithinAt φ D (Ici a) a := by
  have h2 : HasDerivWithinAt (fun s => s - a) 1 (Ici a) a :=
    (hasDerivWithinAt_id a _).sub_const a
  have h3 := h.comp_of_eq a h2 (fun s (hs : a ≤ s) => sub_nonneg.mpr hs) (sub_self a).symm
  simpa [Function.comp_def] using h3

/-- Along a characteristic, `n / l` is constant. -/
private lemma char_quotient_const {l μ b : ℝ → ℝ} {ω r : ℝ} (h : IsLifeTable l μ b ω r)
    (n : ℝ → ℝ → ℝ) (hn : ContinuousOn (fun p : ℝ × ℝ => n p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (hchar : ∀ x t, 0 ≤ x → 0 ≤ t →
      HasDerivWithinAt (fun s => n (x + s) (t + s)) (-(μ x * n x t)) (Ici 0) 0)
    {x t s : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    n (x + s) (t + s) / l (x + s) = n x t / l x := by
  have hl : ContinuousOn l (Ici 0) := fun y hy => (h.hasDerivWithinAt_l y hy).continuousWithinAt
  have hcont : ContinuousOn (fun u => n (x + u) (t + u) / l (x + u)) (Icc 0 s) := by
    refine ContinuousOn.div ?_ ?_ fun u hu => (h.l_pos _ (add_nonneg hx hu.1)).ne'
    · exact hn.comp ((continuous_const.add continuous_id).prodMk
        (continuous_const.add continuous_id)).continuousOn
        fun u hu => ⟨add_nonneg hx hu.1, add_nonneg ht hu.1⟩
    · exact hl.comp (continuous_const.add continuous_id).continuousOn fun u hu => add_nonneg hx hu.1
  have hderiv : ∀ u ∈ Ico 0 s,
      HasDerivWithinAt (fun u => n (x + u) (t + u) / l (x + u)) 0 (Ici u) u := by
    intro u hu
    have hxu : 0 ≤ x + u := add_nonneg hx hu.1
    have hN := hchar (x + u) (t + u) hxu (add_nonneg ht hu.1)
    simp only [add_assoc] at hN
    have hN' : HasDerivWithinAt (fun v => n (x + v) (t + v))
        (-(μ (x + u) * n (x + u) (t + u))) (Ici u) u :=
      hasDerivWithinAt_Ici_of_shift (φ := fun v => n (x + v) (t + v)) hN
    have hL : HasDerivWithinAt (fun v => l (x + v)) (-(μ (x + u) * l (x + u)) * 1) (Ici u) u :=
      (h.hasDerivWithinAt_l (x + u) hxu).comp u ((hasDerivWithinAt_id u _).const_add x)
        fun v hv => by
          simp only [mem_Ici] at hv ⊢
          linarith
    convert hN'.fun_div hL (h.l_pos _ hxu).ne' using 1
    ring
  have key := constant_of_has_deriv_right_zero hcont hderiv s ⟨hs, le_rfl⟩
  simp only [add_zero] at key
  exact key

/-- Every solution has the form `n x t = M (x - t) * l x` for an explicit profile `M`. -/
private lemma eq_profile_mul {l μ b : ℝ → ℝ} {ω r : ℝ} (h : IsLifeTable l μ b ω r)
    (n : ℝ → ℝ → ℝ) (hn : ContinuousOn (fun p : ℝ × ℝ => n p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (hchar : ∀ x t, 0 ≤ x → 0 ≤ t →
      HasDerivWithinAt (fun s => n (x + s) (t + s)) (-(μ x * n x t)) (Ici 0) 0)
    {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    n x t = (if x - t ≤ 0 then n 0 (-(x - t)) else n (x - t) 0 / l (x - t)) * l x := by
  have hlx : l x ≠ 0 := (h.l_pos x hx).ne'
  by_cases hxt : x - t ≤ 0
  · simp only [hxt, ↓reduceIte]
    have key := char_quotient_const h n hn hchar (x := 0) (t := t - x) (s := x) le_rfl
      (by linarith) hx
    simp only [zero_add, sub_add_cancel, h.l_zero, div_one] at key
    rw [neg_sub, ← key, div_mul_cancel₀ _ hlx]
  · simp only [hxt, ↓reduceIte]
    have key := char_quotient_const h n hn hchar (x := x - t) (t := 0) (s := t) (by linarith)
      le_rfl ht
    simp only [sub_add_cancel, zero_add] at key
    rw [← key, div_mul_cancel₀ _ hlx]

/-- The profile of a solution along characteristics is continuous. -/
private lemma continuous_profile {l μ b : ℝ → ℝ} {ω r : ℝ} (h : IsLifeTable l μ b ω r)
    (n : ℝ → ℝ → ℝ) (hn : ContinuousOn (fun p : ℝ × ℝ => n p.1 p.2) (Ici 0 ×ˢ Ici 0)) :
    Continuous fun c : ℝ => if c ≤ 0 then n 0 (-c) else n c 0 / l c := by
  have hl : ContinuousOn l (Ici 0) := fun y hy => (h.hasDerivWithinAt_l y hy).continuousWithinAt
  refine continuous_if_le (f := fun c => c) (g := fun _ => 0) continuous_id continuous_const
    ?_ ?_ ?_
  · exact hn.comp (continuous_const.prodMk continuous_neg).continuousOn
      fun c hc => ⟨le_rfl, neg_nonneg.mpr hc⟩
  · refine ContinuousOn.div ?_ (hl.mono fun c hc => hc) fun c hc => (h.l_pos c hc).ne'
    exact hn.comp (continuous_id.prodMk continuous_const).continuousOn fun c hc => ⟨hc, le_rfl⟩
  · intro c (hc : c = 0)
    subst hc
    rw [neg_zero, h.l_zero, div_one]

/-- Fubini's theorem for interval integrals of a continuous function on a rectangle. -/
private lemma intervalIntegral_swap {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  apply integral_integral_swap
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

end Helpers

/-- **Fisher's theorem on total reproductive value** (Fisher 1930, ch. II). Under the continuous
life-table assumptions `IsLifeTable l μ b ω r`, let `n(x, t)` be continuous on `[0, ∞) × [0, ∞)`,
solve `∂_t n + ∂_x n = -μ n` in characteristic form, and satisfy the birth condition
`n(0, t) = ∫_0^ω b(x) n(x, t) dx`. Then for every `t ≥ 0`,
`∫_0^ω n(x, t) v(x) dx = e^{rt} ∫_0^ω n(x, 0) v(x) dx` for every such solution `n` (note that
continuity and the birth condition at `t = 0` require `n(0, 0) = ∫_0^ω b(x) n(x, 0) dx`).

Source: Fisher (1930), ch. II, "Reproductive value", pp. 27–30. -/
public theorem totalReproductiveValue_eq {l μ b : ℝ → ℝ} {ω r : ℝ}
    (h : IsLifeTable l μ b ω r) (n : ℝ → ℝ → ℝ)
    (hn : ContinuousOn (fun p : ℝ × ℝ => n p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (hchar : ∀ x t, 0 ≤ x → 0 ≤ t →
      HasDerivWithinAt (fun s => n (x + s) (t + s)) (-(μ x * n x t)) (Ici 0) 0)
    (hbirth : ∀ t, 0 ≤ t → n 0 t = ∫ x in Icc 0 ω, b x * n x t) (t : ℝ) (ht : 0 ≤ t) :
    ∫ x in Icc 0 ω, n x t * reproductiveValue l b r x =
      exp (r * t) * ∫ x in Icc 0 ω, n x 0 * reproductiveValue l b r x := by
  have hω : 0 ≤ ω := h.pos_omega.le
  have hl : ContinuousOn l (Ici 0) := fun y hy => (h.hasDerivWithinAt_l y hy).continuousWithinAt
  -- the profile along characteristics
  obtain ⟨M, hM⟩ : ∃ M : ℝ → ℝ, M = fun c => if c ≤ 0 then n 0 (-c) else n c 0 / l c :=
    ⟨_, rfl⟩
  have hMc : Continuous M := by
    rw [hM]
    exact continuous_profile h n hn
  have hMneg : ∀ c, c ≤ 0 → M c = n 0 (-c) := fun c hc => by
    simp only [hM, hc, ↓reduceIte]
  have hrep : ∀ x s, 0 ≤ x → 0 ≤ s → n x s = M (x - s) * l x := fun x s hx hs => by
    rw [hM]
    exact eq_profile_mul h n hn hchar hx hs
  -- the discounted net maternity function, extended continuously to negative ages
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun y => exp (-(r * y)) * l (max y 0) * b (max y 0) :=
    ⟨_, rfl⟩
  have hgc : Continuous g := by
    rw [hg]
    have h1 : Continuous fun y : ℝ => l (max y 0) :=
      hl.comp_continuous (continuous_id.max continuous_const) fun y => le_max_right y 0
    have h2 : Continuous fun y : ℝ => b (max y 0) :=
      h.continuousOn_b.comp_continuous (continuous_id.max continuous_const)
        fun y => le_max_right y 0
    exact ((by fun_prop : Continuous fun y : ℝ => exp (-(r * y))).mul h1).mul h2
  have hgeq : ∀ y, 0 ≤ y → g y = exp (-(r * y)) * l y * b y := fun y hy => by
    simp only [hg, max_eq_left hy]
  -- the tail `W x = ∫_x^ω g`
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ, W = fun x => ∫ y in x..ω, g y := ⟨_, rfl⟩
  have hv : ∀ x ∈ Icc 0 ω, reproductiveValue l b r x = exp (r * x) / l x * W x := by
    intro x hx
    rw [reproductiveValue_eq_intervalIntegral hx.2 h.b_eq_zero]
    simp only [hW]
    congr 1
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hx.2] at hy
    exact (hgeq y (hx.1.trans hy.1)).symm
  have hW0 : W 0 = 1 := by
    have h1 := (reproductiveValue_zero_and_hasDerivAt h).1
    rw [hv 0 ⟨le_rfl, hω⟩, mul_zero, exp_zero, h.l_zero, div_one, one_mul] at h1
    exact h1
  have hWω : W ω = 0 := by simp only [hW, intervalIntegral.integral_same]
  have hWd : ∀ x, HasDerivAt W (-g x) x := fun x => by
    rw [hW]
    exact intervalIntegral.integral_hasDerivAt_left (hgc.intervalIntegrable _ _)
      (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt
  -- the discounted profile and its primitive
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun c => M c * exp (r * c) := ⟨_, rfl⟩
  have hφc : Continuous φ := by
    rw [hφ]
    exact hMc.mul (by fun_prop)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ, Φ = fun s => ∫ c in 0..s, φ c := ⟨_, rfl⟩
  have hΦd : ∀ s, HasDerivAt Φ (φ s) s := fun s => by
    rw [hΦ]
    exact (hφc.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun s => (hΦd s).continuousAt
  -- the total reproductive value in characteristic coordinates
  have hV : ∀ s, 0 ≤ s → ∫ x in Icc 0 ω, n x s * reproductiveValue l b r x =
      exp (r * s) * ∫ x in 0..ω, φ (x - s) * W x := by
    intro s hs
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hω,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hω] at hx
    have hlx := (h.l_pos x hx.1).ne'
    simp only [hrep x s hx.1 hs, hv x hx, hφ, mul_sub, exp_sub]
    field_simp
  -- integration by parts
  have hIBP : ∀ s, ∫ x in 0..ω, φ (x - s) * W x = (∫ x in 0..ω, Φ (x - s) * g x) - Φ (-s) := by
    intro s
    have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun x => Φ (x - s)) (u' := fun x => φ (x - s)) (v := W) (v' := fun x => -g x)
      (a := 0) (b := ω)
      (fun x _ => (hΦd (x - s)).comp_sub_const x s) (fun x _ => hWd x)
      ((hφc.comp (continuous_sub_right s)).intervalIntegrable _ _)
      (hgc.neg.intervalIntegrable _ _)
    simp only [hW0, hWω, zero_sub, mul_zero, mul_one, mul_neg,
      intervalIntegral.integral_neg] at key
    linarith
  -- Fubini on the rectangle and the birth condition
  have hK : ∀ s, 0 ≤ s →
      (∫ x in 0..ω, Φ (x - s) * g x) - Φ (-s) =
        (∫ x in 0..ω, Φ (x - 0) * g x) - Φ (-0) := by
    intro s hs
    have hA : ∀ x, Φ x - Φ (x - s) = ∫ c in -s..0, φ (c + x) := by
      intro x
      rw [intervalIntegral.integral_comp_add_right (f := φ), neg_add_eq_sub, zero_add, hΦ]
      exact intervalIntegral.integral_interval_sub_left (hφc.intervalIntegrable _ _)
        (hφc.intervalIntegrable _ _)
    have hB : Φ (-s) = -∫ c in -s..0, φ c := by
      simp only [hΦ]
      exact intervalIntegral.integral_symm _ _
    have hC : ∫ x in 0..ω, (Φ x - Φ (x - s)) * g x = ∫ c in -s..0, φ c := by
      have hin : ∀ x, (Φ x - Φ (x - s)) * g x = ∫ c in -s..0, g x * φ (c + x) := fun x => by
        rw [hA, mul_comm, intervalIntegral.integral_const_mul]
      simp_rw [hin]
      refine (intervalIntegral_swap (F := fun x c => g x * φ (c + x))
        ((hgc.comp continuous_fst).mul (hφc.comp (continuous_snd.add continuous_fst))) hω
        (by linarith)).trans ?_
      refine intervalIntegral.integral_congr fun c hc => ?_
      rw [uIcc_of_le (by linarith : -s ≤ 0)] at hc
      have hcn : 0 ≤ -c := neg_nonneg.mpr hc.2
      calc ∫ x in 0..ω, g x * φ (c + x) = ∫ x in 0..ω, exp (r * c) * (b x * n x (-c)) := by
            refine intervalIntegral.integral_congr fun x hx => ?_
            rw [uIcc_of_le hω] at hx
            simp only [hgeq x hx.1, hφ, hrep x (-c) hx.1 hcn, sub_neg_eq_add, add_comm x c,
              mul_add, exp_add, exp_neg]
            field_simp
        _ = exp (r * c) * ∫ x in 0..ω, b x * n x (-c) := intervalIntegral.integral_const_mul _ _
        _ = φ c := by
            have hb := hbirth (-c) hcn
            rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hω] at hb
            rw [← hb]
            simp only [hφ, hMneg c hc.2]
            ring
    have hsub : (∫ x in 0..ω, Φ x * g x) - ∫ x in 0..ω, Φ (x - s) * g x =
        ∫ x in 0..ω, (Φ x - Φ (x - s)) * g x := by
      rw [← intervalIntegral.integral_sub (f := fun x => Φ x * g x)
        (g := fun x => Φ (x - s) * g x) ((hΦc.mul hgc).intervalIntegrable _ _)
        (((hΦc.comp (continuous_sub_right s)).mul hgc).intervalIntegrable _ _)]
      simp only [sub_mul]
    have hΦ0 : Φ 0 = 0 := by simp only [hΦ, intervalIntegral.integral_same]
    simp only [sub_zero, neg_zero, hΦ0]
    linarith
  rw [hV t ht, hV 0 le_rfl, hIBP t, hIBP 0, hK t ht, mul_zero, exp_zero, one_mul]

end WantedExt.Biology.Ecology.FisherReproductiveValueWanted
