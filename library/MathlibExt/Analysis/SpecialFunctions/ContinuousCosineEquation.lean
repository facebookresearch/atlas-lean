/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Continuous solutions of the real cosine equation -/

public section

open Set MeasureTheory intervalIntegral
open scoped NNReal

namespace Real

private lemma continuous_of_cosine_equation {c : ℝ → ℝ} (hc : ContinuousAt c 0) (h₀ : c 0 = 1)
    (h : ∀ x y, c (x + y) + c (x - y) = 2 * c x * c y) : Continuous c := by
  -- The square of the odd part of a translate is controlled by the value at the origin.
  have hd (x : ℝ) : c (x + x) = 2 * c x ^ 2 - 1 := by
    have he := h x x; rw [sub_self, h₀] at he; linarith
  have hs (x t : ℝ) : (c (x + t) - c x * c t) ^ 2 = (c x ^ 2 - 1) * (c t ^ 2 - 1) := by
    have hp := h (x + t) (x - t)
    rw [show x + t + (x - t) = x + x by ring, show x + t - (x - t) = t + t by ring,
      hd x, hd t] at hp
    have ha : c (x - t) = 2 * c x * c t - c (x + t) := by linarith [h x t]
    rw [ha] at hp; nlinarith
  apply continuous_iff_continuousAt.mpr; intro x
  have hc' : Filter.Tendsto (fun y => c (y - x)) (nhds x) (nhds 1) := by
    have hx : Filter.Tendsto (fun y : ℝ => y - x) (nhds x) (nhds 0) := by
      simpa only [id_eq, sub_self] using (Filter.tendsto_id (x := nhds x)).sub_const x
    simpa only [h₀, Function.comp_def] using hc.tendsto.comp hx
  have hsq := ((hc'.pow 2).sub_const 1).const_mul (c x ^ 2 - 1)
  have hlim : Filter.Tendsto (fun y => c y - c x * c (y - x)) (nhds x) (nhds 0) := by
    apply squeeze_zero_norm' _ (show Filter.Tendsto
      (fun y => √((c x ^ 2 - 1) * (c (y - x) ^ 2 - 1))) (nhds x) (nhds 0) by
        simpa using hsq.sqrt)
    apply Filter.Eventually.of_forall; intro y
    rw [← hs x (y - x), add_sub_cancel, sqrt_sq_eq_abs, Real.norm_eq_abs]
  change Filter.Tendsto c (nhds x) (nhds (c x))
  simpa only [sub_add_cancel, mul_one, zero_add] using hlim.add (hc'.const_mul (c x))

private lemma cosine_system {c : ℝ → ℝ} (hc : Continuous c) (hc₀ : c 0 = 1)
    (h : ∀ x y, c (x + y) + c (x - y) = 2 * c x * c y) :
    ∃ k : ℝ, ∃ v : ℝ → ℝ, v 0 = 0 ∧ ∀ x, HasDerivAt c (v x) x ∧ HasDerivAt v (k * c x) x := by
  let F (t : ℝ) := ∫ x in (0 : ℝ)..t, c x
  have hF (x : ℝ) : HasDerivAt F (c x) x := (hc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have heven (x : ℝ) : c (-x) = c x := by have := h 0 x; simp [hc₀] at this; linarith
  have hprim (x y : ℝ) : F (x + y) - F (x - y) = (2 * F y) * c x := by
    have hi (u v : ℝ) := hc.intervalIntegrable (μ := volume) u v
    calc
      _ = ∫ t in x-y..x+y, c t := integral_interval_sub_left (hi 0 _) (hi 0 _)
      _ = (∫ t in (0 : ℝ)..y, c (x + t)) + ∫ t in (0 : ℝ)..y, c (x - t) := by
        rw [integral_comp_add_left, integral_comp_sub_left, add_zero, sub_zero]
        exact (integral_add_adjacent_intervals (hi (x - y) x) (hi x (x + y))).symm.trans
          (add_comm ..)
      _ = ∫ t in (0 : ℝ)..y, c (x+t) + c (x-t) := by
        symm; apply intervalIntegral.integral_add
        · exact (hc.comp (continuous_const.add continuous_id')).intervalIntegrable _ _
        · exact (hc.comp (continuous_const.sub continuous_id')).intervalIntegrable _ _
      _ = _ := by simp_rw [h]; rw [intervalIntegral.integral_const_mul]; dsimp only [F]; ring
  obtain ⟨b, hb⟩ : ∃ b, F b ≠ 0 := by
    by_contra! hn
    have hh : F = 0 := funext hn
    have ht := (hF 0).deriv
    rw [hh, deriv_zero, Pi.zero_apply, hc₀] at ht; norm_num at ht
  have hrep : c = fun x => (F (x+b) - F (x-b)) / (2 * F b) := by
    funext x; rw [hprim]; field_simp
  have hdiff (x : ℝ) : DifferentiableAt ℝ c x := by
    rw [hrep]; exact (((hF _).comp_add_const x b).sub ((hF _).comp_sub_const x b)).div_const _
      |>.differentiableAt
  have hdiff_id (x y : ℝ) : c (x+y) - c (x-y) = 2 * F y * deriv c x := by
    have hl : HasDerivAt (fun t => F (t+y) - F (t-y)) (c (x+y) - c (x-y)) x :=
      ((hF _).comp_add_const x y).sub ((hF _).comp_sub_const x y)
    have he : (fun t => F (t+y) - F (t-y)) = (fun t => (2 * F y) * c t) := funext fun t => hprim t y
    rw [he] at hl
    exact hl.unique ((hdiff x).hasDerivAt.const_mul _)
  let k := deriv c b / F b
  have hd (x : ℝ) : deriv c x = k * F x := by
    have hx := hdiff_id x b; have hy := hdiff_id b x
    rw [add_comm b x, ← neg_sub x b, heven] at hy
    dsimp [k]; field_simp; linarith
  refine ⟨k, fun t => k * F t, by simp [F], fun x => ⟨?_, (hF x).const_mul _⟩⟩
  exact (hdiff x).hasDerivAt.congr_deriv (hd x)

private lemma system_unique {k : ℝ} {c v g w : ℝ → ℝ}
    (hc : ∀ t, HasDerivAt c (v t) t ∧ HasDerivAt v (k * c t) t)
    (hg : ∀ t, HasDerivAt g (w t) t ∧ HasDerivAt w (k * g t) t)
    (h₀ : c 0 = g 0) (hv₀ : v 0 = w 0) : c = g := by
  let V (_ : ℝ) (p : ℝ × ℝ) := (p.2, k * p.1)
  have hV (t : ℝ) : LipschitzWith (max 1 ‖k‖₊) (V t) := by
    apply LipschitzWith.of_dist_le_mul; intro p q
    simp only [V, Prod.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_max, NNReal.coe_one,
      coe_nnNorm, Real.norm_eq_abs]
    apply max_le
    · calc
        _ = 1 * |p.2 - q.2| := (one_mul _).symm
        _ ≤ _ := mul_le_mul (le_max_left _ _) (le_max_right _ _) (abs_nonneg _)
          (zero_le_one.trans (le_max_left _ _))
    · exact mul_le_mul (le_max_right _ _) (le_max_left _ _) (abs_nonneg _)
        (zero_le_one.trans (le_max_left _ _))
  have he := ODE_solution_unique_univ (v := V) (s := fun _ => univ)
    (fun t => (hV t).lipschitzOnWith)
    (fun t => ⟨(hc t).1.prodMk (hc t).2, mem_univ _⟩)
    (fun t => ⟨(hg t).1.prodMk (hg t).2, mem_univ _⟩) (Prod.ext h₀ hv₀)
  exact funext fun t => congrArg Prod.fst (congrFun he t)

/-- **Classification of real cosine-equation solutions continuous at zero.** A function
$c:\mathbb R\to\mathbb R$ continuous at $0$ satisfies $c(x+y)+c(x-y)=2c(x)c(y)$ for all real
$x,y$ exactly when it is identically zero, is $x\mapsto\cos(rx)$, or is $x\mapsto\cosh(rx)$
for some $r\ge0$.

Source: proved here. -/
theorem continuous_cosine_equation_iff {c : ℝ → ℝ} (hc : ContinuousAt c 0) :
    (∀ x y, c (x + y) + c (x - y) = 2 * c x * c y) ↔
      c = 0 ∨ (∃ r ≥ 0, c = fun x => cos (r * x)) ∨ ∃ r ≥ 0, c = fun x => cosh (r * x) := by
  constructor
  · intro h
    by_cases hz : c = 0
    · exact Or.inl hz
    have h₀ : c 0 = 1 := by
      obtain ⟨x, hx⟩ : ∃ x, c x ≠ 0 := by contrapose! hz; exact funext hz
      have hh := h x 0; simp only [add_zero, sub_zero] at hh
      have hh' : c x * (c 0 - 1) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh').resolve_left hx)
    obtain ⟨k, v, hv₀, hsys⟩ := cosine_system (continuous_of_cosine_equation hc h₀ h) h₀ h
    by_cases hk : 0 ≤ k
    · let r := sqrt k
      have hr : r ^ 2 = k := sq_sqrt hk
      refine Or.inr (Or.inr ⟨r, sqrt_nonneg _, system_unique hsys (w := fun t => r * sinh (r*t))
        (fun t => ⟨?_, ?_⟩) (by simpa using h₀) (by simpa using hv₀)⟩)
      · exact ((hasDerivAt_cosh (r*t)).comp t ((hasDerivAt_id' t).const_mul r)).congr_deriv
          (by ring)
      · have hd := (hasDerivAt_sinh (r * t)).comp t ((hasDerivAt_id' t).const_mul r)
        apply (hd.const_mul r).congr_deriv
        rw [← hr]; ring
    · let r := sqrt (-k)
      have hr : r ^ 2 = -k := sq_sqrt (by linarith)
      refine Or.inr (Or.inl ⟨r, sqrt_nonneg _, system_unique hsys (w := fun t => -r * sin (r*t))
        (fun t => ⟨?_, ?_⟩) (by simpa using h₀) (by simpa using hv₀)⟩)
      · exact ((hasDerivAt_cos (r*t)).comp t ((hasDerivAt_id' t).const_mul r)).congr_deriv (by ring)
      · have hd := (hasDerivAt_sin (r * t)).comp t ((hasDerivAt_id' t).const_mul r)
        apply (hd.const_mul (-r)).congr_deriv
        linear_combination -(cos (r * t)) * hr
  · rintro (rfl | ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩) <;> intro x y
    · simp
    · dsimp only; rw [mul_add, mul_sub, cos_add, cos_sub]; ring
    · dsimp only; rw [mul_add, mul_sub, cosh_add, cosh_sub]; ring

end Real
