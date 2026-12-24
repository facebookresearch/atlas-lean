/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.Analysis.SpecialFunctions.ContinuousMultiplicativeFunctionalEqExp
import Mathlib.Tactic.Linarith

/-! # An absolute error threshold for the exponential functional equation -/

public section

open Set
open MathlibExt.Analysis.SpecialFunctions.ContinuousMultiplicativeFunctionalEqExpWanted

namespace ExponentialEquation

/-- **An absolute defect forces an exponential equation or a uniform bound.** Let $G$ be an
additive semigroup, let $K$ be a normed division ring, and let $f:G\to K$. If
$\|f(x+y)-f(x)f(y)\|\le\delta$ for all $x,y$, where $\delta\ge0$, then either
$\|f(x)\|\le(1+\sqrt{1+4\delta})/2$ for all $x$, or $f(x+y)=f(x)f(y)$ for all $x,y$.

Source: proved here. Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf),
v6.3, §5.4, Exercise 5.4.10, p. 213, asks about normalized continuous solutions of the exact
real exponential and logarithmic equations. See also J. A. Baker, *The stability of the cosine
equation*, Proc. Amer. Math. Soc. 80 (1980) (not read; unverified). -/
theorem bounded_or_exact_of_defect {G K : Type*} [AddSemigroup G] [NormedDivisionRing K]
    {f : G → K} {δ : ℝ} (hδ : 0 ≤ δ) (hf : ∀ x y, ‖f (x + y) - f x * f y‖ ≤ δ) :
    (∀ x, ‖f x‖ ≤ (1 + Real.sqrt (1 + 4 * δ)) / 2) ∨ ∀ x y, f (x + y) = f x * f y := by
  by_cases hex : ∀ x y, f (x + y) = f x * f y
  · exact Or.inr hex
  push Not at hex
  obtain ⟨x, y, hxy⟩ := hex
  let d (a b : G) := f (a + b) - f a * f b
  have hd : 0 < ‖d x y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hbound (z : G) : ‖f z‖ ≤ (δ + ‖f x‖ * δ + δ) / ‖d x y‖ := by
    apply (le_div_iff₀ hd).mpr
    have he : d x y * f z = (d x (y + z) + f x * d y z) - d (x + y) z := by
      simp only [d, add_assoc, sub_mul, mul_sub, mul_assoc]; abel
    calc
      ‖f z‖ * ‖d x y‖ = ‖d x y * f z‖ := by rw [norm_mul, mul_comm]
      _ ≤ ‖d x (y + z)‖ + ‖f x‖ * ‖d y z‖ + ‖d (x + y) z‖ := by
        rw [he]; grw [norm_sub_le, norm_add_le, norm_mul]
      _ ≤ _ := by gcongr <;> apply hf
  let S := range fun z => ‖f z‖
  let M := sSup S
  have hb : BddAbove S := by
    refine ⟨(δ + ‖f x‖ * δ + δ) / ‖d x y‖, ?_⟩
    rintro _ ⟨z, rfl⟩; exact hbound z
  have hM (z : G) : ‖f z‖ ≤ M := le_csSup hb ⟨z, rfl⟩
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM x)
  have hs (z : G) : ‖f z‖ ^ 2 ≤ M + δ := by
    have h := norm_sub_norm_le (f z * f z) (f (z + z))
    rw [norm_sub_rev, norm_mul] at h
    linarith [hf z z, hM (z + z), sq (‖f z‖)]
  have hroot : M ≤ Real.sqrt (M + δ) := by
    apply csSup_le (s := S) ⟨_, ⟨x, rfl⟩⟩
    rintro _ ⟨z, rfl⟩; exact Real.le_sqrt_of_sq_le (hs z)
  have hsq : M ^ 2 ≤ M + δ := (Real.le_sqrt hm (add_nonneg hm hδ)).mp hroot
  have hR : 2 * M - 1 ≤ Real.sqrt (1 + 4 * δ) := Real.le_sqrt_of_sq_le (by nlinarith)
  exact Or.inl fun z => (hM z).trans (by linarith)

/-- **Sharp defect threshold at a prescribed exponential value.** Fix $v>1$ and $\delta\ge0$.
Every continuous real function $f$ with $f(1)=v$ and
$|f(x+y)-f(x)f(y)|\le\delta$ everywhere is $x\mapsto\exp((\log v)x)$ if and only if
$\delta<v(v-1)$.

Source: proved here. Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf),
v6.3, §5.4, Exercise 5.4.10, p. 213, asks for uniqueness in the exact exponential equation
with $f(1)=e$ and in its logarithmic counterpart. The sharp positive-error threshold for a
prescribed $v>1$ is derived here. -/
theorem forall_eq_exp_of_normalized_defect_iff {v δ : ℝ} (hv : 1 < v) (hδ : 0 ≤ δ) :
    (∀ f : ℝ → ℝ, Continuous f → f 1 = v → (∀ x y, |f (x + y) - f x * f y| ≤ δ) →
      ∀ x, f x = Real.exp (Real.log v * x)) ↔ δ < v * (v - 1) := by
  constructor
  · intro hall
    by_contra! h
    have hv₀ := (zero_lt_one.trans hv).le
    have he := hall (fun _ => v) continuous_const rfl (fun _ _ => by
      rw [abs_of_nonpos (by nlinarith [mul_nonneg hv₀ (sub_nonneg.mpr hv.le)])]; nlinarith) 0
    simp at he; linarith
  · intro hcut f hc h1 hf
    have hvp : 0 < v := zero_lt_one.trans hv
    rcases bounded_or_exact_of_defect (f := f) hδ (by simpa only [Real.norm_eq_abs] using hf) with
      h | he
    · have hb := h 1
      rw [h1, Real.norm_eq_abs, abs_of_pos hvp] at hb
      have hq : 2 * v - 1 ≤ Real.sqrt (1 + 4 * δ) := by linarith
      have hsq := (Real.le_sqrt (by linarith : 0 ≤ 2 * v - 1) (by positivity)).mp hq
      exfalso; nlinarith
    · obtain ⟨c, h⟩ := exists_eq_exp_mul_of_map_add_eq_mul
        (fun x y => (he x y).symm) hc (fun hh => hvp.ne' (h1 ▸ congrFun hh 1))
      have hce : Real.exp c = v := by simpa [h1] using (h 1).symm
      have hc' : c = Real.log v := by rw [← hce, Real.log_exp]
      simpa [hc'] using h

end ExponentialEquation
