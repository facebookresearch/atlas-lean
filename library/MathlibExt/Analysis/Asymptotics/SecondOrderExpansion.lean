/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Second-order expansions of real functions

A real function `f` has the second-order expansion `f x = a + (x - x₀) b + O((x - x₀)²)` at `x₀`
when `(fun x => f x - a - (x - x₀) * b) =O[𝓝 x₀] fun x => (x - x₀) ^ 2`. This file shows that such
expansions are preserved by products, inverses, powers and finite sums, with the coefficients
given by the rules of differentiation. No differentiability is assumed, and the expansions of a
rational function of finitely many expanded functions follow without computing a second
derivative. Such an expansion gives `f x₀ = a` and the derivative `b` of `f` at `x₀`.

## Main results

* `Asymptotics.hasDerivAt_of_isBigO_sub_sub_sq`: an expansion gives the value and the derivative
  at `x₀`.
* `Asymptotics.isBigO_mul_sub_sub_sq`: the product `f g` has the expansion
  `a c + (x - x₀) (a d + b c) + O((x - x₀)²)`.
* `Asymptotics.isBigO_inv_sub_sub_sq`: for `a ≠ 0`, the inverse `f⁻¹` has the expansion
  `a⁻¹ + (x - x₀) (-b / a²) + O((x - x₀)²)`.
* `Asymptotics.isBigO_pow_sub_sub_sq`: the power `f ^ k` has the expansion
  `a ^ k + (x - x₀) (k a ^ (k - 1) b) + O((x - x₀)²)`.
-/

@[expose] public section

open Filter Topology

namespace Asymptotics

variable {x₀ : ℝ}

-- `(x - x₀)²` is `O(x - x₀)` at `x₀`.
private theorem sq_isBigO_sub : (fun x => (x - x₀) ^ 2) =O[𝓝 x₀] fun x => x - x₀ := by
  have := (isLittleO_pow_sub_sub (E' := ℝ) x₀ one_lt_two).isBigO
  simpa [Real.norm_eq_abs, sq_abs] using this

-- `x - x₀` is bounded near `x₀`.
private theorem sub_isBigO_one : (fun x => x - x₀) =O[𝓝 x₀] fun _ => (1 : ℝ) := by
  have h : Tendsto (fun x : ℝ => x - x₀) (𝓝 x₀) (𝓝 (x₀ - x₀)) :=
    tendsto_id.sub tendsto_const_nhds
  exact h.isBigO_one ℝ

-- A function with a second-order expansion differs from its value by `O(x - x₀)`.
private theorem sub_isBigO_of_sq {f : ℝ → ℝ} {a b : ℝ}
    (hf : (fun x => f x - a - (x - x₀) * b) =O[𝓝 x₀] fun x => (x - x₀) ^ 2) :
    (fun x => f x - a) =O[𝓝 x₀] fun x => x - x₀ := by
  have h2 : (fun x => (x - x₀) * b) =O[𝓝 x₀] fun x => x - x₀ :=
    ((isBigO_refl (fun x => x - x₀) _).const_mul_left b).congr_left fun x => mul_comm _ _
  exact ((hf.trans sq_isBigO_sub).add h2).congr_left fun x => by ring

-- A function with a second-order expansion at `x₀` tends to its value there.
private theorem tendsto_of_sq {f : ℝ → ℝ} {a b : ℝ}
    (hf : (fun x => f x - a - (x - x₀) * b) =O[𝓝 x₀] fun x => (x - x₀) ^ 2) :
    Tendsto f (𝓝 x₀) (𝓝 a) := by
  have h0 : Tendsto (fun x : ℝ => x - x₀) (𝓝 x₀) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 x₀)).sub (tendsto_const_nhds (x := x₀))
  have h1 := (sub_isBigO_of_sq hf).trans_tendsto h0
  have h2 := h1.add (tendsto_const_nhds (x := a))
  simpa using h2

/-- **A second-order expansion gives the derivative.** Let $f : \mathbb{R} \to \mathbb{R}$ and
$a, b, x_0 \in \mathbb{R}$. If $f(x) = a + (x - x_0) b + O((x - x_0)^2)$ as $x \to x_0$, then
$f(x_0) = a$ and $f$ has derivative $b$ at $x_0$.

Source: derived here. -/
theorem hasDerivAt_of_isBigO_sub_sub_sq {f : ℝ → ℝ} {a b : ℝ}
    (hf : (fun x => f x - a - (x - x₀) * b) =O[𝓝 x₀] fun x => (x - x₀) ^ 2) :
    f x₀ = a ∧ HasDerivAt f b x₀ := by
  have ha : f x₀ = a := by
    obtain ⟨C, hC⟩ := hf.bound
    have h := hC.self_of_nhds
    simp only [sub_self, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, norm_zero, mul_zero, norm_le_zero_iff] at h
    linarith
  refine ⟨ha, HasDerivAt.of_isLittleO ?_⟩
  have h2 := hf.trans_isLittleO
    (by simpa [Real.norm_eq_abs, sq_abs] using isLittleO_pow_sub_sub (E' := ℝ) x₀ one_lt_two)
  rw [ha]
  simpa [smul_eq_mul, mul_comm] using h2

/-- **Second-order expansion of a product.** If $f(x) = a + (x - x_0) b + O((x - x_0)^2)$ and
$g(x) = c + (x - x_0) d + O((x - x_0)^2)$ as $x \to x_0$, then
$f(x) g(x) = a c + (x - x_0) (a d + b c) + O((x - x_0)^2)$.

Source: derived here. -/
theorem isBigO_mul_sub_sub_sq {f g : ℝ → ℝ} {a b c d : ℝ}
    (hf : (fun x => f x - a - (x - x₀) * b) =O[𝓝 x₀] fun x => (x - x₀) ^ 2)
    (hg : (fun x => g x - c - (x - x₀) * d) =O[𝓝 x₀] fun x => (x - x₀) ^ 2) :
    (fun x => f x * g x - a * c - (x - x₀) * (a * d + b * c)) =O[𝓝 x₀]
      fun x => (x - x₀) ^ 2 := by
  have hg1 : g =O[𝓝 x₀] fun _ => (1 : ℝ) := (tendsto_of_sq hg).isBigO_one ℝ
  have h1 : (fun x => (f x - a - (x - x₀) * b) * g x) =O[𝓝 x₀] fun x => (x - x₀) ^ 2 := by
    simpa using hf.mul hg1
  have h2 : (fun x => a * (g x - c - (x - x₀) * d)) =O[𝓝 x₀] fun x => (x - x₀) ^ 2 :=
    hg.const_mul_left a
  have h3 : (fun x => b * ((x - x₀) * (g x - c))) =O[𝓝 x₀] fun x => (x - x₀) ^ 2 := by
    have := (isBigO_refl (fun x => x - x₀) (𝓝 x₀)).mul (sub_isBigO_of_sq hg)
    simpa [sq] using this.const_mul_left b
  exact ((h1.add h2).add h3).congr_left fun x => by ring

/-- **Second-order expansion of an inverse.** If $f(x) = a + (x - x_0) b + O((x - x_0)^2)$ as
$x \to x_0$ and $a \ne 0$, then $f(x)^{-1} = a^{-1} + (x - x_0) (-b / a^2) + O((x - x_0)^2)$.

Source: derived here. -/
theorem isBigO_inv_sub_sub_sq {f : ℝ → ℝ} {a b : ℝ}
    (hf : (fun x => f x - a - (x - x₀) * b) =O[𝓝 x₀] fun x => (x - x₀) ^ 2) (ha : a ≠ 0) :
    (fun x => (f x)⁻¹ - a⁻¹ - (x - x₀) * (-b / a ^ 2)) =O[𝓝 x₀] fun x => (x - x₀) ^ 2 := by
  have hft := tendsto_of_sq hf
  -- near `x₀`, `f` does not vanish
  have hne : ∀ᶠ x in 𝓝 x₀, f x ≠ 0 := hft.eventually_ne ha
  -- the factor `(a² f)⁻¹` is bounded near `x₀`
  have hinv : (fun x => (a ^ 2 * f x)⁻¹) =O[𝓝 x₀] fun _ => (1 : ℝ) :=
    ((tendsto_const_nhds.mul hft).inv₀ (by positivity)).isBigO_one ℝ
  have hnum : (fun x => -a * (f x - a - (x - x₀) * b) + b * ((x - x₀) * (f x - a))) =O[𝓝 x₀]
      fun x => (x - x₀) ^ 2 := by
    refine (hf.const_mul_left (-a)).add ?_
    have := (isBigO_refl (fun x => x - x₀) (𝓝 x₀)).mul (sub_isBigO_of_sq hf)
    simpa [sq] using this.const_mul_left b
  have hprod := hnum.mul hinv
  simp only [mul_one] at hprod
  refine hprod.congr' ?_ EventuallyEq.rfl
  filter_upwards [hne] with x hx
  field_simp
  ring

/-- **Second-order expansion of a power.** If $f(x) = a + (x - x_0) b + O((x - x_0)^2)$ as
$x \to x_0$, then $f(x)^k = a^k + (x - x_0) (k a^{k - 1} b) + O((x - x_0)^2)$ for every
$k \in \mathbb{N}$.

Source: derived here. -/
theorem isBigO_pow_sub_sub_sq {f : ℝ → ℝ} {a b : ℝ}
    (hf : (fun x => f x - a - (x - x₀) * b) =O[𝓝 x₀] fun x => (x - x₀) ^ 2) (k : ℕ) :
    (fun x => f x ^ k - a ^ k - (x - x₀) * ((k : ℝ) * a ^ (k - 1) * b)) =O[𝓝 x₀]
      fun x => (x - x₀) ^ 2 := by
  induction k with
  | zero => simpa using isBigO_zero (fun x : ℝ => (x - x₀) ^ 2) (𝓝 x₀)
  | succ k ih =>
    refine (isBigO_mul_sub_sub_sq ih hf).congr_left fun x => ?_
    rcases k with _ | k
    · simp
    · simp only [pow_succ, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      ring

-- A finite sum of expanded functions has the expansion with the summed coefficients.
theorem isBigO_sum_sub_sub_sq {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ι → ℝ}
    (hf : ∀ i ∈ s, (fun x => f i x - a i - (x - x₀) * b i) =O[𝓝 x₀] fun x => (x - x₀) ^ 2) :
    (fun x => ∑ i ∈ s, f i x - ∑ i ∈ s, a i - (x - x₀) * ∑ i ∈ s, b i) =O[𝓝 x₀]
      fun x => (x - x₀) ^ 2 :=
  (IsBigO.fun_sum hf).congr_left fun x => by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]

end Asymptotics
