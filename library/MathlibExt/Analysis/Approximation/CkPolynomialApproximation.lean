/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Polynomial approximation in the finite differentiability norms

Approximate the highest derivative on a closed real interval. Taking polynomial primitives
recovers the lower derivatives; fixing each integration constant at the left endpoint controls
the error there. No smooth extension beyond the interval is required.
-/

public section

open Set Filter Topology Finset

namespace Polynomial

private theorem approx_complex {a b ε : ℝ} {f : ℝ → ℂ} (hf : ContinuousOn f (Icc a b))
    (hε : 0 < ε) : ∃ p : ℂ[X], ∀ x ∈ Icc a b, ‖p.eval (x : ℂ) - f x‖ ≤ ε := by
  obtain ⟨u, hu⟩ := exists_polynomial_near_of_continuousOn a b (fun x => (f x).re)
    (Complex.continuous_re.comp_continuousOn hf) (ε / 2) (half_pos hε)
  obtain ⟨v, hv⟩ := exists_polynomial_near_of_continuousOn a b (fun x => (f x).im)
    (Complex.continuous_im.comp_continuousOn hf) (ε / 2) (half_pos hε)
  refine ⟨u.map Complex.ofRealHom + v.map Complex.ofRealHom * C Complex.I, fun x hx => ?_⟩
  have ev (w : ℝ[X]) : (w.map Complex.ofRealHom).eval (x : ℂ) = Complex.ofReal (w.eval x) :=
    (eval_map _ _).trans (eval₂_at_apply Complex.ofRealHom x)
  rw [eval_add, eval_mul, eval_C, ev u, ev v]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
    Complex.ofReal_im, neg_zero, add_zero, Complex.sub_im, Complex.add_im, Complex.mul_I_im,
    zero_add]
  linarith [hu x hx, hv x hx]

private theorem primitive_at (q : ℂ[X]) (z v : ℂ) :
    ∃ p : ℂ[X], p.derivative = q ∧ p.eval z = v := by
  have h (r : ℂ[X]) : ∃ s : ℂ[X], s.derivative = r := by
    induction r using Polynomial.induction_on' with
    | add p r hp hr =>
      obtain ⟨s, hs⟩ := hp
      obtain ⟨t, ht⟩ := hr
      exact ⟨s + t, by rw [derivative_add, hs, ht]⟩
    | monomial n c =>
      refine ⟨monomial (n + 1) (c / (n + 1)), ?_⟩
      have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      simp [hn]
  obtain ⟨s, hs⟩ := h q
  exact ⟨s + C (v - s.eval z), by simp [hs], by simp⟩

/-- **Simultaneous polynomial approximation with prescribed endpoint derivatives.**
Let $f:[a,b]\to\mathbb C$ be $C^k$, with $k$ a nonnegative integer. For each
$\varepsilon>0$ there is a complex polynomial $p$ such that, for $0\le j\le k$ and $x\in[a,b]$,
$|p^{(j)}(x)-f^{(j)}(x)|\le\varepsilon$. At $a$ the derivatives of all orders below $k$ agree
exactly. Derivatives of $f$ are taken relative to the interval. No assumption $a<b$ is needed:
when $b\le a$ the interval has at most one point, every relative derivative of positive order
vanishes, and the constant polynomial $f(a)$ works.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7, Exercise 11.7.12, p. 191, on a
nondegenerate interval $a<b$, which is the special case; exact agreement at the endpoint for
orders below $k$ is derived here. -/
theorem exists_polynomial_approx_derivatives_anchored (k : ℕ) {a b : ℝ}
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ k f (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ[X], (∀ j ≤ k, ∀ x ∈ Icc a b,
      ‖(derivative^[j] p).eval (x : ℂ) - iteratedDerivWithin j f (Icc a b) x‖ ≤ ε) ∧
      ∀ j < k, (derivative^[j] p).eval (a : ℂ) = iteratedDerivWithin j f (Icc a b) a := by
  rcases lt_or_ge a b with hab | hba
  swap
  · -- Degenerate interval: `Icc a b ⊆ {a}` has no accumulation point, so every relative
    -- derivative of positive order vanishes and the constant polynomial `f a` works.
    have hsub : Icc a b ⊆ {a} := fun x hx => le_antisymm (hx.2.trans hba) hx.1
    have hacc (x : ℝ) : ¬ AccPt x (𝓟 (Icc a b)) := by
      rw [accPt_iff_nhds]
      intro h
      by_cases hxa : x = a
      · obtain ⟨y, hy, hyx⟩ := h univ univ_mem
        exact hyx ((hsub hy.2).trans hxa.symm)
      · obtain ⟨y, hy, hyx⟩ := h {a}ᶜ (isOpen_compl_singleton.mem_nhds hxa)
        exact hy.1 (hsub hy.2)
    have hz (j : ℕ) (x : ℝ) : iteratedDerivWithin (j + 1) f (Icc a b) x = 0 := by
      rw [iteratedDerivWithin_succ]
      exact derivWithin_zero_of_not_accPt (hacc x)
    have hd (j : ℕ) : derivative^[j + 1] (C (f a)) = 0 := by
      rw [Function.iterate_succ_apply, derivative_C, iterate_derivative_zero]
    refine ⟨C (f a), fun j _ x hx => ?_, fun j _ => ?_⟩
    · obtain rfl : x = a := hsub hx
      cases j with
      | zero => simp [hε.le]
      | succ j => simp [hd, hz, hε.le]
    · cases j with
      | zero => simp
      | succ j => simp [hd, hz]
  induction k generalizing f ε with
  | zero =>
    obtain ⟨p, hp⟩ := approx_complex hf.continuousOn hε
    exact ⟨p, fun j hj => by obtain rfl := Nat.eq_zero_of_le_zero hj; simpa using hp,
      fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ k ih =>
    have hu := uniqueDiffOn_Icc hab
    have hf' : ContDiffOn ℝ (k + 1 : ℕ) f (Icc a b) := hf
    have hd : DifferentiableOn ℝ f (Icc a b) := hf'.differentiableOn (by simp)
    have hg : ContDiffOn ℝ k (derivWithin f (Icc a b)) (Icc a b) :=
      hf'.derivWithin hu (by simp)
    let δ := ε / (1 + (b - a))
    have hden : 0 < 1 + (b - a) := by linarith
    have hδ : 0 < δ := div_pos hε hden
    have hscale : δ * (1 + (b - a)) = ε := div_mul_cancel₀ _ hden.ne'
    have hδle : δ ≤ ε := by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hab.le)]
    obtain ⟨q, hq, hqa⟩ := ih hg hδ
    obtain ⟨p, hp, hpa⟩ := primitive_at q a (f a)
    have hdiff (x : ℝ) (hx : x ∈ Icc a b) :
        HasDerivWithinAt (fun t : ℝ => p.eval (t : ℂ) - f t)
          (q.eval (x : ℂ) - derivWithin f (Icc a b) x) (Icc a b) x := by
      simpa only [hp] using (p.hasDerivAt (x : ℂ)).comp_ofReal.hasDerivWithinAt.fun_sub
        ((hd x hx).hasDerivWithinAt)
    have hbound (x : ℝ) (hx : x ∈ Icc a b) : ‖q.eval (x : ℂ) - derivWithin f (Icc a b) x‖ ≤ δ := by
      simpa only [Function.iterate_zero_apply, iteratedDerivWithin_zero] using
        hq 0 (Nat.zero_le _) x hx
    refine ⟨p, ?_, ?_⟩
    · intro j hj x hx
      cases j with
      | zero =>
        have he := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbound
          (left_mem_Icc.mpr hab.le) hx
        simp only [hpa, sub_self, sub_zero, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hx.1)] at he
        simp only [Function.iterate_zero_apply, iteratedDerivWithin_zero]
        exact he.trans ((mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 a) hδ.le).trans
          (by linarith [hscale] : δ * (b - a) ≤ ε))
      | succ j =>
        rw [Function.iterate_succ_apply, hp, iteratedDerivWithin_succ']
        exact (hq j (by omega) x hx).trans hδle
    · intro j hj
      cases j with
      | zero => simpa using hpa
      | succ j =>
        rw [Function.iterate_succ_apply, hp, iteratedDerivWithin_succ']
        exact hqa j (by omega)

/-- **Polynomial approximation in the finite-order differentiability norm.**
For a complex-valued $C^k$ function $f$ on $[a,b]$, with $k$ a nonnegative integer and no
assumption $a<b$, there are complex polynomials $p_n$ for which the sum, from $j=0$ to $k$, of
the uniform norms of $p_n^{(j)}-f^{(j)}$ tends to zero. Derivatives at the endpoints are
relative derivatives.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7, Exercise 11.7.12(b), p. 191, on a
nondegenerate interval $a<b$, which is the special case. -/
theorem exists_polynomial_tendsto_Ck_norm (k : ℕ) {a b : ℝ}
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ k f (Icc a b)) : ∃ p : ℕ → ℂ[X],
    Tendsto (fun n => ∑ j ∈ range (k + 1), ⨆ x : Icc a b,
      ‖(derivative^[j] (p n)).eval (x.1 : ℂ) - iteratedDerivWithin j f (Icc a b) x‖)
      atTop (𝓝 0) := by
  have hex (n : ℕ) := exists_polynomial_approx_derivatives_anchored k hf
    (ε := 1 / (n + 1 : ℝ)) (by positivity)
  choose p h _ using hex
  have hlim (j : ℕ) (hj : j ∈ range (k + 1)) : Tendsto (fun n => ⨆ x : Icc a b,
      ‖(derivative^[j] (p n)).eval (x.1 : ℂ) - iteratedDerivWithin j f (Icc a b) x‖)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun n => Real.iSup_nonneg fun _ : Icc a b => norm_nonneg _)
      (fun n => Real.iSup_le (fun x : Icc a b => h n j (Nat.le_of_lt_succ (mem_range.mp hj)) x x.2)
        (by positivity)) tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨p, by simpa only [sum_const_zero] using tendsto_finsetSum (range (k + 1)) hlim⟩

/-- **Polynomial approximation in the first-derivative norm.**
For every complex-valued $C^1$ function $f$ on a real interval $[a,b]$, with no assumption
$a<b$, there is a sequence of complex polynomials $p_n$ such that
$\|p_n-f\|_\infty+\|p_n'-f'\|_\infty\to0$. Both uniform norms are over $[a,b]$, with derivatives
taken relative to this interval.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7, Exercise 11.7.12(a), p. 191, on a
nondegenerate interval $a<b$, which is the special case. -/
theorem exists_polynomial_tendsto_C1_norm {a b : ℝ} {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) : ∃ p : ℕ → ℂ[X],
    Tendsto (fun n => (⨆ x : Icc a b, ‖(p n).eval (x.1 : ℂ) - f x‖) +
      ⨆ x : Icc a b, ‖(p n).derivative.eval (x.1 : ℂ) - derivWithin f (Icc a b) x‖)
      atTop (𝓝 0) := by
  obtain ⟨p, hp⟩ := exists_polynomial_tendsto_Ck_norm 1 hf
  exact ⟨p, by simpa [sum_range_succ, iteratedDerivWithin_one] using hp⟩

end Polynomial
