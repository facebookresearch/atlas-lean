/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# The polygamma values at `1`

For `Re s > 0` and `n ≥ 1`, `ψ^{(n)}(s) = (-1)^{n+1} n! ∑_{j ≥ 0} (j + s)^{-(n+1)}`
(`Complex.iteratedDeriv_digamma`), so `ψ^{(n)}(1) = (-1)^{n+1} n! ζ(n + 1)`
(`Complex.iteratedDeriv_digamma_one`); Mathlib's `Complex.digamma_one` is `ψ(1) = -γ`.

## Proof

On a half-plane `Re s > δ` (`0 < δ < 1`), the termwise derivatives of
`S(s) = ∑_j (1/(j + 1) - 1/(j + s))` and of `T_n(s) = (-1)^{n+1} n! ∑_j (j + s)^{-(n+1)}`
(`n ≥ 1`) are bounded on the half-plane by summable sequences (`δ^{-2} (j + 1)^{-2}`, resp. a
constant multiple of `δ^{-(n+2)} (j + 1)^{-(n+2)}`), and each series converges at one point of
the half-plane, so termwise differentiation gives `S' = T_1` and `T_n' = T_{n+1}`
(`hasDerivAt_tsum_of_isPreconnected`). `ψ + γ` and `S` are analytic on the half-plane and agree
on `Re s > 1` (`Complex.hasSum_digamma_series`), so they agree on it (the identity theorem);
hence `ψ^{(n)} = T_n` there.
-/

@[expose] public section

namespace Complex

open Set Filter
open scoped Topology Nat

namespace PolygammaOne

-- The half-plane `Re s > δ`.
private def D (δ : ℝ) : Set ℂ := {s : ℂ | δ < s.re}

private theorem isOpen_D (δ : ℝ) : IsOpen (D δ) := isOpen_Ioi.preimage continuous_re

private theorem isPreconnected_D (δ : ℝ) : IsPreconnected (D δ) :=
  (convex_halfSpace_gt (LinearMap.isLinearMap_of_compatibleSMul ℝ reLm) δ).isPreconnected

private theorem re_add_le {δ : ℝ} {s : ℂ} (hs : s ∈ D δ) (j : ℕ) :
    (j : ℝ) + δ ≤ ‖(j : ℂ) + s‖ := by
  have h : ((j : ℂ) + s).re = j + s.re := by simp
  have hs' : δ < s.re := hs
  exact le_trans (by rw [h]; linarith) ((le_abs_self _).trans (abs_re_le_norm _))

private theorem add_ne_zero' {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : s ∈ D δ) (j : ℕ) :
    (j : ℂ) + s ≠ 0 := by
  intro h
  have := re_add_le hs j
  rw [h, norm_zero] at this
  linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

-- `∑_j (j + 1)^{-k}` converges for `k ≥ 2`.
private theorem summable_succ_pow {k : ℕ} (hk : 2 ≤ k) :
    Summable fun j : ℕ => 1 / ((j : ℝ) + 1) ^ k := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by omega : 1 < k))
  simpa using h

-- On `Re s > δ`, `‖(j + s)^{-k}‖ ≤ δ^{-k} (j + 1)^{-k}` for `0 < δ ≤ 1`.
private theorem norm_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {s : ℂ} (hs : s ∈ D δ) (j k : ℕ) :
    ‖1 / ((j : ℂ) + s) ^ k‖ ≤ (1 / δ) ^ k * (1 / ((j : ℝ) + 1) ^ k) := by
  have h1 : δ * ((j : ℝ) + 1) ≤ ‖(j : ℂ) + s‖ := by
    have := re_add_le hs j
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hpos : 0 < δ * ((j : ℝ) + 1) := by positivity
  rw [norm_div, norm_one, norm_pow, ← one_div_pow, ← one_div_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  rw [div_mul_div_comm, one_mul]
  exact one_div_le_one_div_of_le hpos h1

-- `T_n(s) = (-1)^{n+1} n! ∑_j (j + s)^{-(n+1)}`.
private noncomputable def T (n : ℕ) (s : ℂ) : ℂ :=
  (-1) ^ (n + 1) * n ! * ∑' j : ℕ, 1 / ((j : ℂ) + s) ^ (n + 1)

private theorem hasDerivAt_term {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : s ∈ D δ) (j k : ℕ) :
    HasDerivAt (fun z : ℂ => 1 / ((j : ℂ) + z) ^ k)
      (-(k : ℂ) * (1 / ((j : ℂ) + s) ^ (k + 1))) s := by
  have hne := add_ne_zero' hδ hs j
  have h := (hasDerivAt_zpow (-(k : ℤ)) ((j : ℂ) + s) (Or.inl hne)).comp s
    ((hasDerivAt_id s).const_add (j : ℂ))
  convert h using 1
  · funext z; simp [one_div, zpow_neg, zpow_natCast]
  · simp only [mul_one, one_div]
    rw [show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    push_cast
    ring

private theorem hasDerivAt_tsum_term {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {s : ℂ}
    (hs : s ∈ D δ) {k : ℕ} (hk : 2 ≤ k) :
    HasDerivAt (fun z : ℂ => ∑' j : ℕ, 1 / ((j : ℂ) + z) ^ k)
      (∑' j : ℕ, -(k : ℂ) * (1 / ((j : ℂ) + s) ^ (k + 1))) s := by
  have h1 : (1 : ℂ) ∈ D δ := by change δ < (1 : ℂ).re; simpa using hδ1
  refine hasDerivAt_tsum_of_isPreconnected (u := fun j : ℕ => k * ((1 / δ) ^ (k + 1) *
    (1 / ((j : ℝ) + 1) ^ (k + 1)))) (((summable_succ_pow (by omega)).mul_left _).mul_left _)
    (isOpen_D δ) (isPreconnected_D δ) (fun j y hy => hasDerivAt_term hδ hy j k)
    (fun j y hy => ?_) h1 ?_ hs
  · rw [norm_mul, norm_neg, norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_le hδ hδ1.le hy j (k + 1)) (Nat.cast_nonneg k)
  · refine Summable.of_norm_bounded (summable_succ_pow hk) fun j => le_of_eq ?_
    rw [norm_div, norm_one, norm_pow, show (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) by push_cast; ring,
      norm_natCast]
    push_cast
    ring

-- `T_n' = T_{n+1}` on `Re s > δ`, for `n ≥ 1`.
private theorem hasDerivAt_T {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {s : ℂ} (hs : s ∈ D δ) {n : ℕ}
    (hn : 1 ≤ n) : HasDerivAt (T n) (T (n + 1) s) s := by
  have h := (hasDerivAt_tsum_term hδ hδ1 hs (k := n + 1) (by omega)).const_mul
    ((-1) ^ (n + 1) * (n ! : ℂ))
  refine h.congr_deriv ?_
  unfold T
  rw [tsum_mul_left, Nat.factorial_succ]
  push_cast
  ring

-- `S' = T_1` on `Re s > δ`.
private theorem hasDerivAt_S {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {s : ℂ} (hs : s ∈ D δ) :
    HasDerivAt digammaSeriesFun (T 1 s) s := by
  have h2 : (2 : ℂ) ∈ D δ := by change δ < (2 : ℂ).re; norm_num; linarith
  have h := hasDerivAt_tsum_of_isPreconnected (g := digammaSeriesTerm)
    (g' := fun j z => 1 / ((j : ℂ) + z) ^ 2)
    (u := fun j : ℕ => (1 / δ) ^ 2 * (1 / ((j : ℝ) + 1) ^ 2))
    ((summable_succ_pow le_rfl).mul_left _) (isOpen_D δ) (isPreconnected_D δ)
    (fun j y hy => ?_) (fun j y hy => norm_le hδ hδ1.le hy j 2) h2
    (summable_digammaSeriesTerm 2 (by norm_num)) hs
  · refine h.congr_deriv ?_
    unfold T
    norm_num
  · have := (hasDerivAt_term hδ hy j 1).const_sub (1 / ((j : ℂ) + 1))
    convert this using 1
    · funext z; simp [digammaSeriesTerm]
    · push_cast; ring

-- `ψ + γ = S` on `Re s > δ`.
private theorem digamma_eq {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {s : ℂ} (hs : s ∈ D δ) :
    digamma s = digammaSeriesFun s - Real.eulerMascheroniConstant := by
  have hψ : AnalyticOnNhd ℂ (fun z => digamma z + Real.eulerMascheroniConstant) (D δ) := by
    intro z hz
    refine (analyticAt_digamma z fun m hm => ?_).add analyticAt_const
    have h := congrArg re hm
    have hz' : δ < z.re := hz
    simp at h
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hS : AnalyticOnNhd ℂ digammaSeriesFun (D δ) :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hasDerivAt_S hδ hδ1 hz).differentiableAt
      |>.differentiableWithinAt) (isOpen_D δ)
  have h2 : (2 : ℂ) ∈ D δ := by change δ < (2 : ℂ).re; norm_num; linarith
  have hev : (fun z => digamma z + Real.eulerMascheroniConstant) =ᶠ[𝓝 2] digammaSeriesFun := by
    filter_upwards [(isOpen_D 1).mem_nhds (show (2 : ℂ) ∈ D 1 by
      change (1 : ℝ) < (2 : ℂ).re; norm_num)] with z hz
    exact (hasSum_digamma_series z hz).tsum_eq.symm
  have h := hψ.eqOn_of_preconnected_of_eventuallyEq hS (isPreconnected_D δ) h2 hev hs
  simp only at h
  rw [← h]
  ring

-- `ψ^{(n+1)} = T_{n+1}` on `Re s > δ`.
private theorem iteratedDeriv_eq {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (n : ℕ) {s : ℂ}
    (hs : s ∈ D δ) : iteratedDeriv (n + 1) digamma s = T (n + 1) s := by
  induction n generalizing s with
  | zero =>
    rw [iteratedDeriv_one]
    have hev : digamma =ᶠ[𝓝 s] fun z => digammaSeriesFun z - Real.eulerMascheroniConstant := by
      filter_upwards [(isOpen_D δ).mem_nhds hs] with z hz
      exact digamma_eq hδ hδ1 hz
    rw [hev.deriv_eq, deriv_sub_const]
    exact (hasDerivAt_S hδ hδ1 hs).deriv
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv (n + 1) digamma =ᶠ[𝓝 s] T (n + 1) := by
      filter_upwards [(isOpen_D δ).mem_nhds hs] with z hz
      exact ih hz
    rw [hev.deriv_eq]
    exact (hasDerivAt_T hδ hδ1 hs (by omega)).deriv

end PolygammaOne

open PolygammaOne

/-- **The polygamma functions as series.** For every natural number `n ≥ 1` and every complex `s`
with `Re s > 0`, the `n`-th derivative of the digamma function `ψ = Γ'/Γ` is
$$\psi^{(n)}(s) = (-1)^{n+1}\, n! \sum_{j \ge 0} \frac{1}{(j + s)^{n+1}}.$$ -/
theorem iteratedDeriv_digamma {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    iteratedDeriv n digamma s = (-1) ^ (n + 1) * n ! * ∑' j : ℕ, 1 / ((j : ℂ) + s) ^ (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hδ : 0 < min s.re 1 / 2 := by positivity
  have hδ1 : min s.re 1 / 2 < 1 := by linarith [min_le_right s.re 1]
  have hmem : s ∈ D (min s.re 1 / 2) := by
    change min s.re 1 / 2 < s.re; linarith [min_le_left s.re 1]
  exact iteratedDeriv_eq hδ hδ1 m hmem

/-- **The polygamma values at `1`.** For every natural number `n ≥ 1`,
$$\psi^{(n)}(1) = (-1)^{n+1}\, n!\, \zeta(n + 1),$$
where `ψ = Γ'/Γ` is the digamma function and `ζ` is the Riemann zeta function. With Mathlib's
`Complex.digamma_one` (`ψ(1) = -γ`) this gives every derivative of `ψ` at `1`. -/
theorem iteratedDeriv_digamma_one {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n digamma 1 = (-1) ^ (n + 1) * n ! * riemannZeta (n + 1) := by
  rw [iteratedDeriv_digamma hn (by norm_num)]
  congr 1
  have hz := zeta_nat_eq_tsum_of_gt_one (k := n + 1) (by omega)
  push_cast at hz
  have hsum : Summable fun j : ℕ => 1 / (j : ℂ) ^ (n + 1) := by
    refine Summable.of_norm_bounded (Real.summable_one_div_nat_pow.2 (by omega : 1 < n + 1))
      fun j => le_of_eq ?_
    rw [norm_div, norm_one, norm_pow, norm_natCast]
  rw [hz, hsum.tsum_eq_zero_add]
  simp


end Complex
