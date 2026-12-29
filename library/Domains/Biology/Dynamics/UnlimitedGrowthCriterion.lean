/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Process.Filtration
public import MathlibExt.Probability.FiniteMarkovChainConvergence
public import MathlibExt.Probability.Process.LyapunovAboveLevel
import Mathlib.Tactic

/-!
# Unlimited growth criterion for critical stochastic difference equations

Let `X (n + 1) = X n ᵥ* M + g (X n) + xi n` be a process of random row vectors in `ℝ₊^d`, where
`M` is a nonnegative primitive matrix with Perron root `1`, `g` grows sublinearly and the noise
`xi n` has conditional mean zero. Write `Y = X ⬝ᵥ u` for the component along the Perron direction
and `y = X - Y • v` for the transverse component. Under Adam's hypotheses (A1) and (A2), the drift
of `Y` is `c1 Y^α` and its conditional variance is `d1 Y^(1 + α)`, up to terms that are small or
controlled by `y`. Then `‖X n‖ → ∞` has probability zero if `c1 < d1 / 2`, and positive
probability if `c1 > d1 / 2` and (A3)–(A5) hold (`unlimited_growth_criterion`).

## Proof

The theorem is Adam's Theorem 2.1; the proof given here is different. Adam applies the Lyapunov
functions `log Y` and `(log Y)⁻¹` over blocks of `k` steps without stopping (his Lemmas 2.1 and
2.2), and bounds the conditional moments of the block increment of `Y` through his Lemma 4.1.
Under (A1) and (A2) alone, `g` is controlled only at infinity, so a block that falls below the
level can make these moments infinite. This concerns Lemma 4.1 of arXiv:1502.04046v3 as used in
the proofs of Lemmas 2.1 and 2.2; it does not refute Theorem 2.1. Here the Lyapunov functions are
applied over one step, and only while `Y` stays above a level `s`:

* `log Y + λ P(y)^β / Y^γ` when `c1 < d1 / 2`, and
* `Y^(-q) + λ P(y)^β / Y^(γ + q)` when `c1 > d1 / 2`, for a small `q > 0`.

Here `P` is a gauge in which `M` strictly contracts the vectors orthogonal to `u`, built from the
geometric convergence of the powers of a primitive stochastic matrix, and the correction term
absorbs the transverse terms `h1` and `h2` of (A1). Stopped at the first time `Y ≤ s`, these become
supermartingales, and `MathlibExt.Probability.Process.LyapunovAboveLevel` gives both parts: the
first from non-divergence of a nonnegative supermartingale, the second from the escape bound of a
bounded one together with (A3), and from (A4) and (A5), which keep the process from staying in a
bounded strip forever.

## References

* [E. Adam, *Criterion for unlimited growth of critical multidimensional stochastic models*
  (Theorem 2.1, Lemmas 2.1, 2.2 and 4.1)][adam2016unlimited]
-/

@[expose] public section

namespace WantedExt.Biology.UnlimitedGrowthCriterionWanted

/-- Euclidean norm on `Fin d → ℝ`: `eNorm d x = √(∑ i, x i ^ 2)`.
The source uses the Euclidean norm throughout (drift little-o, transverse
bounds, moment bound, and the unlimited-growth event), while the norm on
`Fin d → ℝ` is the supremum norm, so it is stated explicitly. -/
noncomputable def eNorm (d : ℕ) (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i, x i ^ 2)

open MeasureTheory ProbabilityTheory Filter Topology Matrix Asymptotics

variable {d : ℕ}

section

open Set Real

/-- A function vanishing to second order at `0` with nonpositive second derivative on an interval
around `0` is nonpositive there. -/
private theorem le_zero_of_deriv2_nonpos {f f' f'' : ℝ → ℝ} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (h0 : f 0 = 0) (h0' : f' 0 = 0) (h'' : ∀ x ∈ Icc a b, f'' x ≤ 0) :
    ∀ x ∈ Icc a b, f x ≤ 0 := by
  intro x hx
  have h0mem : (0 : ℝ) ∈ Icc a b := ⟨ha, hb⟩
  have hanti : AntitoneOn f' (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun y hy => (hf' y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hf' y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      fun y hy => ?_
    rw [(hf' y (interior_subset hy)).deriv]
    exact h'' y (interior_subset hy)
  rcases le_total 0 x with hx0 | hx0
  · have hsub : Icc 0 x ⊆ Icc a b := Icc_subset_Icc ha hx.2
    have hmono : AntitoneOn f (Icc 0 x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
        (fun y hy => (hf y (hsub hy)).continuousAt.continuousWithinAt)
        (fun y hy => (hf y (hsub (interior_subset hy))).differentiableAt.differentiableWithinAt)
        fun y hy => ?_
      have hy' := interior_subset hy
      rw [(hf y (hsub hy')).deriv, ← h0']
      exact hanti h0mem (hsub hy') hy'.1
    have := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    rwa [h0] at this
  · have hsub : Icc x 0 ⊆ Icc a b := Icc_subset_Icc hx.1 hb
    have hmono : MonotoneOn f (Icc x 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x 0)
        (fun y hy => (hf y (hsub hy)).continuousAt.continuousWithinAt)
        (fun y hy => (hf y (hsub (interior_subset hy))).differentiableAt.differentiableWithinAt)
        fun y hy => ?_
      have hy' := interior_subset hy
      rw [(hf y (hsub hy')).deriv, ← h0']
      exact hanti (hsub hy') h0mem hy'.2
    have := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    rwa [h0] at this

/-- `log (1 + z) ≤ z - z² / 2 + z³ / 3` for `z > -1`. -/
private theorem log_one_add_le_cubic {z : ℝ} (hz : -1 < z) :
    log (1 + z) ≤ z - z ^ 2 / 2 + z ^ 3 / 3 := by
  set φ : ℝ → ℝ := fun y => y - y ^ 2 / 2 + y ^ 3 / 3 - log (1 + y)
  have hd : ∀ y, -1 < y → HasDerivAt φ (y ^ 3 / (1 + y)) y := by
    intro y hy
    have h1 : (1 + y) ≠ 0 := by linarith
    have hl : HasDerivAt (fun y => log (1 + y)) (1 / (1 + y)) y := by
      simpa using ((hasDerivAt_id y).const_add 1).log h1
    have hp : HasDerivAt (fun y : ℝ => y - y ^ 2 / 2 + y ^ 3 / 3) (1 - y + y ^ 2) y := by
      have := (((hasDerivAt_id y).sub ((hasDerivAt_pow 2 y).div_const 2)).add
        ((hasDerivAt_pow 3 y).div_const 3))
      convert this using 1
      · funext x; simp only [Pi.add_apply, Pi.sub_apply, id]
      · norm_num
    convert hp.sub hl using 1
    field_simp
    ring
  have hφ0 : φ 0 = 0 := by simp [φ]
  suffices 0 ≤ φ z by simp only [φ] at this; linarith
  rcases le_total 0 z with h | h
  · have hmono : MonotoneOn φ (Icc 0 z) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
        (fun y hy => (hd y (by linarith [hy.1])).continuousAt.continuousWithinAt)
        (fun y hy => (hd y (by linarith [(interior_subset hy : y ∈ Icc 0 z).1])).differentiableAt
          |>.differentiableWithinAt) fun y hy => ?_
      have hy' : y ∈ Icc 0 z := interior_subset hy
      rw [(hd y (by linarith [hy'.1])).deriv]
      exact div_nonneg (pow_nonneg hy'.1 3) (by linarith [hy'.1])
    have := hmono ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
    rwa [hφ0] at this
  · have hanti : AntitoneOn φ (Icc z 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc z 0)
        (fun y hy => (hd y (by linarith [hy.1])).continuousAt.continuousWithinAt)
        (fun y hy => (hd y (by linarith [(interior_subset hy : y ∈ Icc z 0).1])).differentiableAt
          |>.differentiableWithinAt) fun y hy => ?_
      have hy' : y ∈ Icc z 0 := interior_subset hy
      rw [(hd y (by linarith [hy'.1])).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hy'.2, sq_nonneg y])
        (by linarith [hy'.1])
    have := hanti ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
    rwa [hφ0] at this

/-- `log (1 + z) ≤ z - z² / 2 + |z|^(2 + δ)` for `z > -1` and `0 ≤ δ ≤ 1`. -/
private theorem log_one_add_le {z δ : ℝ} (hz : -1 < z) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    log (1 + z) ≤ z - z ^ 2 / 2 + |z| ^ (2 + δ) := by
  rcases le_or_gt |z| 1 with h1 | h1
  · have h3 : z ^ 3 / 3 ≤ |z| ^ (2 + δ) := by
      have ha : |z| ^ (3 : ℝ) ≤ |z| ^ (2 + δ) :=
        rpow_le_rpow_of_exponent_ge' (abs_nonneg z) h1 (by linarith) (by linarith)
      have hz3 : z ^ 3 ≤ |z| ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
        exact (le_abs_self _).trans (by rw [abs_pow])
      have : 0 ≤ |z| ^ (3 : ℝ) := rpow_nonneg (abs_nonneg z) _
      linarith
    linarith [log_one_add_le_cubic hz]
  · have hzpos : 1 < z := by
      rcases abs_cases z with ⟨h, _⟩ | ⟨h, _⟩
      · linarith
      · linarith
    have hl : log (1 + z) ≤ z := by
      have := log_le_sub_one_of_pos (show 0 < 1 + z by linarith); linarith
    have h2 : z ^ 2 ≤ |z| ^ (2 + δ) := by
      rw [abs_of_pos (by linarith : 0 < z)]
      calc z ^ 2 = z ^ (2 : ℝ) := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
        _ ≤ z ^ (2 + δ) := rpow_le_rpow_of_exponent_le hzpos.le (by linarith)
    nlinarith [sq_nonneg z]

/-- For `0 < q ≤ 1` and `z ≥ 0`: `(1 + z)^(-q) ≤ 1 - q z + q (1 + q) z² / 2`. -/
private theorem one_add_rpow_neg_le_of_nonneg {q z : ℝ} (hq0 : 0 < q) (hz : 0 ≤ z) :
    (1 + z) ^ (-q) ≤ 1 - q * z + q * (1 + q) / 2 * z ^ 2 := by
  set f : ℝ → ℝ := fun y => (1 + y) ^ (-q) - 1 + q * y - q * (1 + q) / 2 * y ^ 2
  set f' : ℝ → ℝ := fun y => -q * (1 + y) ^ (-q - 1) + q - q * (1 + q) * y
  set f'' : ℝ → ℝ := fun y => q * (q + 1) * (1 + y) ^ (-q - 2) - q * (1 + q)
  have hf : ∀ y ∈ Icc 0 z, HasDerivAt f (f' y) y := by
    intro y hy
    have hpos : (1 + y) ≠ 0 := by linarith [hy.1]
    have h1 := ((hasDerivAt_id y).const_add 1).rpow_const (p := -q) (Or.inl hpos)
    have h2 := (((h1.sub_const 1).add ((hasDerivAt_id y).const_mul q)).sub
      ((hasDerivAt_pow 2 y).const_mul (q * (1 + q) / 2)))
    convert h2 using 1
    · funext x; simp only [f, Pi.add_apply, Pi.sub_apply, id]
    · norm_num [f']; ring
  have hf' : ∀ y ∈ Icc 0 z, HasDerivAt f' (f'' y) y := by
    intro y hy
    have hpos : (1 + y) ≠ 0 := by linarith [hy.1]
    have h1 := ((hasDerivAt_id y).const_add 1).rpow_const (p := -q - 1) (Or.inl hpos)
    have h2 := ((h1.const_mul (-q)).add_const q).sub ((hasDerivAt_id y).const_mul (q * (1 + q)))
    convert h2 using 1
    · funext x; simp only [f', Pi.sub_apply, id]
    · simp only [f'', id, mul_one, one_mul]
      rw [show -q - 1 - 1 = -q - 2 by ring]; ring
  have h := le_zero_of_deriv2_nonpos le_rfl hz hf hf' (by simp [f]) (by simp [f'])
    (fun y hy => by
      have : (1 + y) ^ (-q - 2) ≤ 1 :=
        rpow_le_one_of_one_le_of_nonpos (by linarith [hy.1]) (by linarith)
      simp only [f'']
      nlinarith [mul_pos hq0 (by linarith : (0 : ℝ) < q + 1)]) z ⟨hz, le_rfl⟩
  simp only [f] at h
  linarith

/-- For `0 < q ≤ 1` and `-1/2 ≤ z ≤ 0`:
`(1 + z)^(-q) ≤ 1 - q z + q (1 + q) z² / 2 - (7 / 3) q (1 + q) z³`. -/
private theorem one_add_rpow_neg_le_of_nonpos {q z : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hz1 : -1 / 2 ≤ z) (hz : z ≤ 0) :
    (1 + z) ^ (-q) ≤ 1 - q * z + q * (1 + q) / 2 * z ^ 2 - 7 / 3 * (q * (1 + q)) * z ^ 3 := by
  set f : ℝ → ℝ := fun y =>
    (1 + y) ^ (-q) - 1 + q * y - q * (1 + q) / 2 * y ^ 2 + 7 / 3 * (q * (1 + q)) * y ^ 3
  set f' : ℝ → ℝ := fun y =>
    -q * (1 + y) ^ (-q - 1) + q - q * (1 + q) * y + 7 * (q * (1 + q)) * y ^ 2
  set f'' : ℝ → ℝ := fun y =>
    q * (q + 1) * (1 + y) ^ (-q - 2) - q * (1 + q) + 14 * (q * (1 + q)) * y
  have hf : ∀ y ∈ Icc (-1 / 2) 0, HasDerivAt f (f' y) y := by
    intro y hy
    have hpos : (1 + y) ≠ 0 := by linarith [hy.1]
    have h1 := ((hasDerivAt_id y).const_add 1).rpow_const (p := -q) (Or.inl hpos)
    have h2 := ((((h1.sub_const 1).add ((hasDerivAt_id y).const_mul q)).sub
      ((hasDerivAt_pow 2 y).const_mul (q * (1 + q) / 2))).add
      ((hasDerivAt_pow 3 y).const_mul (7 / 3 * (q * (1 + q)))))
    convert h2 using 1
    · funext x; simp only [f, Pi.add_apply, Pi.sub_apply, id]
    · norm_num [f']; ring
  have hf' : ∀ y ∈ Icc (-1 / 2) 0, HasDerivAt f' (f'' y) y := by
    intro y hy
    have hpos : (1 + y) ≠ 0 := by linarith [hy.1]
    have h1 := ((hasDerivAt_id y).const_add 1).rpow_const (p := -q - 1) (Or.inl hpos)
    have h2 := (((h1.const_mul (-q)).add_const q).sub
      ((hasDerivAt_id y).const_mul (q * (1 + q)))).add
      ((hasDerivAt_pow 2 y).const_mul (7 * (q * (1 + q))))
    convert h2 using 1
    · funext x; simp only [f', Pi.add_apply, Pi.sub_apply, id]
    · simp only [f'', id, mul_one, one_mul]
      rw [show -q - 1 - 1 = -q - 2 by ring]; norm_num; ring
  have h := le_zero_of_deriv2_nonpos (by norm_num) le_rfl hf hf' (by simp [f]) (by simp [f'])
    (fun y hy => by
      have hy1 : 0 < 1 + y := by linarith [hy.1]
      have hle1 : 1 + y ≤ 1 := by linarith [hy.2]
      have hA : (1 + y) ^ (-q - 2) ≤ (1 + y) ^ (-3 : ℝ) :=
        rpow_le_rpow_of_exponent_ge hy1 hle1 (by linarith)
      have hB : (1 + y) ^ (-3 : ℝ) ≤ 1 - 14 * y := by
        rw [rpow_neg hy1.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast,
          inv_le_iff_one_le_mul₀ (by positivity)]
        set w := -y
        have hw0 : 0 ≤ w := by linarith [hy.2]
        have hw1 : w ≤ 1 / 2 := by linarith [hy.1]
        have hy' : y = -w := by ring
        rw [hy']
        nlinarith [mul_nonneg (mul_nonneg hw0 (by linarith : (0 : ℝ) ≤ 1 - 2 * w))
          (by nlinarith : (0 : ℝ) ≤ 11 - 17 * w + 7 * w ^ 2)]
      simp only [f'']
      have hqq : 0 < q * (q + 1) := mul_pos hq0 (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left (hA.trans hB) hqq.le]) z ⟨hz1, hz⟩
  simp only [f] at h
  linarith

/-- For `0 < q ≤ 1`, `z ≥ -1/2` and `0 ≤ δ ≤ 1`:
`(1 + z)^(-q) ≤ 1 - q z + q (1 + q) z² / 2 + 5 |z|^(2 + δ)`. -/
private theorem one_add_rpow_neg_le {q z δ : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hz1 : -1 / 2 ≤ z)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (1 + z) ^ (-q) ≤ 1 - q * z + q * (1 + q) / 2 * z ^ 2 + 5 * |z| ^ (2 + δ) := by
  have hpow : 0 ≤ |z| ^ (2 + δ) := rpow_nonneg (abs_nonneg z) _
  rcases le_total 0 z with h | h
  · linarith [one_add_rpow_neg_le_of_nonneg hq0 h (q := q)]
  · have h1 := one_add_rpow_neg_le_of_nonpos hq0 hq1 hz1 h
    have habs : |z| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h3 : -z ^ 3 ≤ |z| ^ (2 + δ) := by
      have ha : |z| ^ (3 : ℝ) ≤ |z| ^ (2 + δ) :=
        rpow_le_rpow_of_exponent_ge' (abs_nonneg z) habs (by linarith) (by linarith)
      have : -z ^ 3 = |z| ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast, abs_of_nonpos h]; ring
      linarith
    have hqq : q * (1 + q) ≤ 2 := by nlinarith
    have hqq0 : 0 ≤ q * (1 + q) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 hqq0]

/-- `t^r ≤ b^r + t^R / b^(R - r)` for `t ≥ 0`, `b > 0` and `0 ≤ r ≤ R`. -/
private theorem rpow_le_add_div {t b r R : ℝ} (ht : 0 ≤ t) (hb : 0 < b) (hr : 0 ≤ r) (hrR : r ≤ R) :
    t ^ r ≤ b ^ r + t ^ R / b ^ (R - r) := by
  have hbR : 0 < b ^ (R - r) := rpow_pos_of_pos hb _
  rcases le_total t b with h | h
  · have := rpow_le_rpow ht h hr
    have : 0 ≤ t ^ R / b ^ (R - r) := div_nonneg (rpow_nonneg ht _) hbR.le
    linarith
  · have htpos : 0 < t := hb.trans_le h
    have hsplit : t ^ R = t ^ r * t ^ (R - r) := by
      rw [← rpow_add htpos]; ring_nf
    have hmono : b ^ (R - r) ≤ t ^ (R - r) := rpow_le_rpow hb.le h (by linarith)
    have : t ^ r ≤ t ^ R / b ^ (R - r) := by
      rw [le_div_iff₀ hbR, hsplit]
      exact mul_le_mul_of_nonneg_left hmono (rpow_nonneg ht _)
    linarith [rpow_nonneg hb.le r]

/-- Subadditivity of `t ↦ t^β` for `0 ≤ β ≤ 1` on `[0, ∞)`. -/
private theorem add_rpow_le_rpow_add' {a b β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) :
    (a + b) ^ β ≤ a ^ β + b ^ β := by
  have := NNReal.rpow_add_le_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ hβ0 hβ1
  exact_mod_cast this

/-- `(a + b)^r ≤ 8 (a^r + b^r)` for `a, b ≥ 0` and `0 ≤ r ≤ 3`. -/
private theorem add_rpow_le_eight {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr0 : 0 ≤ r)
    (hr3 : r ≤ 3) :
    (a + b) ^ r ≤ 8 * (a ^ r + b ^ r) := by
  have hmax : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have h1 : (a + b) ^ r ≤ (2 * max a b) ^ r := rpow_le_rpow (add_nonneg ha hb) hmax hr0
  rw [mul_rpow (by norm_num) (le_max_of_le_left ha)] at h1
  have h2 : (2 : ℝ) ^ r ≤ 8 := by
    calc (2 : ℝ) ^ r ≤ 2 ^ (3 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) hr3
      _ = 8 := by norm_num
  have h3 : max a b ^ r ≤ a ^ r + b ^ r := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [rpow_nonneg ha r]
    · rw [max_eq_left h]; linarith [rpow_nonneg hb r]
  have h4 : 0 ≤ max a b ^ r := rpow_nonneg (le_max_of_le_left ha) r
  calc (a + b) ^ r ≤ 2 ^ r * max a b ^ r := h1
    _ ≤ 8 * (a ^ r + b ^ r) := mul_le_mul h2 h3 h4 (by norm_num)

/-- **One-step bound for `log`.** Let `Y ≥ 2`, `Y' = Y + G + Ξ ≥ 0` with `G ≥ 0` and
`|Ξ| ≤ n`. Then `log (max Y' 1) - log Y` is at most
`G/Y + Ξ/Y - Ξ²/(2Y²) + G n / Y² + 8 (G^r + n^r) / Y^r + (3/2) (2n/Y)^r` for `r = 2 + δ`,
`0 ≤ δ ≤ 1`. -/
private theorem log_step_le {Y Y' G Ξ n δ : ℝ} (hY : 2 ≤ Y) (hdyn : Y' = Y + G + Ξ) (hY' : 0 ≤ Y')
    (hG : 0 ≤ G) (hΞ : |Ξ| ≤ n) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    log (max Y' 1) - log Y ≤ G / Y + Ξ / Y - Ξ ^ 2 / (2 * Y ^ 2) + G * n / Y ^ 2 +
      8 * (G ^ (2 + δ) + n ^ (2 + δ)) / Y ^ (2 + δ) + 3 / 2 * (2 * n / Y) ^ (2 + δ) := by
  have hYpos : 0 < Y := by linarith
  have hn : 0 ≤ n := (abs_nonneg _).trans hΞ
  set z := (G + Ξ) / Y with hz
  have hYz : Y' = Y * (1 + z) := by rw [hdyn, hz]; field_simp; ring
  have hz1 : -1 ≤ z := by
    rw [hz, le_div_iff₀ hYpos]; linarith
  have hGn : 0 ≤ G * Ξ + G * n := by
    have := neg_abs_le Ξ; nlinarith
  have hexp : z - z ^ 2 / 2 ≤ G / Y + Ξ / Y - Ξ ^ 2 / (2 * Y ^ 2) + G * n / Y ^ 2 := by
    have e : G / Y + Ξ / Y - Ξ ^ 2 / (2 * Y ^ 2) + G * n / Y ^ 2 - (z - z ^ 2 / 2) =
        (G ^ 2 / 2 + (G * Ξ + G * n)) / Y ^ 2 := by
      rw [hz]; field_simp; ring
    have : 0 ≤ (G ^ 2 / 2 + (G * Ξ + G * n)) / Y ^ 2 := by positivity
    linarith
  have hr8 : 0 ≤ 8 * (G ^ (2 + δ) + n ^ (2 + δ)) / Y ^ (2 + δ) := by positivity
  have hr3 : 0 ≤ 3 / 2 * (2 * n / Y) ^ (2 + δ) := by positivity
  rcases le_or_gt (-1 / 2) z with hzh | hzh
  · have hY'1 : 1 ≤ Y' := by rw [hYz]; nlinarith
    rw [max_eq_left hY'1, hYz, log_mul hYpos.ne' (by linarith), add_sub_cancel_left]
    have hl := log_one_add_le (by linarith : -1 < z) hδ0 hδ1
    have habs : |z| ^ (2 + δ) ≤ 8 * (G ^ (2 + δ) + n ^ (2 + δ)) / Y ^ (2 + δ) := by
      have h1 : |z| = |G + Ξ| / Y := by rw [hz, abs_div, abs_of_pos hYpos]
      have h2 : |G + Ξ| ≤ G + n := (abs_add_le _ _).trans (by rw [abs_of_nonneg hG]; linarith)
      rw [h1, div_rpow (abs_nonneg _) hYpos.le, le_div_iff₀ (by positivity),
        div_mul_cancel₀ _ (by positivity)]
      exact (rpow_le_rpow (abs_nonneg _) h2 (by linarith)).trans
        (add_rpow_le_eight hG hn (by linarith) (by linarith))
    linarith
  · -- a drop below `Y / 2`
    have hGΞ : G + Ξ < -(Y / 2) := by
      have := (div_lt_iff₀ hYpos).1 (show (G + Ξ) / Y < -1 / 2 from hzh); linarith
    have hΞlt : Ξ < -(Y / 2) := by linarith
    have hn2 : 1 ≤ 2 * n / Y := by
      rw [le_div_iff₀ hYpos]; have := neg_abs_le Ξ; linarith
    have hpow : 1 ≤ (2 * n / Y) ^ (2 + δ) := one_le_rpow hn2 (by linarith)
    have hlhs : log (max Y' 1) - log Y ≤ 0 := by
      have : max Y' 1 ≤ Y := max_le (by linarith) (by linarith)
      have := log_le_log (by positivity) this; linarith
    have hzq : -3 / 2 ≤ z - z ^ 2 / 2 := by nlinarith
    linarith

/-- **One-step bound for `t ↦ t^(-q)`.** Let `Y ≥ 2`, `Y' = Y + G + Ξ ≥ 0` with `G ≥ 0` and
`|Ξ| ≤ n`, and `0 < q ≤ 1`. Then `(max Y' 1)^(-q) - Y^(-q)` is at most
`Y^(-q) (-q G/Y - q Ξ/Y + q(1+q)/2 (G² + 2 G n + Ξ²)/Y² + 40 (G^r + n^r)/Y^r) + (2n/Y)^r`
for `r = 2 + δ`, `0 ≤ δ ≤ 1`. -/
private theorem rpow_neg_step_le {Y Y' G Ξ n δ q : ℝ} (hY : 2 ≤ Y) (hdyn : Y' = Y + G + Ξ)
    (hY' : 0 ≤ Y') (hG : 0 ≤ G) (hΞ : |Ξ| ≤ n) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hq0 : 0 < q)
    (hq1 : q ≤ 1) :
    (max Y' 1) ^ (-q) - Y ^ (-q) ≤ Y ^ (-q) * (-(q * G / Y) - q * Ξ / Y +
      q * (1 + q) / 2 * ((G ^ 2 + 2 * G * n + Ξ ^ 2) / Y ^ 2) +
      40 * ((G ^ (2 + δ) + n ^ (2 + δ)) / Y ^ (2 + δ))) + (2 * n / Y) ^ (2 + δ) := by
  have hYpos : 0 < Y := by linarith
  have hn : 0 ≤ n := (abs_nonneg _).trans hΞ
  set z := (G + Ξ) / Y with hz
  have hYz : Y' = Y * (1 + z) := by rw [hdyn, hz]; field_simp; ring
  have hz1 : -1 ≤ z := by
    rw [hz, le_div_iff₀ hYpos]; linarith
  have hYq : 0 < Y ^ (-q) := rpow_pos_of_pos hYpos _
  have hz2 : z ^ 2 ≤ (G ^ 2 + 2 * G * n + Ξ ^ 2) / Y ^ 2 := by
    rw [hz, div_pow, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left ((le_abs_self Ξ).trans hΞ) hG]
  have hzlin : -(q * z) = -(q * G / Y) - q * Ξ / Y := by rw [hz]; field_simp; ring
  have hlast : 0 ≤ (2 * n / Y) ^ (2 + δ) := by positivity
  have hr40 : 0 ≤ 40 * ((G ^ (2 + δ) + n ^ (2 + δ)) / Y ^ (2 + δ)) := by positivity
  rcases le_or_gt (-1 / 2) z with hzh | hzh
  · have hY'1 : 1 ≤ Y' := by rw [hYz]; nlinarith
    rw [max_eq_left hY'1, hYz, mul_rpow hYpos.le (by linarith)]
    have ht := one_add_rpow_neg_le hq0 hq1 hzh hδ0 hδ1
    have habs : |z| ^ (2 + δ) ≤ 8 * ((G ^ (2 + δ) + n ^ (2 + δ)) / Y ^ (2 + δ)) := by
      have h1 : |z| = |G + Ξ| / Y := by rw [hz, abs_div, abs_of_pos hYpos]
      have h2 : |G + Ξ| ≤ G + n := (abs_add_le _ _).trans (by rw [abs_of_nonneg hG]; linarith)
      rw [h1, div_rpow (abs_nonneg _) hYpos.le, mul_div_assoc', le_div_iff₀ (by positivity),
        div_mul_cancel₀ _ (by positivity)]
      exact (rpow_le_rpow (abs_nonneg _) h2 (by linarith)).trans
        (add_rpow_le_eight hG hn (by linarith) (by linarith))
    have hq2 : 0 ≤ q * (1 + q) / 2 := by positivity
    have key : (1 + z) ^ (-q) - 1 ≤ -(q * G / Y) - q * Ξ / Y +
        q * (1 + q) / 2 * ((G ^ 2 + 2 * G * n + Ξ ^ 2) / Y ^ 2) +
        40 * ((G ^ (2 + δ) + n ^ (2 + δ)) / Y ^ (2 + δ)) := by
      nlinarith [mul_le_mul_of_nonneg_left hz2 hq2]
    nlinarith [mul_le_mul_of_nonneg_left key hYq.le]
  · have hΞlt : Ξ < -(Y / 2) := by
      have : G + Ξ < -(Y / 2) := by
        have := (div_lt_iff₀ hYpos).1 (show (G + Ξ) / Y < -1 / 2 from hzh); linarith
      linarith
    have hn2 : 1 ≤ 2 * n / Y := by
      rw [le_div_iff₀ hYpos]; have := neg_abs_le Ξ; linarith
    have hpow : 1 ≤ (2 * n / Y) ^ (2 + δ) := one_le_rpow hn2 (by linarith)
    have hmax : (max Y' 1) ^ (-q) ≤ 1 :=
      rpow_le_one_of_one_le_of_nonpos (le_max_right _ _) (by linarith)
    have hstuff : 0 ≤ -(q * G / Y) - q * Ξ / Y +
        q * (1 + q) / 2 * ((G ^ 2 + 2 * G * n + Ξ ^ 2) / Y ^ 2) +
        40 * ((G ^ (2 + δ) + n ^ (2 + δ)) / Y ^ (2 + δ)) := by
      have h1 : 0 ≤ -(q * z) := by nlinarith
      have h2 : 0 ≤ (G ^ 2 + 2 * G * n + Ξ ^ 2) / Y ^ 2 := le_trans (sq_nonneg z) hz2
      have h3 : 0 ≤ q * (1 + q) / 2 := by positivity
      nlinarith [mul_nonneg h3 h2]
    nlinarith [mul_nonneg hYq.le hstuff]

/-- **One-step bound for the transverse correction.** Let `0 ≤ β ≤ 1`, `β ≤ κ`, `0 < η ≤ 1/2`,
`(1 - η) Y ≥ 1`, and let `p, p' ≥ 0` satisfy `p' ≤ ρ p + a Y + b n` and `p' ≤ K Y'`, where
`Y - n ≤ Y'` and `Y' ≥ 0`. Then
`p'^β / (max Y' 1)^κ ≤ (ρ^β p^β + a^β Y^β + b^β n^β) / ((1 - η) Y)^κ + K^β (n / (η Y))^r` for every
`r ≥ 0`. -/
private theorem correction_step_le {Y Y' n p p' ρ a b K β κ η r : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hβκ : β ≤ κ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hY1 : 1 ≤ (1 - η) * Y)
    (hYn : Y - n ≤ Y') (hp : 0 ≤ p) (hp' : 0 ≤ p') (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hK : 0 ≤ K) (hn : 0 ≤ n) (hr : 0 ≤ r)
    (hpp : p' ≤ ρ * p + a * Y + b * n) (hpK : p' ≤ K * Y') :
    p' ^ β / (max Y' 1) ^ κ ≤ (ρ ^ β * p ^ β + a ^ β * Y ^ β + b ^ β * n ^ β) / ((1 - η) * Y) ^ κ +
      K ^ β * (n / (η * Y)) ^ r := by
  have hYpos : 0 < Y := by
    by_contra h; push Not at h; nlinarith
  have hηY : 0 < (1 - η) * Y := by linarith
  have hM1 : 1 ≤ max Y' 1 := le_max_right _ _
  have hMpos : 0 < max Y' 1 := by linarith
  have hfirst : 0 ≤ (ρ ^ β * p ^ β + a ^ β * Y ^ β + b ^ β * n ^ β) / ((1 - η) * Y) ^ κ := by
    positivity
  have hsecond : 0 ≤ K ^ β * (n / (η * Y)) ^ r := by positivity
  rcases le_or_gt ((1 - η) * Y) Y' with h | h
  · have hden : ((1 - η) * Y) ^ κ ≤ (max Y' 1) ^ κ :=
      rpow_le_rpow hηY.le (h.trans (le_max_left _ _)) (hβ0.trans hβκ)
    have hnum : p' ^ β ≤ ρ ^ β * p ^ β + a ^ β * Y ^ β + b ^ β * n ^ β := by
      calc p' ^ β ≤ (ρ * p + a * Y + b * n) ^ β := rpow_le_rpow hp' hpp hβ0
        _ ≤ (ρ * p + a * Y) ^ β + (b * n) ^ β :=
            add_rpow_le_rpow_add' (by positivity) (by positivity) hβ0 hβ1
        _ ≤ (ρ * p) ^ β + (a * Y) ^ β + (b * n) ^ β := by
            have := add_rpow_le_rpow_add' (mul_nonneg hρ hp) (mul_nonneg ha hYpos.le) hβ0 hβ1
            linarith
        _ = ρ ^ β * p ^ β + a ^ β * Y ^ β + b ^ β * n ^ β := by
            rw [mul_rpow hρ hp, mul_rpow ha hYpos.le, mul_rpow hb hn]
    calc p' ^ β / (max Y' 1) ^ κ ≤ p' ^ β / ((1 - η) * Y) ^ κ :=
          div_le_div_of_nonneg_left (rpow_nonneg hp' _) (rpow_pos_of_pos hηY _) hden
      _ ≤ (ρ ^ β * p ^ β + a ^ β * Y ^ β + b ^ β * n ^ β) / ((1 - η) * Y) ^ κ :=
          div_le_div_of_nonneg_right hnum (rpow_nonneg hηY.le _)
      _ ≤ _ := le_add_of_nonneg_right hsecond
  · have hnη : 1 ≤ n / (η * Y) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hpow : 1 ≤ (n / (η * Y)) ^ r := one_le_rpow hnη hr
    have hbound : p' ^ β / (max Y' 1) ^ κ ≤ K ^ β := by
      have h1 : p' ^ β ≤ (K * max Y' 1) ^ β :=
        rpow_le_rpow hp' (hpK.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hK)) hβ0
      rw [mul_rpow hK hMpos.le] at h1
      have h2 : (max Y' 1) ^ β ≤ (max Y' 1) ^ κ := rpow_le_rpow_of_exponent_le hM1 hβκ
      rw [div_le_iff₀ (rpow_pos_of_pos hMpos _)]
      calc p' ^ β ≤ K ^ β * (max Y' 1) ^ β := h1
        _ ≤ K ^ β * (max Y' 1) ^ κ := mul_le_mul_of_nonneg_left h2 (rpow_nonneg hK _)
    have : K ^ β ≤ K ^ β * (n / (η * Y)) ^ r := le_mul_of_one_le_right (rpow_nonneg hK _) hpow
    linarith

/-- Coefficient of `n^(2 + δ')` collected in the first criterion. -/
private noncomputable def cnCoef (lam Ko β η' δ' Y : ℝ) : ℝ :=
  20 / Y ^ (2 + δ') + lam * Ko ^ β / (η' * Y) ^ (2 + δ')

/-- The constant term of the one-step bound in the first criterion. -/
private noncomputable def phi0One (α δ' β γ ρ η' lam Ko ag bx Gup Gmax Y p : ℝ) : ℝ :=
  Gup / Y + Gmax * Y ^ ((1 + α) / 2) / Y ^ 2 + 8 * Gmax ^ (2 + δ') / Y ^ (2 + δ') +
    cnCoef lam Ko β η' δ' Y * (Y ^ ((1 + α) / 2)) ^ (2 + δ') +
    lam * ((ρ ^ β * p ^ β + ag ^ β * Y ^ β + bx ^ β * (Y ^ ((1 + α) / 2)) ^ β) /
      ((1 - η') * Y) ^ γ - p ^ β / Y ^ γ)

/-- The coefficient of `n^(2 + δ)` in the one-step bound in the first criterion. -/
private noncomputable def phi3One (α δ δ' β γ η' lam Ko bx Gmax Y : ℝ) : ℝ :=
  Gmax / (Y ^ 2 * (Y ^ ((1 + α) / 2)) ^ (1 + δ)) +
    cnCoef lam Ko β η' δ' Y / (Y ^ ((1 + α) / 2)) ^ (δ - δ') +
    lam * bx ^ β / (((1 - η') * Y) ^ γ * (Y ^ ((1 + α) / 2)) ^ (2 + δ - β))

/-- **The one-step pointwise bound of the first criterion**, in the form
`ΔW ≤ φ₀ + Ξ / Y - Ξ² / (2 Y²) + φ₃ n^(2+δ)` for `W = log Y + λ p^β / Y^γ`. -/
private theorem step_le_one {α δ δ' β γ ρ η' lam Ko ag bx Gup Gmax : ℝ}
    {Y Y' G Ξ n p p' : ℝ} (hY : 2 ≤ Y) (hYη : 1 ≤ (1 - η') * Y) (hdyn : Y' = Y + G + Ξ)
    (hY' : 0 ≤ Y') (hG : 0 ≤ G) (hGup : G ≤ Gup) (hGmax : G ≤ Gmax) (hΞ : |Ξ| ≤ n)
    (hp : 0 ≤ p) (hp' : 0 ≤ p') (hpp : p' ≤ ρ * p + ag * Y + bx * n) (hpK : p' ≤ Ko * Y')
    (hδ' : 0 ≤ δ') (hδ'1 : δ' ≤ 1) (hδδ' : δ' ≤ δ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hβγ : β ≤ γ)
    (hη0 : 0 < η') (hη1 : η' ≤ 1 / 2) (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ) (hag : 0 ≤ ag)
    (hbx : 0 ≤ bx) (hKo : 0 ≤ Ko) :
    (log (max Y' 1) + lam * (p' ^ β / (max Y' 1) ^ γ)) - (log Y + lam * (p ^ β / Y ^ γ)) ≤
      phi0One α δ' β γ ρ η' lam Ko ag bx Gup Gmax Y p + 1 / Y * Ξ + (-(1 / (2 * Y ^ 2))) * Ξ ^ 2 +
        phi3One α δ δ' β γ η' lam Ko bx Gmax Y * n ^ (2 + δ) := by
  have hYpos : 0 < Y := by linarith
  have hn : 0 ≤ n := (abs_nonneg _).trans hΞ
  have hGm0 : 0 ≤ Gmax := hG.trans hGmax
  set b := Y ^ ((1 + α) / 2) with hb
  have hbpos : 0 < b := rpow_pos_of_pos hYpos _
  set r' := 2 + δ'
  have hYn : Y - n ≤ Y' := by have := neg_abs_le Ξ; linarith
  -- the logarithmic part
  have hlog := log_step_le hY hdyn hY' hG hΞ hδ' hδ'1
  -- the correction
  have hcor := correction_step_le (r := r') hβ0.le hβ1 hβγ hη0 hη1 hYη hYn hp hp' hρ hag hbx
    hKo hn (by positivity) hpp hpK
  -- conversions of the noise powers
  have hc1 := rpow_le_add_div (t := n) (r := 1) (R := 2 + δ) hn hbpos zero_le_one (by linarith)
  have hcr := rpow_le_add_div (t := n) (r := r') (R := 2 + δ) hn hbpos (by positivity)
    (by simp only [r']; linarith)
  have hcβ := rpow_le_add_div (t := n) (r := β) (R := 2 + δ) hn hbpos hβ0.le (by linarith)
  rw [rpow_one, rpow_one] at hc1
  have e1 : 2 + δ - 1 = 1 + δ := by ring
  have e2 : 2 + δ - r' = δ - δ' := by simp only [r']; ring
  rw [e1] at hc1
  rw [e2] at hcr
  -- the individual terms
  have hY2 : 0 < Y ^ 2 := by positivity
  have hYr : 0 < Y ^ r' := rpow_pos_of_pos hYpos _
  have hηYr : 0 < (η' * Y) ^ r' := rpow_pos_of_pos (by positivity) _
  have hηY : 0 < (1 - η') * Y := by linarith
  have hηYγ : 0 < ((1 - η') * Y) ^ γ := rpow_pos_of_pos hηY _
  have t1 : G / Y ≤ Gup / Y := div_le_div_of_nonneg_right hGup hYpos.le
  have t2 : G * n / Y ^ 2 ≤ Gmax * b / Y ^ 2 + Gmax / (Y ^ 2 * b ^ (1 + δ)) * n ^ (2 + δ) := by
    have : G * n ≤ Gmax * (b + n ^ (2 + δ) / b ^ (1 + δ)) :=
      mul_le_mul hGmax hc1 hn hGm0
    calc G * n / Y ^ 2 ≤ Gmax * (b + n ^ (2 + δ) / b ^ (1 + δ)) / Y ^ 2 :=
          div_le_div_of_nonneg_right this hY2.le
      _ = _ := by field_simp
  have t3 : 8 * (G ^ r' + n ^ r') / Y ^ r' + 3 / 2 * (2 * n / Y) ^ r' ≤
      8 * Gmax ^ r' / Y ^ r' + 20 / Y ^ r' * n ^ r' := by
    have hGr : G ^ r' ≤ Gmax ^ r' := rpow_le_rpow hG hGmax (by positivity)
    have h2 : (2 * n / Y) ^ r' ≤ 8 * (n ^ r' / Y ^ r') := by
      rw [div_rpow (by positivity) hYpos.le, mul_rpow (by norm_num) hn, mul_div_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (2 : ℝ) ^ r' ≤ 2 ^ (3 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num)
            (by simp only [r']; linarith)
        _ = 8 := by norm_num
    have : 8 * (G ^ r' + n ^ r') / Y ^ r' ≤ 8 * Gmax ^ r' / Y ^ r' + 8 * (n ^ r' / Y ^ r') := by
      rw [mul_add, add_div, mul_div_assoc (8 : ℝ) (n ^ r')]
      gcongr
    have e : 20 / Y ^ r' * n ^ r' = 20 * (n ^ r' / Y ^ r') := by ring
    rw [e]; nlinarith
  -- the correction, expanded
  set D := ((1 - η') * Y) ^ γ
  have hB : lam * (p' ^ β / (max Y' 1) ^ γ) ≤
      lam * ((ρ ^ β * p ^ β + ag ^ β * Y ^ β + bx ^ β * b ^ β) / D) +
        lam * bx ^ β / (D * b ^ (2 + δ - β)) * n ^ (2 + δ) +
        lam * Ko ^ β / (η' * Y) ^ r' * n ^ r' := by
    have h1 : bx ^ β * n ^ β ≤ bx ^ β * b ^ β + bx ^ β * (n ^ (2 + δ) / b ^ (2 + δ - β)) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hcβ (rpow_nonneg hbx _)
    have h2 : p' ^ β / (max Y' 1) ^ γ ≤
        (ρ ^ β * p ^ β + ag ^ β * Y ^ β + bx ^ β * b ^ β) / D +
          bx ^ β / (D * b ^ (2 + δ - β)) * n ^ (2 + δ) + Ko ^ β / (η' * Y) ^ r' * n ^ r' := by
      refine hcor.trans ?_
      have e1 : Ko ^ β * (n / (η' * Y)) ^ r' = Ko ^ β / (η' * Y) ^ r' * n ^ r' := by
        rw [div_rpow hn (by positivity)]; ring
      have e2 : bx ^ β / (D * b ^ (2 + δ - β)) * n ^ (2 + δ) =
          bx ^ β * (n ^ (2 + δ) / b ^ (2 + δ - β)) / D := by
        field_simp
      rw [e1, e2]
      have : (ρ ^ β * p ^ β + ag ^ β * Y ^ β + bx ^ β * n ^ β) / D ≤
          (ρ ^ β * p ^ β + ag ^ β * Y ^ β + bx ^ β * b ^ β) / D +
            bx ^ β * (n ^ (2 + δ) / b ^ (2 + δ - β)) / D := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hηYγ.le
      linarith
    have := mul_le_mul_of_nonneg_left h2 hlam
    calc lam * (p' ^ β / (max Y' 1) ^ γ) ≤ lam * ((ρ ^ β * p ^ β + ag ^ β * Y ^ β +
          bx ^ β * b ^ β) / D + bx ^ β / (D * b ^ (2 + δ - β)) * n ^ (2 + δ) +
          Ko ^ β / (η' * Y) ^ r' * n ^ r') := this
      _ = _ := by ring
  -- the `n^r'` terms
  set cn := cnCoef lam Ko β η' δ' Y with hcn
  have hcn0 : 0 ≤ cn := by rw [hcn, cnCoef]; positivity
  have hA : cn * n ^ r' ≤ cn * b ^ r' + cn / b ^ (δ - δ') * n ^ (2 + δ) := by
    have := mul_le_mul_of_nonneg_left hcr hcn0
    calc cn * n ^ r' ≤ cn * (b ^ r' + n ^ (2 + δ) / b ^ (δ - δ')) := this
      _ = _ := by ring
  have hcnsplit : 20 / Y ^ r' * n ^ r' + lam * Ko ^ β / (η' * Y) ^ r' * n ^ r' = cn * n ^ r' := by
    rw [hcn, cnCoef]; ring
  -- assemble
  have hfin : log (max Y' 1) - log Y + lam * (p' ^ β / (max Y' 1) ^ γ) - lam * (p ^ β / Y ^ γ) ≤
      (Gup / Y + Gmax * b / Y ^ 2 + 8 * Gmax ^ r' / Y ^ r' + cn * b ^ r' +
        lam * ((ρ ^ β * p ^ β + ag ^ β * Y ^ β + bx ^ β * b ^ β) / D - p ^ β / Y ^ γ)) +
      1 / Y * Ξ + (-(1 / (2 * Y ^ 2))) * Ξ ^ 2 +
      (Gmax / (Y ^ 2 * b ^ (1 + δ)) + cn / b ^ (δ - δ') + lam * bx ^ β / (D * b ^ (2 + δ - β))) *
        n ^ (2 + δ) := by
    have e1 : Ξ / Y = 1 / Y * Ξ := by ring
    have e2 : Ξ ^ 2 / (2 * Y ^ 2) = 1 / (2 * Y ^ 2) * Ξ ^ 2 := by ring
    rw [e1, e2] at hlog
    linarith [hlog, t1, t2, t3, hB, hA, hcnsplit]
  simp only [phi0One, phi3One]
  rw [← hcn]
  linarith [hfin]

end

section

open Matrix Finset Filter Topology

variable {d : ℕ}

private lemma eNorm_nonneg (x : Fin d → ℝ) : 0 ≤ eNorm d x := Real.sqrt_nonneg _

private lemma abs_apply_le_eNorm (x : Fin d → ℝ) (i : Fin d) : |x i| ≤ eNorm d x := by
  rw [eNorm, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (single_le_sum (f := fun i => x i ^ 2) (fun j _ => sq_nonneg _)
    (mem_univ i))

private lemma eNorm_le_sum_abs (x : Fin d → ℝ) : eNorm d x ≤ ∑ i, |x i| := by
  rw [eNorm, Real.sqrt_le_left (sum_nonneg fun i _ => abs_nonneg _)]
  calc ∑ i, x i ^ 2 = ∑ i, |x i| ^ 2 := by simp [sq_abs]
    _ ≤ (∑ i, |x i|) ^ 2 := sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _

private lemma abs_dotProduct_le (x y : Fin d → ℝ) : |x ⬝ᵥ y| ≤ eNorm d x * eNorm d y := by
  rw [eNorm, eNorm, ← Real.sqrt_mul (sum_nonneg fun i _ => sq_nonneg _), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by simpa [dotProduct] using sum_mul_sq_le_sq_mul_sq univ x y)

private lemma eNorm_add_le (x y : Fin d → ℝ) : eNorm d (x + y) ≤ eNorm d x + eNorm d y := by
  rw [eNorm, Real.sqrt_le_left (add_nonneg (eNorm_nonneg x) (eNorm_nonneg y))]
  have hx : Real.sqrt (∑ i, x i ^ 2) ^ 2 = ∑ i, x i ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg (x i))
  have hy : Real.sqrt (∑ i, y i ^ 2) ^ 2 = ∑ i, y i ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg (y i))
  have hxy : ∑ i, x i * y i ≤ eNorm d x * eNorm d y := (le_abs_self _).trans (abs_dotProduct_le x y)
  calc ∑ i, (x + y) i ^ 2 = ∑ i, x i ^ 2 + 2 * ∑ i, x i * y i + ∑ i, y i ^ 2 := by
        simp only [Pi.add_apply, add_sq, sum_add_distrib, mul_sum]; ring_nf
    _ ≤ eNorm d x ^ 2 + 2 * (eNorm d x * eNorm d y) + eNorm d y ^ 2 := by
        rw [eNorm, eNorm, hx, hy]; rw [eNorm, eNorm] at hxy; linarith
    _ = (eNorm d x + eNorm d y) ^ 2 := by ring

private lemma eNorm_smul (c : ℝ) (x : Fin d → ℝ) : eNorm d (c • x) = |c| * eNorm d x := by
  rw [eNorm, eNorm, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  simp [mul_pow, mul_sum]

private lemma eNorm_neg (x : Fin d → ℝ) : eNorm d (-x) = eNorm d x := by
  simpa using eNorm_smul (-1) x

private lemma eNorm_sub_le (x y : Fin d → ℝ) : eNorm d (x - y) ≤ eNorm d x + eNorm d y := by
  simpa [sub_eq_add_neg, eNorm_neg] using eNorm_add_le x (-y)

/-- Sum of the absolute values of the entries. -/
private noncomputable def absSum (A : Matrix (Fin d) (Fin d) ℝ) : ℝ := ∑ i, ∑ j, |A i j|

private lemma absSum_nonneg (A : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ absSum A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

private lemma eNorm_vecMul_le (x : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    eNorm d (x ᵥ* A) ≤ absSum A * eNorm d x := by
  refine (eNorm_le_sum_abs _).trans ?_
  calc ∑ j, |(x ᵥ* A) j| ≤ ∑ j, ∑ i, |x i| * |A i j| := by
        refine sum_le_sum fun j _ => ?_
        simp only [vecMul, dotProduct]
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp [abs_mul]
    _ ≤ ∑ j, ∑ i, eNorm d x * |A i j| := by
        gcongr with j _ i _; exact abs_apply_le_eNorm x i
    _ = absSum A * eNorm d x := by
        rw [absSum, sum_comm, mul_comm, mul_sum]
        refine sum_congr rfl fun i _ => by rw [mul_sum]

/-- On the nonnegative orthant, `eNorm d x ≤ (x ⬝ᵥ u) / m` when every `u i ≥ m > 0`. -/
private lemma eNorm_le_dotProduct_div {x u : Fin d → ℝ} {m : ℝ} (hm : 0 < m) (hx : ∀ i, 0 ≤ x i)
    (hu : ∀ i, m ≤ u i) : eNorm d x ≤ (x ⬝ᵥ u) / m := by
  rw [le_div_iff₀ hm]
  calc eNorm d x * m ≤ (∑ i, |x i|) * m := mul_le_mul_of_nonneg_right (eNorm_le_sum_abs x) hm.le
    _ = ∑ i, x i * m := by rw [sum_mul]; simp [abs_of_nonneg (hx _)]
    _ ≤ ∑ i, x i * u i := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i) (hx i)
    _ = x ⬝ᵥ u := rfl

/-- **Powers of a primitive matrix converge to the Perron projection.** If `M` is primitive
with positive right and left eigenvectors `u`, `v` at eigenvalue `1` normalized by `v ⬝ᵥ u = 1`,
then `(M ^ n) i j → u i * v j`; here in the form: for every `ε > 0` some positive power is within
`ε` entrywise. -/
private theorem exists_pow_sub_le {M : Matrix (Fin d) (Fin d) ℝ} (hprim : M.IsPrimitive)
    (hM : ∀ i j, 0 ≤ M i j) {u v : Fin d → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hMu : M *ᵥ u = u)
    (hvM : v ᵥ* M = v) (huv : v ⬝ᵥ u = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, 0 < n ∧ ∀ i j, |(M ^ n) i j - u i * v j| ≤ ε := by
  set D : Matrix (Fin d) (Fin d) ℝ := diagonal u
  set Dinv : Matrix (Fin d) (Fin d) ℝ := diagonal fun i => (u i)⁻¹
  set Q := Dinv * M * D
  have hDD : D * Dinv = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (hu i).ne'
  have hQpow : ∀ k : ℕ, Q ^ k = Dinv * M ^ k * D := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, mul_one, diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i; exact (inv_mul_cancel₀ (hu i).ne').symm
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Q]
      calc Dinv * M ^ k * D * (Dinv * M * D) = Dinv * M ^ k * (D * Dinv) * M * D := by
            simp only [Matrix.mul_assoc]
        _ = Dinv * (M ^ k * M) * D := by rw [hDD]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hQent : ∀ (k : ℕ) i j, (Q ^ k) i j = (u i)⁻¹ * (M ^ k) i j * u j := by
    intro k i j
    rw [hQpow]
    simp [Dinv, D, diagonal_mul, mul_diagonal]
  have hQstoch : Q ∈ rowStochastic ℝ (Fin d) := by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · have := hQent 1 i j
      rw [pow_one, pow_one] at this
      rw [this]
      exact mul_nonneg (mul_nonneg (inv_nonneg.2 (hu i).le) (hM i j)) (hu j).le
    · have h1 : ∀ j, Q i j = (u i)⁻¹ * (M i j * u j) := fun j => by
        have := hQent 1 i j; rw [pow_one, pow_one] at this; rw [this]; ring
      simp only [h1, ← mul_sum]
      have : ∑ j, M i j * u j = u i := congrFun hMu i
      rw [this, inv_mul_cancel₀ (hu i).ne']
  have hQprim : Q.IsPrimitive := by
    obtain ⟨k, hk, hpos⟩ := hprim.exists_pos_pow
    refine ⟨fun i j => hQstoch.1 i j, k, hk, fun i j => ?_⟩
    rw [hQent]
    exact mul_pos (mul_pos (inv_pos.2 (hu i)) (hpos i j)) (hu j)
  set π : Fin d → ℝ := fun j => v j * u j
  have hπ0 : ∀ j, 0 ≤ π j := fun j => (mul_pos (hv j) (hu j)).le
  have hπ1 : ∑ j, π j = 1 := by rw [← huv]; rfl
  have hstat : π ᵥ* Q = π := by
    funext j
    have h1 : ∀ i, Q i j = (u i)⁻¹ * M i j * u j := fun i => by
      have := hQent 1 i j; rw [pow_one, pow_one] at this; exact this
    simp only [vecMul, dotProduct, h1, π]
    have : ∀ i, v i * u i * ((u i)⁻¹ * M i j * u j) = v i * M i j * u j := fun i => by
      field_simp [(hu i).ne']
    simp only [this, ← sum_mul]
    have : ∑ i, v i * M i j = v j := congrFun hvM j
    rw [this]
  obtain ⟨C, α, hα0, hα1, hC⟩ :=
    MathlibExt.Probability.FiniteMarkovChainConvergence.exists_tvDist_pow_le hQstoch hQprim hπ0
      hπ1 hstat
  set R : ℝ := ∑ i, ∑ j, u i / u j
  have hR : ∀ i j, u i / u j ≤ R := fun i j =>
    (single_le_sum (f := fun j => u i / u j) (fun j _ => (div_pos (hu i) (hu j)).le)
      (mem_univ j)).trans (single_le_sum (f := fun i => ∑ j, u i / u j)
      (fun i _ => sum_nonneg fun j _ => (div_pos (hu i) (hu j)).le) (mem_univ i))
  have hbound : ∀ n i j, |(M ^ n) i j - u i * v j| ≤ R * (2 * (C * α ^ n)) := by
    intro n i j
    have hent : (M ^ n) i j - u i * v j = u i / u j * ((Q ^ n) i j - π j) := by
      rw [hQent]; simp only [π]; field_simp [(hu i).ne', (hu j).ne']
    have htv : |(Q ^ n) i j - π j| ≤ 2 * (C * α ^ n) := by
      have := hC n i
      rw [MathlibExt.Probability.MarkovMixing.tvDist] at this
      have hs : |(Q ^ n) i j - π j| ≤ ∑ y, |(Q ^ n) i y - π y| :=
        single_le_sum (f := fun y => |(Q ^ n) i y - π y|) (fun y _ => abs_nonneg _) (mem_univ j)
      linarith
    rw [hent, abs_mul, abs_of_pos (div_pos (hu i) (hu j))]
    exact mul_le_mul (hR i j) htv (abs_nonneg _) ((div_pos (hu i) (hu j)).le.trans (hR i j))
  have hlim : Tendsto (fun n : ℕ => R * (2 * (C * α ^ n))) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).const_mul C
    simpa using (this.const_mul 2).const_mul R
  obtain ⟨n, hn1, hn⟩ := ((eventually_ge_atTop 1).and
    (hlim.eventually (ge_mem_nhds hε))).exists
  exact ⟨n, hn1, fun i j => (hbound n i j).trans hn⟩

private lemma continuous_eNorm : Continuous (eNorm d) := by
  unfold eNorm
  fun_prop

private lemma eNorm_eq_one_of_dotProduct_self {u : Fin d → ℝ} (huu : u ⬝ᵥ u = 1) :
    eNorm d u = 1 := by
  rw [eNorm, ← Real.sqrt_one, ← huu]
  congr 1
  simp [dotProduct, sq]

/-- The component of `x` transverse to the Perron direction: `x - (x ⬝ᵥ u) • v`. -/
private def tr (u v x : Fin d → ℝ) : Fin d → ℝ := x - (x ⬝ᵥ u) • v

private lemma tr_dotProduct {u v : Fin d → ℝ} (huv : v ⬝ᵥ u = 1) (x : Fin d → ℝ) :
    tr u v x ⬝ᵥ u = 0 := by
  simp [tr, sub_dotProduct, smul_dotProduct, huv]

private lemma tr_add (u v x y : Fin d → ℝ) : tr u v (x + y) = tr u v x + tr u v y := by
  simp only [tr, add_dotProduct, add_smul]; abel

private lemma tr_vecMul {M : Matrix (Fin d) (Fin d) ℝ} {u v : Fin d → ℝ} (hMu : M *ᵥ u = u)
    (hvM : v ᵥ* M = v) (x : Fin d → ℝ) : tr u v (x ᵥ* M) = tr u v x ᵥ* M := by
  simp only [tr, sub_vecMul, smul_vecMul, hvM]
  rw [← dotProduct_mulVec, hMu]

private lemma eNorm_tr_le {u v : Fin d → ℝ} (huu : u ⬝ᵥ u = 1) (x : Fin d → ℝ) :
    eNorm d (tr u v x) ≤ (1 + eNorm d v) * eNorm d x := by
  have h1 := eNorm_sub_le x ((x ⬝ᵥ u) • v)
  rw [eNorm_smul] at h1
  have h2 : |x ⬝ᵥ u| ≤ eNorm d x := by
    simpa [eNorm_eq_one_of_dotProduct_self huu] using abs_dotProduct_le x u
  have := mul_le_mul_of_nonneg_right h2 (eNorm_nonneg v)
  simp only [tr]; nlinarith [eNorm_nonneg x, eNorm_nonneg v]

/-- **Contraction transverse to the Perron direction.** Some positive power of `M` halves the
Euclidean norm of every vector orthogonal to `u`. -/
private theorem exists_pow_contraction {M : Matrix (Fin d) (Fin d) ℝ} (hprim : M.IsPrimitive)
    (hM : ∀ i j, 0 ≤ M i j) {u v : Fin d → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hMu : M *ᵥ u = u)
    (hvM : v ᵥ* M = v) (huv : v ⬝ᵥ u = 1) :
    ∃ m, 0 < m ∧ ∀ y : Fin d → ℝ, y ⬝ᵥ u = 0 → eNorm d (y ᵥ* M ^ m) ≤ eNorm d y / 2 := by
  set ε : ℝ := 1 / (2 * ((d : ℝ) ^ 2 + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨m, hm, hent⟩ := exists_pow_sub_le hprim hM hu hv hMu hvM huv hε
  refine ⟨m, hm, fun y hy => ?_⟩
  set E : Matrix (Fin d) (Fin d) ℝ := M ^ m - Matrix.of fun i j => u i * v j
  have hyE : y ᵥ* M ^ m = y ᵥ* E := by
    have : y ᵥ* (Matrix.of fun i j => u i * v j) = 0 := by
      funext j
      simp only [vecMul, dotProduct, of_apply, Pi.zero_apply]
      simp_rw [← mul_assoc, ← sum_mul]
      have : ∑ i, y i * u i = 0 := hy
      rw [this, zero_mul]
    rw [vecMul_sub, this, sub_zero]
  have hE : absSum E ≤ 1 / 2 := by
    calc absSum E ≤ ∑ _i : Fin d, ∑ _j : Fin d, ε :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => by
            simpa [E] using hent i j
      _ = (d : ℝ) ^ 2 * ε := by simp [sq, mul_assoc]
      _ ≤ 1 / 2 := by
          simp only [ε]
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  rw [hyE]
  calc eNorm d (y ᵥ* E) ≤ absSum E * eNorm d y := eNorm_vecMul_le y E
    _ ≤ 1 / 2 * eNorm d y := mul_le_mul_of_nonneg_right hE (eNorm_nonneg y)
    _ = eNorm d y / 2 := by ring

/-- **An adapted gauge transverse to the Perron direction.** There is a continuous seminorm-like
function `P`, comparable to the Euclidean norm, in which `M` is a strict contraction on the
vectors orthogonal to `u`. -/
private theorem exists_transverse_gauge {M : Matrix (Fin d) (Fin d) ℝ} (hprim : M.IsPrimitive)
    (hM : ∀ i j, 0 ≤ M i j) {u v : Fin d → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hMu : M *ᵥ u = u)
    (hvM : v ᵥ* M = v) (huv : v ⬝ᵥ u = 1) :
    ∃ (P : (Fin d → ℝ) → ℝ) (ρ K : ℝ), 0 ≤ ρ ∧ ρ < 1 ∧ 0 < K ∧ Continuous P ∧
      (∀ y, eNorm d y ≤ P y) ∧ (∀ y, P y ≤ K * eNorm d y) ∧
      (∀ y z, P (y + z) ≤ P y + P z) ∧ (∀ (c : ℝ) y, P (c • y) = |c| * P y) ∧
      (∀ y, y ⬝ᵥ u = 0 → P (y ᵥ* M) ≤ ρ * P y) := by
  obtain ⟨m, hm, hcon⟩ := exists_pow_contraction hprim hM hu hv hMu hvM huv
  set P : (Fin d → ℝ) → ℝ := fun y => ∑ j ∈ range m, eNorm d (y ᵥ* M ^ j)
  set Kp : ℝ := ∑ j ∈ range m, absSum (M ^ j)
  have hKp : 0 ≤ Kp := sum_nonneg fun j _ => absSum_nonneg _
  have hle : ∀ y, eNorm d y ≤ P y := fun y => by
    have := single_le_sum (f := fun j => eNorm d (y ᵥ* M ^ j)) (fun j _ => eNorm_nonneg _)
      (mem_range.2 hm)
    simpa using this
  have hPK : ∀ y, P y ≤ Kp * eNorm d y := fun y => by
    simp only [P, Kp, sum_mul]
    exact sum_le_sum fun j _ => eNorm_vecMul_le y _
  refine ⟨P, 1 - 1 / (2 * (Kp + 1)), Kp + 1, ?_, ?_, by linarith, ?_, hle, ?_, ?_, ?_, ?_⟩
  · have : 1 / (2 * (Kp + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  · have : 0 < 1 / (2 * (Kp + 1)) := by positivity
    linarith
  · exact continuous_finsetSum _ fun j _ => continuous_eNorm.comp (Continuous.matrix_vecMul
      continuous_id continuous_const)
  · intro y; nlinarith [hPK y, eNorm_nonneg y]
  · intro y z
    simp only [P, add_vecMul, ← sum_add_distrib]
    exact sum_le_sum fun j _ => eNorm_add_le _ _
  · intro c y
    simp only [P, smul_vecMul, eNorm_smul, mul_sum]
  · intro y hy
    have hshift : P (y ᵥ* M) = P y + eNorm d (y ᵥ* M ^ m) - eNorm d y := by
      have h1 := sum_range_succ' (fun j => eNorm d (y ᵥ* M ^ j)) m
      have h2 := sum_range_succ (fun j => eNorm d (y ᵥ* M ^ j)) m
      simp only [pow_zero, vecMul_one] at h1
      have h3 : P (y ᵥ* M) = ∑ j ∈ range m, eNorm d (y ᵥ* M ^ (j + 1)) := by
        simp only [P, vecMul_vecMul, pow_succ']
      rw [h3]; simp only [P]; linarith
    have hc := hcon y hy
    have hy' : P y / (Kp + 1) ≤ eNorm d y := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [hPK y, eNorm_nonneg y]
    rw [hshift]
    have : 1 / (2 * (Kp + 1)) * P y = P y / (Kp + 1) / 2 := by field_simp
    nlinarith

end

section

open MeasureTheory Set
open scoped ENNReal

variable {Ω : Type*} {F m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- Weights measurable for `F` can be moved across a conditional Lebesgue expectation. -/
private theorem lintegral_mul_condLExp (hF : F ≤ m0) [SigmaFinite (μ.trim hF)]
    {w f : Ω → ℝ≥0∞} (hw : Measurable[F] w) (hf : AEMeasurable f μ) :
    ∫⁻ ω, w ω * f ω ∂μ = ∫⁻ ω, w ω * μ⁻[f | F] ω ∂μ := by
  have hc : Measurable (μ⁻[f | F]) := (measurable_condLExp F μ f).mono hF le_rfl
  have heq : (μ.withDensity f).trim hF = (μ.withDensity (μ⁻[f | F])).trim hF := by
    refine @Measure.ext _ F _ _ fun s hs => ?_
    rw [trim_measurableSet_eq hF hs, trim_measurableSet_eq hF hs, withDensity_apply _ (hF s hs),
      withDensity_apply _ (hF s hs), setLIntegral_condLExp (hm := hF) μ f hs]
  have hw' : Measurable w := hw.mono hF le_rfl
  calc ∫⁻ ω, w ω * f ω ∂μ = ∫⁻ ω, w ω ∂(μ.withDensity f) := by
        rw [lintegral_withDensity_eq_lintegral_mul₀ hf hw'.aemeasurable]
        simp only [Pi.mul_apply, mul_comm]
    _ = ∫⁻ ω, w ω ∂((μ.withDensity f).trim hF) := (lintegral_trim hF hw).symm
    _ = ∫⁻ ω, w ω ∂((μ.withDensity (μ⁻[f | F])).trim hF) := by rw [heq]
    _ = ∫⁻ ω, w ω ∂(μ.withDensity (μ⁻[f | F])) := lintegral_trim hF hw
    _ = ∫⁻ ω, w ω * μ⁻[f | F] ω ∂μ := by
        rw [lintegral_withDensity_eq_lintegral_mul₀ hc.aemeasurable hw'.aemeasurable]
        simp only [Pi.mul_apply, mul_comm]

/-- **Integrating a nonnegative variable against a weight, given a conditional bound.** If
`μ⁻[f | F] ≤ g` almost everywhere, `w ≥ 0` is `F`-measurable and `w g ≤ C` on an `F`-measurable set
`B`, then `w f` is integrable on `B` and `∫_B w f ≤ ∫_B w g`. -/
private theorem integrableOn_and_setIntegral_mul_le [IsFiniteMeasure μ]
    (hF : F ≤ m0) {w f g : Ω → ℝ} {B : Set Ω} {C : ℝ} (hB : MeasurableSet[F] B)
    (hw : StronglyMeasurable[F] w) (hw0 : ∀ ω, 0 ≤ w ω) (hf : AEStronglyMeasurable f μ)
    (hf0 : ∀ ω, 0 ≤ f ω) (hg : AEStronglyMeasurable g μ) (hg0 : ∀ ω, 0 ≤ g ω)
    (hfg : ∀ᵐ ω ∂μ, μ⁻[fun ω => ENNReal.ofReal (f ω) | F] ω ≤ ENNReal.ofReal (g ω))
    (hC : ∀ ω ∈ B, w ω * g ω ≤ C) :
    IntegrableOn (fun ω => w ω * f ω) B μ ∧ IntegrableOn (fun ω => w ω * g ω) B μ ∧
      ∫ ω in B, w ω * f ω ∂μ ≤ ∫ ω in B, w ω * g ω ∂μ := by
  have hBm : MeasurableSet B := hF _ hB
  set W : Ω → ℝ≥0∞ := B.indicator fun ω => ENNReal.ofReal (w ω)
  have hW : Measurable[F] W := (hw.measurable.ennreal_ofReal).indicator hB
  have hwm : AEStronglyMeasurable w μ := (hw.mono hF).aestronglyMeasurable
  have hfg' : AEStronglyMeasurable (fun ω => w ω * f ω) μ := hwm.mul hf
  have hgg' : AEStronglyMeasurable (fun ω => w ω * g ω) μ := hwm.mul hg
  have hlf : ∫⁻ ω in B, ENNReal.ofReal (w ω * f ω) ∂μ =
      ∫⁻ ω, W ω * ENNReal.ofReal (f ω) ∂μ := by
    rw [← lintegral_indicator hBm]
    congr 1; funext ω
    by_cases h : ω ∈ B <;> simp [W, h, ENNReal.ofReal_mul (hw0 ω)]
  have hlg : ∫⁻ ω in B, ENNReal.ofReal (w ω * g ω) ∂μ =
      ∫⁻ ω, W ω * ENNReal.ofReal (g ω) ∂μ := by
    rw [← lintegral_indicator hBm]
    congr 1; funext ω
    by_cases h : ω ∈ B <;> simp [W, h, ENNReal.ofReal_mul (hw0 ω)]
  have hle : ∫⁻ ω in B, ENNReal.ofReal (w ω * f ω) ∂μ ≤
      ∫⁻ ω in B, ENNReal.ofReal (w ω * g ω) ∂μ := by
    rw [hlf, hlg, lintegral_mul_condLExp hF hW hf.aemeasurable.ennreal_ofReal]
    exact lintegral_mono_ae (hfg.mono fun ω h => mul_le_mul_right h _)
  have hfinC : ∫⁻ ω in B, ENNReal.ofReal (w ω * g ω) ∂μ ≤ ENNReal.ofReal C * μ B := by
    calc ∫⁻ ω in B, ENNReal.ofReal (w ω * g ω) ∂μ ≤ ∫⁻ _ in B, ENNReal.ofReal C ∂μ :=
          setLIntegral_mono measurable_const fun ω hω => ENNReal.ofReal_le_ofReal (hC ω hω)
      _ = ENNReal.ofReal C * μ B := by rw [setLIntegral_const]
  have hfin : ∫⁻ ω in B, ENNReal.ofReal (w ω * g ω) ∂μ < ∞ :=
    lt_of_le_of_lt hfinC (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
  have hIg : IntegrableOn (fun ω => w ω * g ω) B μ := by
    refine ⟨hgg'.restrict, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => mul_nonneg (hw0 ω) (hg0 ω))]
    exact hfin
  have hIf : IntegrableOn (fun ω => w ω * f ω) B μ := by
    refine ⟨hfg'.restrict, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => mul_nonneg (hw0 ω) (hf0 ω))]
    exact lt_of_le_of_lt hle hfin
  refine ⟨hIf, hIg, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => mul_nonneg (hw0 ω) (hf0 ω))
      hfg'.restrict,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => mul_nonneg (hw0 ω) (hg0 ω))
      hgg'.restrict]
  exact ENNReal.toReal_mono hfin.ne hle

/-- Weighted mean zero: if `μ[Ξ | F] = 0` and `w` is bounded and `F`-measurable, then
`∫_B w Ξ = 0` for every `F`-measurable `B`. -/
private theorem setIntegral_mul_eq_zero [IsFiniteMeasure μ] (hF : F ≤ m0)
    {w Ξ : Ω → ℝ} {B : Set Ω} {C : ℝ} (hB : MeasurableSet[F] B) (hw : StronglyMeasurable[F] w)
    (hwC : ∀ ω ∈ B, |w ω| ≤ C) (hΞ : Integrable Ξ μ) (hmean : μ[Ξ | F] =ᵐ[μ] 0) :
    IntegrableOn (fun ω => w ω * Ξ ω) B μ ∧ ∫ ω in B, w ω * Ξ ω ∂μ = 0 := by
  have hBm : MeasurableSet B := hF _ hB
  set ψ : Ω → ℝ := B.indicator w
  have hψ : StronglyMeasurable[F] ψ := hw.indicator hB
  have hψC : ∀ ω, ‖ψ ω‖ ≤ max C 0 := fun ω => by
    by_cases h : ω ∈ B
    · simp only [ψ, indicator_of_mem h, Real.norm_eq_abs]; exact (hwC ω h).trans (le_max_left _ _)
    · simp [ψ, h]
  have hψΞ : Integrable (fun ω => ψ ω * Ξ ω) μ :=
    hΞ.bdd_mul (hψ.mono hF).aestronglyMeasurable (Filter.Eventually.of_forall hψC)
  have hrw : (fun ω => ψ ω * Ξ ω) = B.indicator fun ω => w ω * Ξ ω := by
    funext ω; by_cases h : ω ∈ B <;> simp [ψ, h]
  have hint : IntegrableOn (fun ω => w ω * Ξ ω) B μ := by
    rw [← integrable_indicator_iff hBm, ← hrw]; exact hψΞ
  refine ⟨hint, ?_⟩
  rw [← integral_indicator hBm, ← hrw, ← integral_condExp hF]
  have := condExp_mul_of_stronglyMeasurable_left hψ hψΞ hΞ
  rw [show (fun ω => ψ ω * Ξ ω) = ψ * Ξ from rfl, integral_congr_ae this]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hmean] with ω h
  simp [h]

/-- Equality version of `integrableOn_and_setIntegral_mul_le`. -/
private theorem integrableOn_and_setIntegral_mul_eq [IsFiniteMeasure μ]
    (hF : F ≤ m0) {w f g : Ω → ℝ} {B : Set Ω} {C : ℝ} (hB : MeasurableSet[F] B)
    (hw : StronglyMeasurable[F] w) (hw0 : ∀ ω, 0 ≤ w ω) (hf : AEStronglyMeasurable f μ)
    (hf0 : ∀ ω, 0 ≤ f ω) (hg : AEStronglyMeasurable g μ) (hg0 : ∀ ω, 0 ≤ g ω)
    (hfg : ∀ᵐ ω ∂μ, μ⁻[fun ω => ENNReal.ofReal (f ω) | F] ω = ENNReal.ofReal (g ω))
    (hC : ∀ ω ∈ B, w ω * g ω ≤ C) :
    IntegrableOn (fun ω => w ω * f ω) B μ ∧ IntegrableOn (fun ω => w ω * g ω) B μ ∧
      ∫ ω in B, w ω * f ω ∂μ = ∫ ω in B, w ω * g ω ∂μ := by
  obtain ⟨hIf, hIg, hle⟩ := integrableOn_and_setIntegral_mul_le hF hB hw hw0 hf hf0 hg hg0
    (hfg.mono fun ω h => h.le) hC
  refine ⟨hIf, hIg, le_antisymm hle ?_⟩
  have hBm : MeasurableSet B := hF _ hB
  set W : Ω → ℝ≥0∞ := B.indicator fun ω => ENNReal.ofReal (w ω)
  have hW : Measurable[F] W := (hw.measurable.ennreal_ofReal).indicator hB
  have hwm : AEStronglyMeasurable w μ := (hw.mono hF).aestronglyMeasurable
  have hlf : ∫⁻ ω in B, ENNReal.ofReal (w ω * f ω) ∂μ =
      ∫⁻ ω, W ω * ENNReal.ofReal (f ω) ∂μ := by
    rw [← lintegral_indicator hBm]
    congr 1; funext ω
    by_cases h : ω ∈ B <;> simp [W, h, ENNReal.ofReal_mul (hw0 ω)]
  have hlg : ∫⁻ ω in B, ENNReal.ofReal (w ω * g ω) ∂μ =
      ∫⁻ ω, W ω * ENNReal.ofReal (g ω) ∂μ := by
    rw [← lintegral_indicator hBm]
    congr 1; funext ω
    by_cases h : ω ∈ B <;> simp [W, h, ENNReal.ofReal_mul (hw0 ω)]
  have heq : ∫⁻ ω in B, ENNReal.ofReal (w ω * f ω) ∂μ =
      ∫⁻ ω in B, ENNReal.ofReal (w ω * g ω) ∂μ := by
    rw [hlf, hlg, lintegral_mul_condLExp hF hW hf.aemeasurable.ennreal_ofReal]
    exact lintegral_congr_ae (hfg.mono fun ω h => by simp only [h])
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => mul_nonneg (hw0 ω) (hf0 ω))
      (hwm.mul hf).restrict,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => mul_nonneg (hw0 ω) (hg0 ω))
      (hwm.mul hg).restrict, heq]

/-- **From a pointwise one-step bound to an integrated one.** Suppose that on an `F`-measurable
set `B` a variable `Δ` satisfies `Δ ≤ φ₀ + φ₁ Ξ + φ₂ Ξ² + φ₃ Q` with `F`-measurable coefficients,
where `Ξ` has conditional mean zero, conditional second moment `S`, and `Q ≥ 0` has conditional
mean at most `T`. If `φ₀ + φ₂ S + φ₃ T ≤ 0` on `B` (and the obvious integrability bounds hold),
then `Δ` is integrable on `B` with `∫_B Δ ≤ 0`. -/
private theorem integrableOn_and_setIntegral_le_zero [IsFiniteMeasure μ] (hF : F ≤ m0)
    {Ξ Q S T Δ L φ0 φ1 φ2 φ3 : Ω → ℝ} {B : Set Ω} {C : ℝ} (hB : MeasurableSet[F] B)
    (hΞ : Integrable Ξ μ) (hQm : AEStronglyMeasurable Q μ) (hQ0 : ∀ ω, 0 ≤ Q ω)
    (hSm : AEStronglyMeasurable S μ) (hS0 : ∀ ω, 0 ≤ S ω)
    (hTm : AEStronglyMeasurable T μ) (hT0 : ∀ ω, 0 ≤ T ω)
    (hmean : μ[Ξ | F] =ᵐ[μ] 0)
    (hvar : ∀ᵐ ω ∂μ, μ⁻[fun ω => ENNReal.ofReal (Ξ ω ^ 2) | F] ω = ENNReal.ofReal (S ω))
    (hmom : ∀ᵐ ω ∂μ, μ⁻[fun ω => ENNReal.ofReal (Q ω) | F] ω ≤ ENNReal.ofReal (T ω))
    (hφ0 : StronglyMeasurable[F] φ0) (hφ1 : StronglyMeasurable[F] φ1)
    (hφ2 : StronglyMeasurable[F] φ2) (hφ3 : StronglyMeasurable[F] φ3)
    (hb0 : ∀ ω ∈ B, |φ0 ω| ≤ C) (hb1 : ∀ ω ∈ B, |φ1 ω| ≤ C) (hb2 : ∀ ω ∈ B, |φ2 ω| * S ω ≤ C)
    (hb3 : ∀ ω ∈ B, φ3 ω * T ω ≤ C) (hφ30 : ∀ ω, 0 ≤ φ3 ω)
    (hΔm : AEStronglyMeasurable Δ μ) (hL : IntegrableOn L B μ) (hLΔ : ∀ ω ∈ B, L ω ≤ Δ ω)
    (hpt : ∀ ω ∈ B, Δ ω ≤ φ0 ω + φ1 ω * Ξ ω + φ2 ω * Ξ ω ^ 2 + φ3 ω * Q ω)
    (hneg : ∀ ω ∈ B, φ0 ω + φ2 ω * S ω + φ3 ω * T ω ≤ 0) :
    IntegrableOn Δ B μ ∧ ∫ ω in B, Δ ω ∂μ ≤ 0 := by
  have hBm : MeasurableSet B := hF _ hB
  have hΞm := hΞ.aestronglyMeasurable
  -- the constant term
  have i0 : IntegrableOn φ0 B μ := by
    refine Integrable.mono' (integrable_const C) (hφ0.mono hF).aestronglyMeasurable.restrict
      ((ae_restrict_iff' hBm).2 (Filter.Eventually.of_forall fun ω hω => ?_))
    rw [Real.norm_eq_abs]; exact hb0 ω hω
  -- the linear term
  obtain ⟨i1, e1⟩ := setIntegral_mul_eq_zero hF hB hφ1 hb1 hΞ hmean
  -- the quadratic term, split into positive and negative parts of `φ₂`
  set wp : Ω → ℝ := fun ω => max (φ2 ω) 0
  set wn : Ω → ℝ := fun ω => max (-φ2 ω) 0
  have hwp : StronglyMeasurable[F] wp :=
    (continuous_id.max continuous_const).comp_stronglyMeasurable hφ2
  have hwn : StronglyMeasurable[F] wn :=
    (continuous_neg.max continuous_const).comp_stronglyMeasurable hφ2
  have hwpS : ∀ ω ∈ B, wp ω * S ω ≤ C := fun ω hω =>
    (mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (hS0 ω)).trans (hb2 ω hω)
  have hwnS : ∀ ω ∈ B, wn ω * S ω ≤ C := fun ω hω =>
    (mul_le_mul_of_nonneg_right (max_le (neg_le_abs _) (abs_nonneg _)) (hS0 ω)).trans (hb2 ω hω)
  have hΞ2 : AEStronglyMeasurable (fun ω => Ξ ω ^ 2) μ := hΞm.pow 2
  obtain ⟨ip, ipS, ep⟩ := integrableOn_and_setIntegral_mul_eq hF hB hwp (fun ω => le_max_right _ _)
    hΞ2 (fun ω => sq_nonneg _) hSm hS0 hvar hwpS
  obtain ⟨inn, inS, en⟩ := integrableOn_and_setIntegral_mul_eq hF hB hwn (fun ω => le_max_right _ _)
    hΞ2 (fun ω => sq_nonneg _) hSm hS0 hvar hwnS
  have hsplit : ∀ ω, φ2 ω = wp ω - wn ω := fun ω => by
    simp only [wp, wn]; rcases le_total 0 (φ2 ω) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have i2 : IntegrableOn (fun ω => φ2 ω * Ξ ω ^ 2) B μ := by
    have := ip.sub inn
    refine this.congr_fun (fun ω _ => ?_) hBm
    simp only [Pi.sub_apply, hsplit ω]; ring
  have i2S : IntegrableOn (fun ω => φ2 ω * S ω) B μ := by
    have := ipS.sub inS
    refine this.congr_fun (fun ω _ => ?_) hBm
    simp only [Pi.sub_apply, hsplit ω]; ring
  have e2 : ∫ ω in B, φ2 ω * Ξ ω ^ 2 ∂μ = ∫ ω in B, φ2 ω * S ω ∂μ := by
    have h1 : ∫ ω in B, φ2 ω * Ξ ω ^ 2 ∂μ =
        ∫ ω in B, wp ω * Ξ ω ^ 2 ∂μ - ∫ ω in B, wn ω * Ξ ω ^ 2 ∂μ := by
      rw [← integral_sub ip inn]; congr 1; funext ω; simp only [hsplit ω]; ring
    have h2 : ∫ ω in B, φ2 ω * S ω ∂μ = ∫ ω in B, wp ω * S ω ∂μ - ∫ ω in B, wn ω * S ω ∂μ := by
      rw [← integral_sub ipS inS]; congr 1; funext ω; simp only [hsplit ω]; ring
    rw [h1, h2, ep, en]
  -- the moment term
  obtain ⟨i3, i3T, e3⟩ := integrableOn_and_setIntegral_mul_le hF hB hφ3 hφ30 hQm hQ0 hTm hT0
    hmom hb3
  -- assemble
  have i01 : IntegrableOn (fun ω => φ0 ω + φ1 ω * Ξ ω) B μ := i0.add i1
  have i012 : IntegrableOn (fun ω => φ0 ω + φ1 ω * Ξ ω + φ2 ω * Ξ ω ^ 2) B μ := i01.add i2
  have i02S : IntegrableOn (fun ω => φ0 ω + φ2 ω * S ω) B μ := i0.add i2S
  have iR : IntegrableOn (fun ω => φ0 ω + φ1 ω * Ξ ω + φ2 ω * Ξ ω ^ 2 + φ3 ω * Q ω) B μ :=
    i012.add i3
  have iΔ : IntegrableOn Δ B μ := by
    refine Integrable.mono' (hL.norm.add iR.norm) hΔm.restrict
      ((ae_restrict_iff' hBm).2 (Filter.Eventually.of_forall fun ω hω => ?_))
    simp only [Pi.add_apply, Real.norm_eq_abs]
    have h1 := hLΔ ω hω; have h2 := hpt ω hω
    rw [abs_le]; constructor
    · linarith [neg_abs_le (L ω), abs_nonneg (φ0 ω + φ1 ω * Ξ ω + φ2 ω * Ξ ω ^ 2 + φ3 ω * Q ω)]
    · linarith [le_abs_self (φ0 ω + φ1 ω * Ξ ω + φ2 ω * Ξ ω ^ 2 + φ3 ω * Q ω), abs_nonneg (L ω)]
  refine ⟨iΔ, ?_⟩
  calc ∫ ω in B, Δ ω ∂μ
      ≤ ∫ ω in B, (φ0 ω + φ1 ω * Ξ ω + φ2 ω * Ξ ω ^ 2 + φ3 ω * Q ω) ∂μ :=
        setIntegral_mono_on iΔ iR hBm hpt
    _ = ∫ ω in B, φ0 ω ∂μ + ∫ ω in B, φ1 ω * Ξ ω ∂μ + ∫ ω in B, φ2 ω * Ξ ω ^ 2 ∂μ +
          ∫ ω in B, φ3 ω * Q ω ∂μ := by
        rw [integral_add i012 i3, integral_add i01 i2, integral_add i0 i1]
    _ ≤ ∫ ω in B, φ0 ω ∂μ + 0 + ∫ ω in B, φ2 ω * S ω ∂μ + ∫ ω in B, φ3 ω * T ω ∂μ := by
        rw [e1, e2]; linarith
    _ = ∫ ω in B, (φ0 ω + φ2 ω * S ω + φ3 ω * T ω) ∂μ := by
        rw [integral_add i02S i3T, integral_add i0 i2S]; ring
    _ ≤ 0 := setIntegral_nonpos hBm hneg

end

section

open Set Real Filter Topology

/-- `c Y^(E - κ) ≤ ε Y^E` for large `Y` when `κ > 0` and `ε > 0`. -/
private theorem eventually_mul_rpow_sub_le {E κ c ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
    ∀ᶠ Y in atTop, c * Y ^ (E - κ) ≤ ε * Y ^ E := by
  have h := (tendsto_rpow_neg_atTop hκ).const_mul c
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with Y hY hYpos
  rw [sub_eq_add_neg, rpow_add hYpos, ← mul_assoc, mul_comm c, mul_assoc, mul_comm (Y ^ E)]
  exact mul_le_mul_of_nonneg_right hY.le (rpow_nonneg hYpos.le _)

private lemma rpow_div_self_eq {Y : ℝ} (hY : 0 < Y) (a b : ℝ) : Y ^ a / Y ^ b = Y ^ (a - b) :=
  (rpow_sub hY a b).symm

private lemma rpow_pow_eq {Y : ℝ} (hY : 0 < Y) (a b : ℝ) : (Y ^ a) ^ b = Y ^ (a * b) :=
  (rpow_mul hY.le a b).symm

private lemma sq_eq_rpow (Y : ℝ) : Y ^ 2 = Y ^ (2 : ℝ) := (rpow_two Y).symm

/-- **Choice of parameters for the first criterion.** -/
private theorem exists_params_one {α δ δ' β γ ρ Ko Ko' bx c1 c2' d1 d2 A1 Ch Cg Cs : ℝ}
    (hα2 : α < 1) (hδ' : 0 < δ') (hδδ' : δ' ≤ δ) (hβ0 : 0 < β) (hγ : γ = β + 1 - α)
    (hγ1 : 1 ≤ γ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hKo : 0 ≤ Ko) (hbx : 0 ≤ bx)
    (hc1 : 0 < c1) (hc2' : 0 ≤ c2') (hcd : c1 < d1 / 2) (hA1 : 0 < A1)
    (hCh : 0 ≤ Ch) (hCg : 0 ≤ Cg)
    (hCs : 0 ≤ Cs)
    (hh : ∀ Y p ny : ℝ, 1 ≤ Y → 0 ≤ ny → ny ≤ p → ny ≤ Ko' * Y →
      c2' * ny ^ α / Y + d2 * ny ^ (1 + α) / (2 * Y ^ 2) ≤ Ch * (p ^ β / Y ^ γ))
    (hG : ∀ Y ny : ℝ, 1 ≤ Y → 0 ≤ ny → ny ≤ Ko' * Y →
      (c1 + 1) * Y ^ α + c2' * ny ^ α ≤ Cg * Y ^ α) :
    ∃ η' lam η agm C : ℝ, 0 < η' ∧ η' ≤ 1 / 2 ∧ 0 ≤ lam ∧ 0 < η ∧ η ≤ 1 ∧ 0 < agm ∧
      ∀ s0 : ℝ, ∃ s, s0 ≤ s ∧ 2 ≤ s ∧ 1 ≤ (1 - η') * s ∧
        ∀ Y ag p ny S : ℝ, s ≤ Y → 0 ≤ ag → ag ≤ agm → 0 ≤ ny → ny ≤ p → p ≤ Ko * Y →
          ny ≤ Ko' * Y → 0 ≤ S → (d1 - η) * Y ^ (1 + α) - d2 * ny ^ (1 + α) ≤ S →
          S ≤ Cs * Y ^ (1 + α) →
          phi0One α δ' β γ ρ η' lam Ko ag bx ((c1 + η) * Y ^ α + c2' * ny ^ α) (Cg * Y ^ α) Y p +
              (-(1 / (2 * Y ^ 2))) * S +
              phi3One α δ δ' β γ η' lam Ko bx (Cg * Y ^ α) Y * (A1 * S ^ ((2 + δ) / 2)) ≤ 0 ∧
            |phi0One α δ' β γ ρ η' lam Ko ag bx ((c1 + η) * Y ^ α + c2' * ny ^ α) (Cg * Y ^ α) Y p|
              ≤ C ∧ |1 / Y| ≤ C ∧ |(-(1 / (2 * Y ^ 2)))| * S ≤ C ∧
            0 ≤ phi3One α δ δ' β γ η' lam Ko bx (Cg * Y ^ α) Y ∧
            phi3One α δ δ' β γ η' lam Ko bx (Cg * Y ^ α) Y * (A1 * S ^ ((2 + δ) / 2)) ≤ C := by
  -- notation
  have hβγ : β - γ = α - 1 := by rw [hγ]; ring
  have hγpos : 0 < γ := by linarith
  set m := d1 / 2 - c1 with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  set ρβ := ρ ^ β with hρβ
  have hρβ0 : 0 ≤ ρβ := rpow_nonneg hρ0 _
  have hρβ1 : ρβ < 1 := rpow_lt_one hρ0 hρ1 hβ0
  -- the contraction margin `η'`
  set η' := min (1 / 2) ((1 - ρβ) / (4 * γ)) with hη'
  have hη'0 : 0 < η' := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hη'1 : η' ≤ 1 / 2 := min_le_left _ _
  have hη'2 : γ * η' ≤ (1 - ρβ) / 4 := by
    have := min_le_right (1 / 2) ((1 - ρβ) / (4 * γ))
    calc γ * η' ≤ γ * ((1 - ρβ) / (4 * γ)) := mul_le_mul_of_nonneg_left this hγpos.le
      _ = (1 - ρβ) / 4 := by field_simp
  have hbern : 1 - γ * η' ≤ (1 - η') ^ γ := by
    have := one_add_mul_self_le_rpow_one_add (s := -η') (by linarith) hγ1
    rw [← sub_eq_add_neg] at this; linarith
  set D0 := (1 - η') ^ γ with hD0
  have hD0pos : 0 < D0 := rpow_pos_of_pos (by linarith) _
  have hcontr : ρβ / D0 ≤ (1 + ρβ) / 2 := by
    rw [div_le_iff₀ hD0pos]
    have h1 : (1 + ρβ) / 2 * (1 - (1 - ρβ) / 4) ≤ (1 + ρβ) / 2 * D0 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  set θ := (1 - ρβ) / 2 with hθ
  have hθ0 : 0 < θ := by rw [hθ]; linarith
  set lam := Ch / θ with hlam
  have hlam0 : 0 ≤ lam := div_nonneg hCh hθ0.le
  have hlamθ : lam * θ = Ch := div_mul_cancel₀ Ch hθ0.ne'
  -- the slack `η` in the little-o terms
  set η := min 1 (m / 4) with hη
  have hη0 : 0 < η := lt_min one_pos (by linarith)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηm : η ≤ m / 4 := min_le_right _ _
  -- the allowed size `agm` of the transverse drift coefficient
  set X := min 1 (m * D0 / (4 * (lam + 1))) with hX
  have hX0 : 0 < X := lt_min one_pos (by positivity)
  set agm := X ^ (1 / β) with hagm
  have hagm0 : 0 < agm := rpow_pos_of_pos hX0 _
  have hagmβ : agm ^ β = X := by
    rw [hagm, ← rpow_mul hX0.le, one_div_mul_cancel hβ0.ne', rpow_one]
  have hagterm : lam * X / D0 ≤ m / 4 := by
    have hXle : X ≤ m * D0 / (4 * (lam + 1)) := min_le_right _ _
    rw [div_le_iff₀ hD0pos]
    calc lam * X ≤ lam * (m * D0 / (4 * (lam + 1))) := mul_le_mul_of_nonneg_left hXle hlam0
      _ ≤ m / 4 * D0 := by
          rw [show lam * (m * D0 / (4 * (lam + 1))) = m / 4 * D0 * (lam / (lam + 1)) by
            field_simp]
          have : lam / (lam + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          exact mul_le_of_le_one_right (by positivity) this
  -- constants for the small terms
  set r' := 2 + δ' with hr'
  set Cn := 20 + lam * Ko ^ β / η' ^ r' with hCn
  have hCn0 : 0 ≤ Cn := by positivity
  set Ksm := A1 * Cs ^ ((2 + δ) / 2) with hKsm
  have hKsm0 : 0 ≤ Ksm := by positivity
  set Cb := lam * bx ^ β / D0 with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  set ε := m / 32 with hε
  have hε0 : 0 < ε := by positivity
  have hκ1 : 0 < (1 - α) / 2 := by linarith
  have hκ2 : 0 < (1 - α) * (1 + δ') := mul_pos (by linarith) (by linarith)
  have hκ3 : 0 < (1 - α) * δ' / 2 := by have := mul_pos (sub_pos.2 hα2) hδ'; linarith
  have hκ5 : 0 < β * (1 - α) / 2 := by have := mul_pos hβ0 (sub_pos.2 hα2); linarith
  have ev : ∀ᶠ Y in atTop,
      (Cg * Y ^ (α - 1 - (1 - α) / 2) ≤ ε * Y ^ (α - 1)) ∧
      (8 * Cg ^ r' * Y ^ (α - 1 - (1 - α) * (1 + δ')) ≤ ε * Y ^ (α - 1)) ∧
      (Cn * Y ^ (α - 1 - (1 - α) * δ' / 2) ≤ ε * Y ^ (α - 1)) ∧
      (Cb * Y ^ (α - 1 - β * (1 - α) / 2) ≤ ε * Y ^ (α - 1)) ∧
      (Cg * Ksm * Y ^ (α - 1 - (1 - α) / 2) ≤ ε * Y ^ (α - 1)) ∧
      (Cn * Ksm * Y ^ (α - 1 - (1 - α) * δ' / 2) ≤ ε * Y ^ (α - 1)) ∧
      (Cb * Ksm * Y ^ (α - 1 - β * (1 - α) / 2) ≤ ε * Y ^ (α - 1)) :=
    (eventually_mul_rpow_sub_le hκ1 hε0).and <| (eventually_mul_rpow_sub_le hκ2 hε0).and <|
      (eventually_mul_rpow_sub_le hκ3 hε0).and <| (eventually_mul_rpow_sub_le hκ5 hε0).and <|
      (eventually_mul_rpow_sub_le hκ1 hε0).and <| (eventually_mul_rpow_sub_le hκ3 hε0).and
      (eventually_mul_rpow_sub_le hκ5 hε0)
  obtain ⟨s1, hs1⟩ := eventually_atTop.1 ev
  set C : ℝ := Cg + 7 * ε + lam * (ρβ / D0 * Ko ^ β + X / D0) + lam * Ko ^ β + 1 + Cs / 2 + 1
    with hC
  refine ⟨η', lam, η, agm, C, hη'0, hη'1, hlam0, hη0, hη1, hagm0, fun s0 => ?_⟩
  refine ⟨max s0 (max 2 (max (2 / (1 - η')) s1)), le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _), ?_, ?_⟩
  · have h1 : 2 / (1 - η') ≤ max s0 (max 2 (max (2 / (1 - η')) s1)) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h2 : 0 < 1 - η' := by linarith
    rw [div_le_iff₀ h2] at h1
    have h3 : (1 - η') * max s0 (max 2 (max (2 / (1 - η')) s1)) =
        max s0 (max 2 (max (2 / (1 - η')) s1)) * (1 - η') := mul_comm _ _
    linarith
  intro Y ag p ny S hY hag0 hag hny0 hnyp hpK hnyK hS0 hSlow hSup
  have hYs1 : s1 ≤ Y := ((le_max_right _ _).trans ((le_max_right _ _).trans
    (le_max_right _ _))).trans hY
  have hY2 : 2 ≤ Y := ((le_max_left _ _).trans (le_max_right _ _)).trans hY
  have hYpos : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  obtain ⟨b1, b2, b3, b5, b6, b7, b8⟩ := hs1 Y hYs1
  have hp0 : 0 ≤ p := hny0.trans hnyp
  set b := Y ^ ((1 + α) / 2) with hb
  have hbpos : 0 < b := rpow_pos_of_pos hYpos _
  set YE := Y ^ (α - 1) with hYE
  have hYE0 : 0 < YE := rpow_pos_of_pos hYpos _
  have hYE1 : YE ≤ 1 := rpow_le_one_of_one_le_of_nonpos hY1 (by linarith)
  have hYγ : 0 < Y ^ γ := rpow_pos_of_pos hYpos _
  have hDY : ((1 - η') * Y) ^ γ = D0 * Y ^ γ := mul_rpow (by linarith) hYpos.le
  have hY2pos : 0 < Y ^ 2 := by positivity
  have hYr : 0 < Y ^ r' := rpow_pos_of_pos hYpos _
  -- `p^β / Y^γ ≤ Ko^β Y^(α-1)`
  have hpY : p ^ β / Y ^ γ ≤ Ko ^ β * YE := by
    rw [div_le_iff₀ hYγ]
    calc p ^ β ≤ (Ko * Y) ^ β := rpow_le_rpow hp0 hpK hβ0.le
      _ = Ko ^ β * Y ^ β := mul_rpow hKo hYpos.le
      _ = Ko ^ β * YE * Y ^ γ := by
          rw [hYE, mul_assoc, ← rpow_add hYpos]; congr 2; linarith [hβγ]
  have hpY0 : 0 ≤ p ^ β / Y ^ γ := by positivity
  -- the drift and variance terms
  have i_main : ((c1 + η) * Y ^ α + c2' * ny ^ α) / Y = (c1 + η) * YE + c2' * ny ^ α / Y := by
    rw [add_div, hYE, rpow_sub hYpos, rpow_one]; ring
  have hY1α : Y ^ (1 + α) / Y ^ 2 = YE := by
    rw [hYE, sq_eq_rpow, ← rpow_sub hYpos]; congr 1; ring
  have i_var : (-(1 / (2 * Y ^ 2))) * S ≤
      -((d1 - η) / 2 * YE) + d2 * ny ^ (1 + α) / (2 * Y ^ 2) := by
    have h1 : (-(1 / (2 * Y ^ 2))) * S ≤
        (-(1 / (2 * Y ^ 2))) * ((d1 - η) * Y ^ (1 + α) - d2 * ny ^ (1 + α)) :=
      mul_le_mul_of_nonpos_left hSlow (by
        have : 0 < 1 / (2 * Y ^ 2) := by positivity
        linarith)
    have h2 : (-(1 / (2 * Y ^ 2))) * ((d1 - η) * Y ^ (1 + α) - d2 * ny ^ (1 + α)) =
        -((d1 - η) / 2 * (Y ^ (1 + α) / Y ^ 2)) + d2 * ny ^ (1 + α) / (2 * Y ^ 2) := by
      field_simp; ring
    rw [h2, hY1α] at h1; exact h1
  have i_h := hh Y p ny hY1 hny0 hnyp hnyK
  -- the transverse-correction terms
  have i_corr : lam * ((ρ ^ β * p ^ β + ag ^ β * Y ^ β + bx ^ β * b ^ β) /
      ((1 - η') * Y) ^ γ - p ^ β / Y ^ γ) ≤
      -(lam * θ) * (p ^ β / Y ^ γ) + lam * X / D0 * YE +
        Cb * Y ^ (α - 1 - β * (1 - α) / 2) := by
    have e1 : (ρ ^ β * p ^ β + ag ^ β * Y ^ β + bx ^ β * b ^ β) / ((1 - η') * Y) ^ γ =
        ρβ / D0 * (p ^ β / Y ^ γ) + ag ^ β / D0 * (Y ^ β / Y ^ γ) +
          bx ^ β / D0 * (b ^ β / Y ^ γ) := by
      rw [hDY, hρβ]; field_simp
    have e2 : Y ^ β / Y ^ γ = YE := by rw [hYE, ← rpow_sub hYpos, hβγ]
    have e3 : b ^ β / Y ^ γ = Y ^ (α - 1 - β * (1 - α) / 2) := by
      rw [hb, ← rpow_mul hYpos.le, ← rpow_sub hYpos]; congr 1; rw [hγ]; ring
    have hag' : ag ^ β ≤ X := hagmβ ▸ rpow_le_rpow hag0 hag hβ0.le
    have h1 : ρβ / D0 * (p ^ β / Y ^ γ) ≤ (1 + ρβ) / 2 * (p ^ β / Y ^ γ) :=
      mul_le_mul_of_nonneg_right hcontr hpY0
    have h2 : ag ^ β / D0 * YE ≤ X / D0 * YE :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hag' hD0pos.le) hYE0.le
    rw [e1, e2, e3]
    have hθ' : θ = 1 - (1 + ρβ) / 2 := by rw [hθ]; ring
    calc lam * (ρβ / D0 * (p ^ β / Y ^ γ) + ag ^ β / D0 * YE +
          bx ^ β / D0 * Y ^ (α - 1 - β * (1 - α) / 2) - p ^ β / Y ^ γ)
        ≤ lam * ((1 + ρβ) / 2 * (p ^ β / Y ^ γ) + X / D0 * YE +
          bx ^ β / D0 * Y ^ (α - 1 - β * (1 - α) / 2) - p ^ β / Y ^ γ) := by
          have := mul_le_mul_of_nonneg_left (show ρβ / D0 * (p ^ β / Y ^ γ) + ag ^ β / D0 * YE ≤
            (1 + ρβ) / 2 * (p ^ β / Y ^ γ) + X / D0 * YE by linarith) hlam0
          linarith
      _ = _ := by rw [hCb, hθ']; ring
  -- the small terms of `φ₀`
  have T1 : Cg * Y ^ α * b / Y ^ 2 = Cg * Y ^ (α - 1 - (1 - α) / 2) := by
    rw [hb, sq_eq_rpow, mul_assoc Cg, ← rpow_add hYpos, mul_div_assoc, ← rpow_sub hYpos]
    congr 2; ring
  have T2 : 8 * (Cg * Y ^ α) ^ r' / Y ^ r' = 8 * Cg ^ r' * Y ^ (α - 1 - (1 - α) * (1 + δ')) := by
    rw [mul_rpow hCg (rpow_nonneg hYpos.le _), ← rpow_mul hYpos.le, mul_assoc (8 : ℝ),
      mul_div_assoc, mul_div_assoc, ← rpow_sub hYpos]
    congr 3; rw [hr']; ring
  have hcn : cnCoef lam Ko β η' δ' Y = Cn / Y ^ r' := by
    rw [cnCoef, hCn, mul_rpow hη'0.le hYpos.le]
    field_simp
    simp only [← hr']; ring
  have T3 : cnCoef lam Ko β η' δ' Y * b ^ r' = Cn * Y ^ (α - 1 - (1 - α) * δ' / 2) := by
    rw [hcn, hb, ← rpow_mul hYpos.le, div_mul_eq_mul_div, mul_div_assoc, ← rpow_sub hYpos]
    congr 2; rw [hr']; ring
  -- the terms of `φ₃`, multiplied by the moment bound
  have hT : A1 * S ^ ((2 + δ) / 2) ≤ Ksm * Y ^ ((1 + α) * ((2 + δ) / 2)) := by
    have h1 : S ^ ((2 + δ) / 2) ≤ (Cs * Y ^ (1 + α)) ^ ((2 + δ) / 2) :=
      rpow_le_rpow hS0 hSup (by linarith)
    rw [mul_rpow hCs (rpow_nonneg hYpos.le _), ← rpow_mul hYpos.le] at h1
    rw [hKsm, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hA1.le
  set Yq := Y ^ ((1 + α) * ((2 + δ) / 2)) with hYq
  have J1 : Cg * Y ^ α / (Y ^ 2 * b ^ (1 + δ)) * Yq = Cg * Y ^ (α - 1 - (1 - α) / 2) := by
    rw [hb, hYq, ← rpow_mul hYpos.le, sq_eq_rpow, ← rpow_add hYpos, mul_div_assoc,
      ← rpow_sub hYpos, mul_assoc, ← rpow_add hYpos]
    congr 2; ring
  have J2 : cnCoef lam Ko β η' δ' Y / b ^ (δ - δ') * Yq = Cn * Y ^ (α - 1 - (1 - α) * δ' / 2) := by
    rw [hcn, hb, hYq, ← rpow_mul hYpos.le, div_div, ← rpow_add hYpos, div_mul_eq_mul_div,
      mul_div_assoc, ← rpow_sub hYpos]
    congr 2; rw [hr']; ring
  have J3 : lam * bx ^ β / (((1 - η') * Y) ^ γ * b ^ (2 + δ - β)) * Yq =
      Cb * Y ^ (α - 1 - β * (1 - α) / 2) := by
    rw [hDY, hb, hYq, ← rpow_mul hYpos.le]
    calc lam * bx ^ β / (D0 * Y ^ γ * Y ^ ((1 + α) / 2 * (2 + δ - β))) *
          Y ^ ((1 + α) * ((2 + δ) / 2))
        = lam * bx ^ β / D0 * (Y ^ ((1 + α) * ((2 + δ) / 2)) /
            (Y ^ γ * Y ^ ((1 + α) / 2 * (2 + δ - β)))) := by field_simp
      _ = lam * bx ^ β / D0 * Y ^ ((1 + α) * ((2 + δ) / 2) - (γ + (1 + α) / 2 * (2 + δ - β))) := by
          rw [← rpow_add hYpos, ← rpow_sub hYpos]
      _ = Cb * Y ^ (α - 1 - β * (1 - α) / 2) := by
          rw [hCb]; congr 2; rw [hγ]; ring
  -- the correction decomposed
  have hcorrEq : (ρ ^ β * p ^ β + ag ^ β * Y ^ β + bx ^ β * b ^ β) / ((1 - η') * Y) ^ γ =
      ρβ / D0 * (p ^ β / Y ^ γ) + ag ^ β / D0 * YE +
        bx ^ β / D0 * Y ^ (α - 1 - β * (1 - α) / 2) := by
    have e1 : (ρ ^ β * p ^ β + ag ^ β * Y ^ β + bx ^ β * b ^ β) / ((1 - η') * Y) ^ γ =
        ρβ / D0 * (p ^ β / Y ^ γ) + ag ^ β / D0 * (Y ^ β / Y ^ γ) +
          bx ^ β / D0 * (b ^ β / Y ^ γ) := by
      rw [hDY, hρβ]; field_simp
    have e2 : Y ^ β / Y ^ γ = YE := by rw [hYE, ← rpow_sub hYpos, hβγ]
    have e3 : b ^ β / Y ^ γ = Y ^ (α - 1 - β * (1 - α) / 2) := by
      rw [hb, ← rpow_mul hYpos.le, ← rpow_sub hYpos]; congr 1; rw [hγ]; ring
    rw [e1, e2, e3]
  have hag' : ag ^ β ≤ X := hagmβ ▸ rpow_le_rpow hag0 hag hβ0.le
  have hagβ0 : 0 ≤ ag ^ β := rpow_nonneg hag0 _
  -- assorted facts
  have hYα0 : 0 < Y ^ α := rpow_pos_of_pos hYpos _
  have hnyα0 : 0 ≤ ny ^ α := rpow_nonneg hny0 _
  have hGup : (c1 + η) * Y ^ α + c2' * ny ^ α ≤ Cg * Y ^ α := by
    have := hG Y ny hY1 hny0 hnyK
    have := mul_le_mul_of_nonneg_right hη1 hYα0.le
    linarith
  have hGupY : ((c1 + η) * Y ^ α + c2' * ny ^ α) / Y ≤ Cg * YE := by
    rw [hYE, rpow_sub hYpos, rpow_one, mul_div_assoc']
    exact div_le_div_of_nonneg_right hGup hYpos.le
  have hGupY0 : 0 ≤ ((c1 + η) * Y ^ α + c2' * ny ^ α) / Y :=
    div_nonneg (add_nonneg (mul_nonneg (by linarith) hYα0.le) (mul_nonneg hc2' hnyα0)) hYpos.le
  have hphi3 : 0 ≤ phi3One α δ δ' β γ η' lam Ko bx (Cg * Y ^ α) Y := by
    rw [phi3One, cnCoef]
    have hb1 : 0 < b ^ (1 + δ) := rpow_pos_of_pos hbpos _
    have hb2 : 0 < b ^ (δ - δ') := rpow_pos_of_pos hbpos _
    have hb3 : 0 < b ^ (2 + δ - β) := rpow_pos_of_pos hbpos _
    have hηr : 0 < (η' * Y) ^ (2 + δ') := rpow_pos_of_pos (mul_pos hη'0 hYpos) _
    have hDγ : 0 < ((1 - η') * Y) ^ γ := by rw [hDY]; exact mul_pos hD0pos hYγ
    have hc : 0 ≤ 20 / Y ^ (2 + δ') + lam * Ko ^ β / (η' * Y) ^ (2 + δ') :=
      add_nonneg (div_nonneg (by norm_num) (rpow_nonneg hYpos.le _))
        (div_nonneg (mul_nonneg hlam0 (rpow_nonneg hKo _)) hηr.le)
    refine add_nonneg (add_nonneg ?_ (div_nonneg hc hb2.le)) ?_
    · exact div_nonneg (mul_nonneg hCg hYα0.le) (mul_nonneg hY2pos.le hb1.le)
    · exact div_nonneg (mul_nonneg hlam0 (rpow_nonneg hbx _)) (mul_nonneg hDγ.le hb3.le)
  have hphi3T : phi3One α δ δ' β γ η' lam Ko bx (Cg * Y ^ α) Y * (A1 * S ^ ((2 + δ) / 2)) ≤
      Ksm * (Cg * Y ^ (α - 1 - (1 - α) / 2) + Cn * Y ^ (α - 1 - (1 - α) * δ' / 2) +
        Cb * Y ^ (α - 1 - β * (1 - α) / 2)) := by
    calc phi3One α δ δ' β γ η' lam Ko bx (Cg * Y ^ α) Y * (A1 * S ^ ((2 + δ) / 2))
        ≤ phi3One α δ δ' β γ η' lam Ko bx (Cg * Y ^ α) Y * (Ksm * Yq) :=
          mul_le_mul_of_nonneg_left hT hphi3
      _ = Ksm * (Cg * Y ^ α / (Y ^ 2 * b ^ (1 + δ)) * Yq +
            cnCoef lam Ko β η' δ' Y / b ^ (δ - δ') * Yq +
            lam * bx ^ β / (((1 - η') * Y) ^ γ * b ^ (2 + δ - β)) * Yq) := by
          rw [phi3One]; ring
      _ = _ := by rw [J1, J2, J3]
  have hεYE : ε * YE = m / 32 * YE := by rw [hε]
  have hmYE : m * YE = d1 / 2 * YE - c1 * YE := by rw [hm]; ring
  have hηYE : η * YE ≤ m / 4 * YE := mul_le_mul_of_nonneg_right hηm hYE0.le
  have hXYE : lam * X / D0 * YE ≤ m / 4 * YE := mul_le_mul_of_nonneg_right hagterm hYE0.le
  have hagYE : lam * (ag ^ β / D0 * YE) ≤ lam * X / D0 * YE := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hag' hD0pos.le) hYE0.le) hlam0
    calc lam * (ag ^ β / D0 * YE) ≤ lam * (X / D0 * YE) := this
      _ = lam * X / D0 * YE := by ring
  have hρYE : lam * (ρβ / D0 * (p ^ β / Y ^ γ)) ≤ lam * ((1 + ρβ) / 2 * (p ^ β / Y ^ γ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcontr hpY0) hlam0
  have hθ' : θ = 1 - (1 + ρβ) / 2 := by rw [hθ]; ring
  have hlamθ' : lam * ((1 + ρβ) / 2 * (p ^ β / Y ^ γ)) - lam * (p ^ β / Y ^ γ) =
      -(Ch * (p ^ β / Y ^ γ)) := by
    rw [← hlamθ, hθ']; ring
  have hS2 : |(-(1 / (2 * Y ^ 2)))| * S ≤ Cs / 2 * YE := by
    rw [abs_neg, abs_of_pos (one_div_pos.2 (mul_pos two_pos hY2pos))]
    calc 1 / (2 * Y ^ 2) * S ≤ 1 / (2 * Y ^ 2) * (Cs * Y ^ (1 + α)) :=
          mul_le_mul_of_nonneg_left hSup (one_div_pos.2 (mul_pos two_pos hY2pos)).le
      _ = Cs / 2 * (Y ^ (1 + α) / Y ^ 2) := by field_simp
      _ = Cs / 2 * YE := by rw [hY1α]
  have hCbYE : lam * (bx ^ β / D0 * Y ^ (α - 1 - β * (1 - α) / 2)) =
      Cb * Y ^ (α - 1 - β * (1 - α) / 2) := by rw [hCb]; ring
  have hmYE0 : 0 < m * YE := mul_pos hm0 hYE0
  have hKoβ : 0 ≤ Ko ^ β := rpow_nonneg hKo β
  have hpKo : p ^ β / Y ^ γ ≤ Ko ^ β := hpY.trans (mul_le_of_le_one_right hKoβ hYE1)
  have hlp : lam * (p ^ β / Y ^ γ) ≤ lam * Ko ^ β := mul_le_mul_of_nonneg_left hpKo hlam0
  have hlp0 : 0 ≤ lam * (p ^ β / Y ^ γ) := mul_nonneg hlam0 hpY0
  have hCpos1 : 0 ≤ lam * (ρβ / D0 * Ko ^ β + X / D0) :=
    mul_nonneg hlam0 (add_nonneg (mul_nonneg (div_nonneg hρβ0 hD0pos.le) hKoβ)
      (div_nonneg hX0.le hD0pos.le))
  have hCpos2 : 0 ≤ lam * Ko ^ β := mul_nonneg hlam0 hKoβ
  have hCs2 : 0 ≤ Cs / 2 := div_nonneg hCs (by norm_num)
  have hεYE1 : ε * YE ≤ ε := mul_le_of_le_one_right hε0.le hYE1
  refine ⟨?_, ?_, ?_, ?_, hphi3, ?_⟩
  · -- negativity
    simp only [phi0One]
    rw [i_main, T1, T2, T3, hcorrEq]
    have h1 := i_var
    have h2 := hphi3T
    linarith only [h1, h2, b1, b2, b3, b5, b6, b7, b8, i_h, hηYE, hXYE, hagYE, hρYE, hlamθ',
      hεYE, hmYE, hCbYE, hmYE0]
  · -- the bound on `φ₀`
    simp only [phi0One]
    rw [T1, T2, T3, hcorrEq]
    have hT1 : 0 ≤ Cg * Y ^ (α - 1 - (1 - α) / 2) := mul_nonneg hCg (rpow_nonneg hYpos.le _)
    have hT2 : 0 ≤ 8 * Cg ^ r' * Y ^ (α - 1 - (1 - α) * (1 + δ')) :=
      mul_nonneg (mul_nonneg (by norm_num) (rpow_nonneg hCg _)) (rpow_nonneg hYpos.le _)
    have hT3 : 0 ≤ Cn * Y ^ (α - 1 - (1 - α) * δ' / 2) := mul_nonneg hCn0 (rpow_nonneg hYpos.le _)
    have hpart : 0 ≤ lam * (ρβ / D0 * (p ^ β / Y ^ γ) + ag ^ β / D0 * YE +
        bx ^ β / D0 * Y ^ (α - 1 - β * (1 - α) / 2)) :=
      mul_nonneg hlam0 (add_nonneg (add_nonneg (mul_nonneg (div_nonneg hρβ0 hD0pos.le) hpY0)
        (mul_nonneg (div_nonneg hagβ0 hD0pos.le) hYE0.le))
        (mul_nonneg (div_nonneg (rpow_nonneg hbx _) hD0pos.le) (rpow_nonneg hYpos.le _)))
    have hρp : lam * (ρβ / D0 * (p ^ β / Y ^ γ)) ≤ lam * (ρβ / D0 * Ko ^ β) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpKo (div_nonneg hρβ0 hD0pos.le)) hlam0
    have hXp : lam * X / D0 * YE ≤ lam * X / D0 :=
      mul_le_of_le_one_right (div_nonneg (mul_nonneg hlam0 hX0.le) hD0pos.le) hYE1
    have hCgYE : Cg * YE ≤ Cg := mul_le_of_le_one_right hCg hYE1
    rw [abs_le]; constructor
    · linarith only [hGupY0, hT1, hT2, hT3, hpart, hlp, hC, hCg, hε0, hCpos1, hCpos2, hCs2]
    · have u1 : ((c1 + η) * Y ^ α + c2' * ny ^ α) / Y ≤ Cg := hGupY.trans hCgYE
      have u2 : Cg * Y ^ (α - 1 - (1 - α) / 2) ≤ ε := b1.trans hεYE1
      have u3 : 8 * Cg ^ r' * Y ^ (α - 1 - (1 - α) * (1 + δ')) ≤ ε := b2.trans hεYE1
      have u4 : Cn * Y ^ (α - 1 - (1 - α) * δ' / 2) ≤ ε := b3.trans hεYE1
      have u5 : lam * (ρβ / D0 * (p ^ β / Y ^ γ) + ag ^ β / D0 * YE +
          bx ^ β / D0 * Y ^ (α - 1 - β * (1 - α) / 2) - p ^ β / Y ^ γ) ≤
          lam * (ρβ / D0 * Ko ^ β) + lam * X / D0 + ε := by
        have e : lam * (ρβ / D0 * (p ^ β / Y ^ γ) + ag ^ β / D0 * YE +
            bx ^ β / D0 * Y ^ (α - 1 - β * (1 - α) / 2) - p ^ β / Y ^ γ) =
            lam * (ρβ / D0 * (p ^ β / Y ^ γ)) + lam * (ag ^ β / D0 * YE) +
            lam * (bx ^ β / D0 * Y ^ (α - 1 - β * (1 - α) / 2)) - lam * (p ^ β / Y ^ γ) := by ring
        rw [e, hCbYE]
        linarith only [hρp, hagYE, hXp, b5, hεYE1, hlp0]
      have e2 : lam * (ρβ / D0 * Ko ^ β + X / D0) = lam * (ρβ / D0 * Ko ^ β) + lam * X / D0 := by
        ring
      rw [hC, e2]
      linarith only [u1, u2, u3, u4, u5, hCpos2, hCs2, hε0]
  · rw [abs_of_pos (one_div_pos.2 hYpos)]
    have h1 : 1 / Y ≤ 1 := by rw [div_le_one hYpos]; exact hY1
    linarith only [h1, hC, hCg, hε0, hCpos1, hCpos2, hCs2]
  · have h1 : Cs / 2 * YE ≤ Cs / 2 := mul_le_of_le_one_right hCs2 hYE1
    linarith only [h1, hS2, hC, hCg, hε0, hCpos1, hCpos2]
  · have h1 := hphi3T
    linarith only [h1, b6, b7, b8, hεYE1, hC, hCg, hε0, hCpos1, hCpos2, hCs2]

end

section

open MeasureTheory ProbabilityTheory Filter Topology Matrix Asymptotics Set Real
open MathlibExt.Probability.LyapunovAboveLevel

variable {d : ℕ}

/-- Extracting an explicit threshold from a little-o hypothesis along `φ → ∞` on a set. -/
private theorem exists_bound_of_isLittleO {E F : Type*} [Norm E] [Norm F] {φ : (Fin d → ℝ) → ℝ}
    {O : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → E} {g : (Fin d → ℝ) → F}
    (h : f =o[atTop.comap φ ⊓ 𝓟 O] g) {c : ℝ} (hc : 0 < c) :
    ∃ a, ∀ x ∈ O, a ≤ φ x → ‖f x‖ ≤ c * ‖g x‖ := by
  have := h.def hc
  rw [eventually_inf_principal, eventually_comap, eventually_atTop] at this
  obtain ⟨a, ha⟩ := this
  exact ⟨a, fun x hx hax => ha (φ x) hax x rfl hx⟩

/-- The continuous linear functional `x ↦ x ⬝ᵥ u`. -/
private noncomputable def dotCLM (u : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ i, u i • ContinuousLinearMap.proj i

private lemma dotCLM_apply (u x : Fin d → ℝ) : dotCLM u x = x ⬝ᵥ u := by
  simp [dotCLM, dotProduct, mul_comm]

private lemma continuous_tr (u v : Fin d → ℝ) : Continuous (tr u v) := by
  unfold tr
  have : Continuous fun x : Fin d → ℝ => x ⬝ᵥ u := by
    have e : (fun x : Fin d → ℝ => x ⬝ᵥ u) = dotCLM u := funext fun x => (dotCLM_apply u x).symm
    rw [e]; exact (dotCLM u).continuous
  fun_prop

private lemma dotProduct_step {M : Matrix (Fin d) (Fin d) ℝ} {u : Fin d → ℝ} (hMu : M *ᵥ u = u)
    (x gx ξ : Fin d → ℝ) : (x ᵥ* M + gx + ξ) ⬝ᵥ u = x ⬝ᵥ u + gx ⬝ᵥ u + ξ ⬝ᵥ u := by
  rw [add_dotProduct, add_dotProduct, ← dotProduct_mulVec, hMu]

private lemma tr_step {M : Matrix (Fin d) (Fin d) ℝ} {u v : Fin d → ℝ} (hMu : M *ᵥ u = u)
    (hvM : v ᵥ* M = v) (x gx ξ : Fin d → ℝ) :
    tr u v (x ᵥ* M + gx + ξ) = tr u v x ᵥ* M + tr u v gx + tr u v ξ := by
  rw [tr_add, tr_add, tr_vecMul hMu hvM]

private lemma dotProduct_nonneg_of_nonneg {x u : Fin d → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hu : ∀ i, 0 < u i) :
    0 ≤ x ⬝ᵥ u :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hu i).le

private lemma dotProduct_le_eNorm {x u : Fin d → ℝ} (huu : u ⬝ᵥ u = 1) : x ⬝ᵥ u ≤ eNorm d x := by
  have := abs_dotProduct_le x u
  rw [eNorm_eq_one_of_dotProduct_self huu, mul_one] at this
  exact (le_abs_self _).trans this

private lemma abs_dotProduct_le_eNorm {x u : Fin d → ℝ} (huu : u ⬝ᵥ u = 1) :
    |x ⬝ᵥ u| ≤ eNorm d x := by
  have := abs_dotProduct_le x u
  rwa [eNorm_eq_one_of_dotProduct_self huu, mul_one] at this

/-- The exponents and constants of the transverse correction, split according to the sign of
`α`. -/
private theorem exists_exponents {α c1 c2 d2 Ko' : ℝ} {h1 : (Fin d → ℝ) → ℝ} (hα1 : -1 < α)
    (hα2 : α < 1) (hc2 : 0 ≤ c2) (hd2 : 0 ≤ d2) (hKo' : 0 ≤ Ko') (hc1 : 0 < c1)
    (hA1_h1 : ∀ y, |h1 y| ≤ c2 * (eNorm d y) ^ α) (hA1_h1_zero : α ≤ 0 → ∀ y, h1 y = 0) :
    ∃ β γ c2' Ch Cg : ℝ, 0 < β ∧ β ≤ 1 ∧ γ = β + 1 - α ∧ 1 ≤ γ ∧ 0 ≤ c2' ∧ 0 ≤ Ch ∧ 0 ≤ Cg ∧
      (∀ Y p ny : ℝ, 1 ≤ Y → 0 ≤ ny → ny ≤ p → ny ≤ Ko' * Y →
        c2' * ny ^ α / Y + d2 * ny ^ (1 + α) / (2 * Y ^ 2) ≤ Ch * (p ^ β / Y ^ γ)) ∧
      (∀ Y ny : ℝ, 1 ≤ Y → 0 ≤ ny → ny ≤ Ko' * Y →
        (c1 + 1) * Y ^ α + c2' * ny ^ α ≤ Cg * Y ^ α) ∧
      (∀ y, |h1 y| ≤ c2' * (eNorm d y) ^ α) := by
  by_cases hαpos : 0 < α
  · refine ⟨α, 1, c2, c2 + d2 * Ko' / 2, c1 + 1 + c2 * Ko' ^ α, hαpos, hα2.le, by ring, le_rfl,
      hc2, by positivity, by positivity, ?_, ?_, hA1_h1⟩
    · intro Y p ny hY hny hnyp hnyK
      have hYpos : 0 < Y := by linarith
      rw [rpow_one]
      have h1 : ny ^ α ≤ p ^ α := rpow_le_rpow hny hnyp hαpos.le
      have h2 : ny ^ (1 + α) = ny ^ α * ny := by
        rw [rpow_add' hny (by linarith), rpow_one, mul_comm]
      have h3 : ny ^ α * ny ≤ p ^ α * (Ko' * Y) :=
        mul_le_mul h1 hnyK hny (rpow_nonneg (hny.trans hnyp) _)
      rw [h2]
      have e : d2 * (p ^ α * (Ko' * Y)) / (2 * Y ^ 2) = d2 * Ko' / 2 * (p ^ α / Y) := by
        field_simp
      have h4 : d2 * (ny ^ α * ny) / (2 * Y ^ 2) ≤ d2 * (p ^ α * (Ko' * Y)) / (2 * Y ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hd2) (by positivity)
      have h5 : c2 * ny ^ α / Y ≤ c2 * (p ^ α / Y) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hYpos.le) hc2
      rw [e] at h4
      linarith
    · intro Y ny hY hny hnyK
      have hYpos : 0 < Y := by linarith
      have : ny ^ α ≤ Ko' ^ α * Y ^ α := by
        rw [← mul_rpow hKo' hYpos.le]; exact rpow_le_rpow hny hnyK hαpos.le
      nlinarith [mul_le_mul_of_nonneg_left this hc2]
  · push Not at hαpos
    refine ⟨1 + α, 2, 0, d2 / 2, c1 + 1, by linarith, by linarith, by ring, by norm_num, le_rfl,
      by positivity, by linarith, ?_, ?_, fun y => by rw [hA1_h1_zero hαpos y]; simp⟩
    · intro Y p ny hY hny hnyp hnyK
      have hYpos : 0 < Y := by linarith
      have h1 : ny ^ (1 + α) ≤ p ^ (1 + α) := rpow_le_rpow hny hnyp (by linarith)
      have e : (Y : ℝ) ^ (2 : ℝ) = Y ^ 2 := rpow_two Y
      rw [e]
      have : d2 * ny ^ (1 + α) / (2 * Y ^ 2) ≤ d2 / 2 * (p ^ (1 + α) / Y ^ 2) := by
        rw [show d2 / 2 * (p ^ (1 + α) / Y ^ 2) = d2 * p ^ (1 + α) / (2 * Y ^ 2) by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hd2) (by positivity)
      simpa using this
    · intro Y ny _ _ _; simp

/-- **Part (1): no unlimited growth below the threshold.** If `c1 < d1 / 2`, the event
`eNorm d (X n) → ∞` has probability zero. -/
private theorem part_one (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : Matrix (Fin d) (Fin d) ℝ) (g : (Fin d → ℝ) → (Fin d → ℝ))
    (X : ℕ → Ω → (Fin d → ℝ)) (xi : ℕ → Ω → (Fin d → ℝ)) (u v : Fin d → ℝ)
    (sig2 : (Fin d → ℝ) → ℝ) (α c1 d1 c2 d2 : ℝ) (h1 h2 f1 f2 : (Fin d → ℝ) → ℝ) (δ A1 : ℝ)
    (hM_nonneg : ∀ i j, 0 ≤ M i j) (hM_prim : Matrix.IsPrimitive M) (hu_pos : ∀ i, 0 < u i)
    (hv_pos : ∀ i, 0 < v i)
    (hu_eig : M *ᵥ u = u) (hv_eig : v ᵥ* M = v) (huv_norm : v ⬝ᵥ u = 1)
    (huu_norm : u ⬝ᵥ u = 1)
    (hg_nonneg : ∀ x, (∀ i, 0 ≤ x i) → ∀ j, 0 ≤ g x j)
    (hg_littleo : (fun x => eNorm d (g x)) =o[Filter.atTop.comap (fun x : Fin d → ℝ => eNorm d x) ⊓
      Filter.principal {x | ∀ i, 0 ≤ x i}] (fun x => eNorm d x))
    (hX_nonneg : ∀ n ω i, 0 ≤ X n ω i)
    (hX_meas : ∀ n, StronglyMeasurable (X n))
    (hxi_meas : ∀ n, StronglyMeasurable (xi n))
    (hxi_int : ∀ n, Integrable (xi n) μ)
    (hdyn : ∀ n ω, X (n + 1) ω = (X n ω) ᵥ* M + g (X n ω) + xi n ω)
    (hxi_mean : ∀ n, μ[xi n | Filtration.natural X hX_meas n] =ᵐ[μ] fun _ => 0)
    (hsig2_eq : ∀ n, MeasureTheory.condLExp (Filtration.natural X hX_meas n) μ
      (fun ω => ENNReal.ofReal (((xi n ω) ⬝ᵥ u) ^ 2)) =ᵐ[μ]
      fun ω => ENNReal.ofReal (sig2 (X n ω)))
    (hsig2_nonneg : ∀ x, (∀ i, 0 ≤ x i) → 0 ≤ sig2 x)
    (hα : -1 < α ∧ α < 1) (hc1 : 0 < c1) (hd1 : 0 < d1) (hc2 : 0 ≤ c2) (hd2 : 0 ≤ d2)
    (hA1_drift : ∀ x, (∀ i, 0 ≤ x i) → 0 < x ⬝ᵥ u →
      (g x) ⬝ᵥ u = c1 * (x ⬝ᵥ u) ^ α + h1 (x - (x ⬝ᵥ u) • v) + f1 x)
    (hA1_var : ∀ x, (∀ i, 0 ≤ x i) → 0 < x ⬝ᵥ u →
      sig2 x = d1 * (x ⬝ᵥ u) ^ (1 + α) + h2 (x - (x ⬝ᵥ u) • v) + f2 x)
    (hA1_h1 : ∀ y, |h1 y| ≤ c2 * (eNorm d y) ^ α)
    (hA1_h1_zero : α ≤ 0 → ∀ y, h1 y = 0)
    (hA1_h2 : ∀ y, |h2 y| ≤ d2 * (eNorm d y) ^ (1 + α))
    (hA1_f1 : f1 =o[Filter.atTop.comap (fun x : Fin d → ℝ => x ⬝ᵥ u) ⊓
      Filter.principal {x | ∀ i, 0 ≤ x i}] (fun x => (x ⬝ᵥ u) ^ α))
    (hA1_f2 : f2 =o[Filter.atTop.comap (fun x : Fin d → ℝ => x ⬝ᵥ u) ⊓
      Filter.principal {x | ∀ i, 0 ≤ x i}] (fun x => (x ⬝ᵥ u) ^ (1 + α)))
    (hδ : 0 < δ) (hA1pos : 0 < A1)
    (hA2 : ∀ n, ∀ᵐ ω ∂μ, (MeasureTheory.condLExp (Filtration.natural X hX_meas n) μ
      (fun ω => ENNReal.ofReal ((eNorm d (xi n ω)) ^ (2 + δ))) ω) ≤
      ENNReal.ofReal (A1 * (sig2 (X n ω)) ^ ((2 + δ) / 2)))
    (hc : c1 < d1 / 2) :
    μ {ω | Tendsto (fun n => eNorm d (X n ω)) atTop atTop} = 0 := by
  classical
  obtain ⟨hα1, hα2⟩ := hα
  set ℱ := Filtration.natural X hX_meas with hℱ
  set O : Set (Fin d → ℝ) := {x | ∀ i, 0 ≤ x i} with hO
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  -- constants of the geometry
  set umin := Finset.univ.inf' Finset.univ_nonempty u with humin
  have humin0 : 0 < umin := (Finset.lt_inf'_iff _).2 fun i _ => hu_pos i
  have humin_le : ∀ i, umin ≤ u i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  obtain ⟨P, ρ, K, hρ0, hρ1, hK0, hPc, hPge, hPle, hPadd, hPsmul, hPcon⟩ :=
    exists_transverse_gauge hM_prim hM_nonneg hu_pos hv_pos hu_eig hv_eig huv_norm
  set eNv := eNorm d v with heNv
  have heNv0 : 0 ≤ eNv := eNorm_nonneg v
  set Kt := K * (1 + eNv) with hKt
  have hKt0 : 0 < Kt := mul_pos hK0 (by linarith)
  set Ko := Kt / umin with hKo
  have hKo0 : 0 ≤ Ko := div_nonneg hKt0.le humin0.le
  set Ko' := (1 + eNv) / umin with hKo'
  have hKo'0 : 0 ≤ Ko' := div_nonneg (by linarith) humin0.le
  have hPtr : ∀ z, P (tr u v z) ≤ Kt * eNorm d z := fun z => by
    have h1 := hPle (tr u v z)
    have h2 := eNorm_tr_le huu_norm z (v := v)
    calc P (tr u v z) ≤ K * eNorm d (tr u v z) := h1
      _ ≤ K * ((1 + eNv) * eNorm d z) := mul_le_mul_of_nonneg_left h2 hK0.le
      _ = Kt * eNorm d z := by rw [hKt]; ring
  have hNle : ∀ x ∈ O, eNorm d x ≤ (x ⬝ᵥ u) / umin := fun x hx =>
    eNorm_le_dotProduct_div humin0 hx humin_le
  have hnyle : ∀ x ∈ O, eNorm d (tr u v x) ≤ Ko' * (x ⬝ᵥ u) := fun x hx => by
    have h1 := eNorm_tr_le huu_norm x (v := v)
    have h2 := hNle x hx
    calc eNorm d (tr u v x) ≤ (1 + eNv) * eNorm d x := h1
      _ ≤ (1 + eNv) * ((x ⬝ᵥ u) / umin) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = Ko' * (x ⬝ᵥ u) := by rw [hKo']; ring
  have hpleK : ∀ x ∈ O, P (tr u v x) ≤ Ko * (x ⬝ᵥ u) := fun x hx => by
    calc P (tr u v x) ≤ Kt * eNorm d x := hPtr x
      _ ≤ Kt * ((x ⬝ᵥ u) / umin) := mul_le_mul_of_nonneg_left (hNle x hx) hKt0.le
      _ = Ko * (x ⬝ᵥ u) := by rw [hKo]; ring
  -- exponents and constants
  obtain ⟨β, γ, c2', Ch, Cg, hβ0, hβ1, hγ, hγ1, hc2', hCh, hCg, hh, hG, hh1⟩ :=
    exists_exponents hα1 hα2 hc2 hd2 hKo'0 hc1 hA1_h1 hA1_h1_zero (d := d) (Ko' := Ko')
  set δ' := min δ 1 with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ one_pos
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  have hδδ' : δ' ≤ δ := min_le_left _ _
  set Cs := d1 + 1 + d2 * Ko' ^ (1 + α) with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  obtain ⟨η', lam, η, agm, C, hη'0, hη'1, hlam0, hη0, hη1, hagm0, hpar⟩ :=
    exists_params_one (δ := δ) (δ' := δ') (ρ := ρ) (Ko := Ko) (Ko' := Ko') (bx := Kt) (d2 := d2)
      (A1 := A1) (Cs := Cs) hα2 hδ'0 hδδ' hβ0 hγ hγ1 hρ0 hρ1 hKo0 hKt0.le hc1 hc2' hc hA1pos
      hCh hCg hCs0 hh hG
  -- little-o thresholds
  set ηg := agm * umin / Kt with hηg
  have hηg0 : 0 < ηg := by positivity
  obtain ⟨af1, haf1⟩ := exists_bound_of_isLittleO hA1_f1 hη0
  obtain ⟨af2, haf2⟩ := exists_bound_of_isLittleO hA1_f2 hη0
  obtain ⟨ag0, hag0⟩ := exists_bound_of_isLittleO hg_littleo hηg0
  obtain ⟨s, hs0, hs2, hsη, hsmain⟩ := hpar (max 1 (max af1 (max af2 ag0)))
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hs0
  have hsf1 : af1 ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs0
  have hsf2 : af2 ≤ s :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hs0
  have hsg : ag0 ≤ s :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hs0
  have hP0 : ∀ y, 0 ≤ P y := fun y => (eNorm_nonneg y).trans (hPge y)
  -- the processes
  set Yp : ℕ → Ω → ℝ := fun n ω => X n ω ⬝ᵥ u with hYp
  set V : ℕ → Ω → ℝ := fun n ω =>
    log (max (Yp n ω) 1) + lam * (P (tr u v (X n ω)) ^ β / (max (Yp n ω) 1) ^ γ) with hV
  have hXa : StronglyAdapted ℱ X := Filtration.stronglyAdapted_natural hX_meas
  have hYa : StronglyAdapted ℱ Yp := fun n => by
    have : Yp n = (dotCLM u) ∘ X n := funext fun ω => (dotCLM_apply u _).symm
    rw [this]; exact (dotCLM u).continuous.comp_stronglyMeasurable (hXa n)
  have hpa : ∀ n, StronglyMeasurable[ℱ n] (fun ω => P (tr u v (X n ω))) := fun n =>
    (hPc.comp (continuous_tr u v)).comp_stronglyMeasurable (hXa n)
  have hnya : ∀ n, StronglyMeasurable[ℱ n] (fun ω => eNorm d (tr u v (X n ω))) := fun n =>
    (continuous_eNorm.comp (continuous_tr u v)).comp_stronglyMeasurable (hXa n)
  have hVa : StronglyAdapted ℱ V := fun n => by
    have hYm := (hYa n).measurable
    have hpm := (hpa n).measurable
    exact ((Real.measurable_log.comp (hYm.max measurable_const)).add (measurable_const.mul
      ((hpm.pow_const β).div ((hYm.max measurable_const).pow_const γ)))).stronglyMeasurable
  have hV0 : ∀ n ω, 0 ≤ V n ω := fun n ω =>
    add_nonneg (Real.log_nonneg (le_max_right _ _)) (mul_nonneg hlam0
      (div_nonneg (rpow_nonneg (hP0 _) _) (rpow_nonneg (by positivity) _)))
  have hVY : ∀ R : ℝ, ∃ K : ℝ, ∀ n ω, K ≤ Yp n ω → R ≤ V n ω := fun R => ⟨exp R, fun n ω h => by
    have h1 : R ≤ log (max (Yp n ω) 1) := by
      rw [le_log_iff_exp_le (by positivity)]; exact h.trans (le_max_left _ _)
    have h2 : 0 ≤ lam * (P (tr u v (X n ω)) ^ β / (max (Yp n ω) 1) ^ γ) :=
      mul_nonneg hlam0 (div_nonneg (rpow_nonneg (hP0 _) _) (rpow_nonneg (by positivity) _))
    simp only [hV]; linarith⟩
  have hstep : ∀ n (B : Set Ω), MeasurableSet[ℱ n] B → B ⊆ {ω | s < Yp n ω} →
      IntegrableOn (V n) B μ → IntegrableOn (V (n + 1)) B μ ∧
        ∫ ω in B, V (n + 1) ω ∂μ ≤ ∫ ω in B, V n ω ∂μ := by
    intro n B hB hBs hint
    have hFle := ℱ.le n
    have hBm : MeasurableSet B := hFle _ hB
    set Ξ : Ω → ℝ := fun ω => xi n ω ⬝ᵥ u with hΞdef
    set Q : Ω → ℝ := fun ω => eNorm d (xi n ω) ^ (2 + δ) with hQdef
    set S : Ω → ℝ := fun ω => sig2 (X n ω) with hSdef
    set T : Ω → ℝ := fun ω => A1 * S ω ^ ((2 + δ) / 2) with hTdef
    set Yf : Ω → ℝ := Yp n with hYf
    set pf : Ω → ℝ := fun ω => P (tr u v (X n ω)) with hpf
    set nyf : Ω → ℝ := fun ω => eNorm d (tr u v (X n ω)) with hnyf
    set φ0 : Ω → ℝ := fun ω => phi0One α δ' β γ ρ η' lam Ko agm Kt
      ((c1 + η) * Yf ω ^ α + c2' * nyf ω ^ α) (Cg * Yf ω ^ α) (Yf ω) (pf ω) with hφ0
    set φ1 : Ω → ℝ := fun ω => 1 / Yf ω with hφ1
    set φ2 : Ω → ℝ := fun ω => -(1 / (2 * Yf ω ^ 2)) with hφ2
    set φ3 : Ω → ℝ := fun ω => max (phi3One α δ δ' β γ η' lam Ko Kt (Cg * Yf ω ^ α) (Yf ω)) 0
      with hφ3
    -- the noise
    have hΞeq : Ξ = (dotCLM u) ∘ xi n := funext fun ω => (dotCLM_apply u _).symm
    have hΞint : Integrable Ξ μ := by rw [hΞeq]; exact (dotCLM u).integrable_comp (hxi_int n)
    have hmean : μ[Ξ | ℱ n] =ᵐ[μ] 0 := by
      rw [hΞeq]
      have h1 := (dotCLM u).comp_condExp_comm (hxi_int n) (m := ℱ n) (μ := μ)
      filter_upwards [h1, hxi_mean n] with ω h h'
      rw [← h]; simp [h']
    have hQm : AEStronglyMeasurable Q μ :=
      ((continuous_eNorm.measurable.comp (hxi_meas n).measurable).pow_const _).aestronglyMeasurable
    have hQ0 : ∀ ω, 0 ≤ Q ω := fun ω => rpow_nonneg (eNorm_nonneg _) _
    have hS0 : ∀ ω, 0 ≤ S ω := fun ω => hsig2_nonneg _ (hX_nonneg n ω)
    have hSm : AEStronglyMeasurable S μ := by
      have hc : Measurable (μ⁻[(fun ω => ENNReal.ofReal ((xi n ω ⬝ᵥ u) ^ 2)) | ℱ n]) :=
        (measurable_condLExp _ _ _).mono hFle le_rfl
      have : S =ᵐ[μ] fun ω =>
          (μ⁻[(fun ω => ENNReal.ofReal ((xi n ω ⬝ᵥ u) ^ 2)) | ℱ n] ω).toReal := by
        filter_upwards [hsig2_eq n] with ω h
        rw [h, ENNReal.toReal_ofReal (hS0 ω)]
      exact (hc.ennreal_toReal.aestronglyMeasurable).congr this.symm
    have hT0 : ∀ ω, 0 ≤ T ω := fun ω => mul_nonneg hA1pos.le (rpow_nonneg (hS0 ω) _)
    have hTm : AEStronglyMeasurable T μ :=
      ((hSm.aemeasurable.pow_const _).const_mul A1).aestronglyMeasurable
    -- the coefficients
    have hYm : Measurable[ℱ n] Yf := (hYa n).measurable
    have hpm : Measurable[ℱ n] pf := (hpa n).measurable
    have hnym : Measurable[ℱ n] nyf := (hnya n).measurable
    have hφ0m : StronglyMeasurable[ℱ n] φ0 := by
      refine Measurable.stronglyMeasurable ?_
      simp only [hφ0, phi0One, cnCoef]
      fun_prop
    have hφ1m : StronglyMeasurable[ℱ n] φ1 :=
      (measurable_const.div hYm).stronglyMeasurable
    have hφ2m : StronglyMeasurable[ℱ n] φ2 :=
      ((measurable_const.div (measurable_const.mul (hYm.pow_const 2))).neg).stronglyMeasurable
    have hφ3m : StronglyMeasurable[ℱ n] φ3 := by
      refine Measurable.stronglyMeasurable ?_
      simp only [hφ3, phi3One, cnCoef]
      fun_prop
    have hφ30 : ∀ ω, 0 ≤ φ3 ω := fun ω => le_max_right _ _
    -- pointwise facts on `B`
    have hpoint : ∀ ω ∈ B, s < Yf ω := fun ω hω => hBs hω
    have hxO : ∀ m ω, X m ω ∈ O := fun m ω => hX_nonneg m ω
    have hsfacts : ∀ ω ∈ B,
        (d1 - η) * Yf ω ^ (1 + α) - d2 * nyf ω ^ (1 + α) ≤ S ω ∧ S ω ≤ Cs * Yf ω ^ (1 + α) := by
      intro ω hω
      have hY := hpoint ω hω
      have hYpos : 0 < Yf ω := by linarith
      have hvar := hA1_var (X n ω) (hX_nonneg n ω) hYpos
      have hh2 := hA1_h2 (tr u v (X n ω))
      have hf2 := haf2 (X n ω) (hxO n ω) (by linarith)
      have hYa' : 0 < Yf ω ^ (1 + α) := rpow_pos_of_pos hYpos _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hYa'] at hf2
      have hny : nyf ω ≤ Ko' * Yf ω := hnyle _ (hxO n ω)
      have hny0 : 0 ≤ nyf ω := eNorm_nonneg _
      have hnyp : nyf ω ^ (1 + α) ≤ Ko' ^ (1 + α) * Yf ω ^ (1 + α) := by
        rw [← mul_rpow hKo'0 hYpos.le]; exact rpow_le_rpow hny0 hny (by linarith)
      have e1 : S ω = d1 * Yf ω ^ (1 + α) + h2 (tr u v (X n ω)) + f2 (X n ω) := hvar
      have hh2' := abs_le.1 hh2
      have hf2' := abs_le.1 hf2
      constructor
      · rw [e1]; linarith only [hh2'.1, hf2'.1]
      · rw [e1, hCs]
        have t1 := mul_le_mul_of_nonneg_left hnyp hd2
        have t2 := mul_le_mul_of_nonneg_right hη1 hYa'.le
        linarith only [hh2'.2, hf2'.2, t1, t2]
    have hφ3eq : ∀ ω ∈ B, φ3 ω = phi3One α δ δ' β γ η' lam Ko Kt (Cg * Yf ω ^ α) (Yf ω) := by
      intro ω hω
      obtain ⟨-, -, -, -, h, -⟩ := hsmain (Yf ω) agm (pf ω) (nyf ω) (S ω)
        (hpoint ω hω).le hagm0.le le_rfl (eNorm_nonneg _) (hPge _) (hpleK _ (hxO n ω))
        (hnyle _ (hxO n ω)) (hS0 ω) (hsfacts ω hω).1 (hsfacts ω hω).2
      exact max_eq_left h
    -- the pointwise one-step bound
    have hpt : ∀ ω ∈ B, V (n + 1) ω - V n ω ≤
        φ0 ω + φ1 ω * Ξ ω + φ2 ω * Ξ ω ^ 2 + φ3 ω * Q ω := by
      intro ω hω
      have hY := hpoint ω hω
      have hY2 : 2 ≤ Yf ω := by linarith
      have hYpos : 0 < Yf ω := by linarith
      have hx := hxO n ω
      have hx' := hxO (n + 1) ω
      have hdynY : Yp (n + 1) ω = Yf ω + g (X n ω) ⬝ᵥ u + Ξ ω := by
        simp only [hYp, hYf, hΞdef]; rw [hdyn n ω]; exact dotProduct_step hu_eig _ _ _
      have hY' : 0 ≤ Yp (n + 1) ω := dotProduct_nonneg_of_nonneg (hX_nonneg _ ω) hu_pos
      have hG0 : 0 ≤ g (X n ω) ⬝ᵥ u := dotProduct_nonneg_of_nonneg (hg_nonneg _ hx) hu_pos
      have hGeq : g (X n ω) ⬝ᵥ u = c1 * Yf ω ^ α + h1 (tr u v (X n ω)) + f1 (X n ω) :=
        hA1_drift (X n ω) hx hYpos
      have hf1 := haf1 (X n ω) hx (by simp only [hYf, hYp] at hY; linarith)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hYpos _)] at hf1
      have hh1' := hh1 (tr u v (X n ω))
      have hGup : g (X n ω) ⬝ᵥ u ≤ (c1 + η) * Yf ω ^ α + c2' * nyf ω ^ α := by
        rw [hGeq]; linarith only [(abs_le.1 hh1').2, (abs_le.1 hf1).2]
      have hGmax : g (X n ω) ⬝ᵥ u ≤ Cg * Yf ω ^ α := by
        have h1 := hG (Yf ω) (nyf ω) (by linarith) (eNorm_nonneg _) (hnyle _ hx)
        have h2 := mul_le_mul_of_nonneg_right hη1 (rpow_pos_of_pos hYpos α).le
        linarith only [hGup, h1, h2]
      have hΞle : |Ξ ω| ≤ eNorm d (xi n ω) := abs_dotProduct_le_eNorm huu_norm
      have hgx : eNorm d (g (X n ω)) ≤ ηg * eNorm d (X n ω) := by
        have hle : ag0 ≤ eNorm d (X n ω) :=
          hsg.trans (hY.le.trans (dotProduct_le_eNorm (x := X n ω) huu_norm))
        have h := hag0 (X n ω) hx hle
        rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (eNorm_nonneg _),
          abs_of_nonneg (eNorm_nonneg _)] at h
      have hpp : P (tr u v (X (n + 1) ω)) ≤ ρ * pf ω + agm * Yf ω + Kt * eNorm d (xi n ω) := by
        rw [hdyn n ω, tr_step hu_eig hv_eig]
        have h1 := hPadd (tr u v (X n ω) ᵥ* M + tr u v (g (X n ω))) (tr u v (xi n ω))
        have h2 := hPadd (tr u v (X n ω) ᵥ* M) (tr u v (g (X n ω)))
        have h3 := hPcon (tr u v (X n ω)) (tr_dotProduct huv_norm (X n ω))
        have h4 := hPtr (g (X n ω))
        have h5 := hPtr (xi n ω)
        have h6 : Kt * eNorm d (g (X n ω)) ≤ agm * Yf ω := by
          calc Kt * eNorm d (g (X n ω)) ≤ Kt * (ηg * eNorm d (X n ω)) :=
                mul_le_mul_of_nonneg_left hgx hKt0.le
            _ ≤ Kt * (ηg * (Yf ω / umin)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hNle _ hx) hηg0.le) hKt0.le
            _ = agm * Yf ω := by rw [hηg]; field_simp
        simp only [hpf]
        linarith only [h1, h2, h3, h4, h5, h6]
      have hpK : P (tr u v (X (n + 1) ω)) ≤ Ko * Yp (n + 1) ω := hpleK _ hx'
      have hYη : 1 ≤ (1 - η') * Yf ω :=
        hsη.trans (mul_le_mul_of_nonneg_left hY.le (by linarith))
      have hstep1 := step_le_one (α := α) (δ := δ) (δ' := δ') (β := β) (γ := γ) (ρ := ρ)
        (η' := η') (lam := lam) (Ko := Ko) (ag := agm) (bx := Kt)
        (Gup := (c1 + η) * Yf ω ^ α + c2' * nyf ω ^ α) (Gmax := Cg * Yf ω ^ α) hY2 hYη hdynY
        hY' hG0 hGup hGmax hΞle (hP0 _) (hP0 _) hpp hpK hδ'0.le hδ'1 hδδ' hβ0 hβ1
        (by rw [hγ]; linarith) hη'0 hη'1 hlam0 hρ0 hagm0.le hKt0.le hKo0
      have hmax : max (Yf ω) 1 = Yf ω := max_eq_left (by linarith)
      have hVn : V n ω = log (Yf ω) + lam * (pf ω ^ β / Yf ω ^ γ) := by
        simp only [hV, hYf, hpf] at hmax ⊢; rw [hmax]
      rw [hVn, hφ3eq ω hω]
      exact hstep1
    have hneg : ∀ ω ∈ B, φ0 ω + φ2 ω * S ω + φ3 ω * T ω ≤ 0 := by
      intro ω hω
      obtain ⟨h, -, -, -, -, -⟩ := hsmain (Yf ω) agm (pf ω) (nyf ω) (S ω)
        (hpoint ω hω).le hagm0.le le_rfl (eNorm_nonneg _) (hPge _) (hpleK _ (hxO n ω))
        (hnyle _ (hxO n ω)) (hS0 ω) (hsfacts ω hω).1 (hsfacts ω hω).2
      rw [hφ3eq ω hω]; exact h
    have hb0 : ∀ ω ∈ B, |φ0 ω| ≤ C := fun ω hω =>
      (hsmain (Yf ω) agm (pf ω) (nyf ω) (S ω)
        (hpoint ω hω).le hagm0.le le_rfl (eNorm_nonneg _) (hPge _) (hpleK _ (hxO n ω))
        (hnyle _ (hxO n ω)) (hS0 ω) (hsfacts ω hω).1 (hsfacts ω hω).2).2.1
    have hb1 : ∀ ω ∈ B, |φ1 ω| ≤ C := fun ω hω =>
      (hsmain (Yf ω) agm (pf ω) (nyf ω) (S ω)
        (hpoint ω hω).le hagm0.le le_rfl (eNorm_nonneg _) (hPge _) (hpleK _ (hxO n ω))
        (hnyle _ (hxO n ω)) (hS0 ω) (hsfacts ω hω).1 (hsfacts ω hω).2).2.2.1
    have hb2 : ∀ ω ∈ B, |φ2 ω| * S ω ≤ C := fun ω hω =>
      (hsmain (Yf ω) agm (pf ω) (nyf ω) (S ω)
        (hpoint ω hω).le hagm0.le le_rfl (eNorm_nonneg _) (hPge _) (hpleK _ (hxO n ω))
        (hnyle _ (hxO n ω)) (hS0 ω) (hsfacts ω hω).1 (hsfacts ω hω).2).2.2.2.1
    have hb3 : ∀ ω ∈ B, φ3 ω * T ω ≤ C := by
      intro ω hω
      rw [hφ3eq ω hω]
      exact (hsmain (Yf ω) agm (pf ω) (nyf ω) (S ω)
        (hpoint ω hω).le hagm0.le le_rfl (eNorm_nonneg _) (hPge _) (hpleK _ (hxO n ω))
        (hnyle _ (hxO n ω)) (hS0 ω) (hsfacts ω hω).1 (hsfacts ω hω).2).2.2.2.2.2
    have hΔm : AEStronglyMeasurable (fun ω => V (n + 1) ω - V n ω) μ :=
      ((hVa (n + 1)).mono (ℱ.le _)).aestronglyMeasurable.sub
        ((hVa n).mono hFle).aestronglyMeasurable
    have hL : IntegrableOn (fun ω => -V n ω) B μ := hint.neg
    have hLΔ : ∀ ω ∈ B, -V n ω ≤ V (n + 1) ω - V n ω := fun ω _ => by linarith [hV0 (n + 1) ω]
    obtain ⟨hΔi, hΔle⟩ := integrableOn_and_setIntegral_le_zero hFle (C := C) hB hΞint hQm hQ0
      hSm hS0 hTm hT0 hmean (hsig2_eq n) (hA2 n) hφ0m hφ1m hφ2m hφ3m hb0 hb1 hb2 hb3 hφ30 hΔm hL
      hLΔ hpt hneg
    have hVint : IntegrableOn (V (n + 1)) B μ :=
      (hΔi.add hint).congr_fun (fun ω _ => by simp) hBm
    refine ⟨hVint, ?_⟩
    have e : ∫ ω in B, V (n + 1) ω ∂μ =
        ∫ ω in B, (V (n + 1) ω - V n ω) ∂μ + ∫ ω in B, V n ω ∂μ := by
      rw [← integral_add hΔi hint]; congr 1; funext ω; ring
    linarith
  have hmain := measure_tendsto_atTop_eq_zero ℱ hYa hVa hV0 hVY hstep
  refine measure_mono_null (fun ω hω => ?_) hmain
  simp only [mem_ofPred_eq] at hω ⊢
  have hle : ∀ n, umin * eNorm d (X n ω) ≤ Yp n ω := fun n => by
    have := hNle (X n ω) (hX_nonneg n ω)
    rw [le_div_iff₀ humin0] at this; simp only [hYp]; linarith
  exact tendsto_atTop_mono hle (hω.const_mul_atTop humin0)

end

section

open Set Real Filter Topology

/-- The constant term of the one-step bound in the second criterion. -/
private noncomputable def phi0Two (α δ' β κ q ρ η' lam Ko ag bx Glow Gmax Y p : ℝ) : ℝ :=
  Y ^ (-q) * (-(q * Glow / Y) +
      q * (1 + q) / 2 * ((Gmax ^ 2 + 2 * Gmax * Y ^ ((1 + α) / 2)) / Y ^ 2) +
      40 * ((Gmax ^ (2 + δ') + (Y ^ ((1 + α) / 2)) ^ (2 + δ')) / Y ^ (2 + δ'))) +
    8 * (Y ^ ((1 + α) / 2)) ^ (2 + δ') / Y ^ (2 + δ') +
    lam * ((ρ ^ β * p ^ β + ag ^ β * Y ^ β + bx ^ β * (Y ^ ((1 + α) / 2)) ^ β) /
      ((1 - η') * Y) ^ κ - p ^ β / Y ^ κ) +
    lam * Ko ^ β * (Y ^ ((1 + α) / 2)) ^ (2 + δ') / (η' * Y) ^ (2 + δ')

/-- The coefficient of `n^(2 + δ)` in the one-step bound in the second criterion. -/
private noncomputable def phi3Two (α δ δ' β κ q η' lam Ko bx Gmax Y : ℝ) : ℝ :=
  Y ^ (-q) * (q * (1 + q) * Gmax / (Y ^ 2 * (Y ^ ((1 + α) / 2)) ^ (1 + δ)) +
      40 / (Y ^ (2 + δ') * (Y ^ ((1 + α) / 2)) ^ (δ - δ'))) +
    8 / (Y ^ (2 + δ') * (Y ^ ((1 + α) / 2)) ^ (δ - δ')) +
    lam * bx ^ β / (((1 - η') * Y) ^ κ * (Y ^ ((1 + α) / 2)) ^ (2 + δ - β)) +
    lam * Ko ^ β / ((η' * Y) ^ (2 + δ') * (Y ^ ((1 + α) / 2)) ^ (δ - δ'))

/-- **The one-step pointwise bound of the second criterion**, for
`W = Y^(-q) + λ p^β / Y^κ`. -/
private theorem step_le_two {α δ δ' β κ q ρ η' lam Ko ag bx Glow Gmax : ℝ}
    {Y Y' G Ξ n p p' : ℝ} (hY : 2 ≤ Y) (hYη : 1 ≤ (1 - η') * Y) (hdyn : Y' = Y + G + Ξ)
    (hY' : 0 ≤ Y') (hG : 0 ≤ G) (hGlow : Glow ≤ G) (hGmax : G ≤ Gmax) (hΞ : |Ξ| ≤ n)
    (hp : 0 ≤ p) (hp' : 0 ≤ p') (hpp : p' ≤ ρ * p + ag * Y + bx * n) (hpK : p' ≤ Ko * Y')
    (hδ' : 0 ≤ δ') (hδ'1 : δ' ≤ 1) (hδδ' : δ' ≤ δ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hβκ : β ≤ κ)
    (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hη0 : 0 < η') (hη1 : η' ≤ 1 / 2) (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ) (hag : 0 ≤ ag)
    (hbx : 0 ≤ bx) (hKo : 0 ≤ Ko) :
    ((max Y' 1) ^ (-q) + lam * (p' ^ β / (max Y' 1) ^ κ)) - (Y ^ (-q) + lam * (p ^ β / Y ^ κ)) ≤
      phi0Two α δ' β κ q ρ η' lam Ko ag bx Glow Gmax Y p + (-(Y ^ (-q) * q / Y)) * Ξ +
        (Y ^ (-q) * (q * (1 + q) / 2) / Y ^ 2) * Ξ ^ 2 +
        phi3Two α δ δ' β κ q η' lam Ko bx Gmax Y * n ^ (2 + δ) := by
  have hYpos : 0 < Y := by linarith
  have hn : 0 ≤ n := (abs_nonneg _).trans hΞ
  have hGm0 : 0 ≤ Gmax := hG.trans hGmax
  set b := Y ^ ((1 + α) / 2) with hb
  have hbpos : 0 < b := rpow_pos_of_pos hYpos _
  set r' := 2 + δ'
  have hYn : Y - n ≤ Y' := by have := neg_abs_le Ξ; linarith
  have hYq : 0 < Y ^ (-q) := rpow_pos_of_pos hYpos _
  -- the power part
  have hpow := rpow_neg_step_le hY hdyn hY' hG hΞ hδ' hδ'1 hq0 hq1
  -- the correction
  have hcor := correction_step_le (r := r') hβ0.le hβ1 hβκ hη0 hη1 hYη hYn hp hp' hρ hag hbx
    hKo hn (by positivity) hpp hpK
  -- conversions of the noise powers
  have hc1 := rpow_le_add_div (t := n) (r := 1) (R := 2 + δ) hn hbpos zero_le_one (by linarith)
  have hcr := rpow_le_add_div (t := n) (r := r') (R := 2 + δ) hn hbpos (by positivity)
    (by simp only [r']; linarith)
  have hcβ := rpow_le_add_div (t := n) (r := β) (R := 2 + δ) hn hbpos hβ0.le (by linarith)
  rw [rpow_one, rpow_one] at hc1
  have e1 : 2 + δ - 1 = 1 + δ := by ring
  have e2 : 2 + δ - r' = δ - δ' := by simp only [r']; ring
  rw [e1] at hc1
  rw [e2] at hcr
  have hY2 : 0 < Y ^ 2 := by positivity
  have hYr : 0 < Y ^ r' := rpow_pos_of_pos hYpos _
  have hηYr : 0 < (η' * Y) ^ r' := rpow_pos_of_pos (by positivity) _
  have hηY : 0 < (1 - η') * Y := by linarith
  set D := ((1 - η') * Y) ^ κ
  have hD : 0 < D := rpow_pos_of_pos hηY _
  set B1 := b ^ (1 + δ)
  set B2 := b ^ (δ - δ')
  set B3 := b ^ (2 + δ - β)
  have hB1 : 0 < B1 := rpow_pos_of_pos hbpos _
  have hB2 : 0 < B2 := rpow_pos_of_pos hbpos _
  have hB3 : 0 < B3 := rpow_pos_of_pos hbpos _
  set Q := n ^ (2 + δ)
  -- the inner bracket
  have hin : -(q * G / Y) - q * Ξ / Y + q * (1 + q) / 2 * ((G ^ 2 + 2 * G * n + Ξ ^ 2) / Y ^ 2) +
      40 * ((G ^ r' + n ^ r') / Y ^ r') ≤
      (-(q * Glow / Y) + q * (1 + q) / 2 * ((Gmax ^ 2 + 2 * Gmax * b) / Y ^ 2) +
        40 * ((Gmax ^ r' + b ^ r') / Y ^ r')) + (-(q / Y)) * Ξ + (q * (1 + q) / 2 / Y ^ 2) * Ξ ^ 2 +
      (q * (1 + q) * Gmax / (Y ^ 2 * B1) + 40 / (Y ^ r' * B2)) * Q := by
    have t1 : -(q * G / Y) ≤ -(q * Glow / Y) := by
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hGlow hq0.le) hYpos.le
      linarith
    have t2 : G ^ 2 ≤ Gmax ^ 2 := pow_le_pow_left₀ hG hGmax 2
    have t3 : G * n ≤ Gmax * b + Gmax / B1 * Q := by
      have := mul_le_mul hGmax hc1 hn hGm0
      calc G * n ≤ Gmax * (b + Q / B1) := this
        _ = Gmax * b + Gmax / B1 * Q := by ring
    have t4 : G ^ r' ≤ Gmax ^ r' := rpow_le_rpow hG hGmax (by positivity)
    have hq2 : 0 ≤ q * (1 + q) / 2 := by positivity
    have s1 : q * (1 + q) / 2 * ((G ^ 2 + 2 * G * n + Ξ ^ 2) / Y ^ 2) ≤
        q * (1 + q) / 2 * ((Gmax ^ 2 + 2 * Gmax * b) / Y ^ 2) + (q * (1 + q) / 2 / Y ^ 2) * Ξ ^ 2 +
          q * (1 + q) * Gmax / (Y ^ 2 * B1) * Q := by
      have h : (G ^ 2 + 2 * G * n + Ξ ^ 2) / Y ^ 2 ≤
          (Gmax ^ 2 + 2 * Gmax * b) / Y ^ 2 + Ξ ^ 2 / Y ^ 2 + 2 * (Gmax / B1 * Q) / Y ^ 2 := by
        rw [← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hY2.le
      have := mul_le_mul_of_nonneg_left h hq2
      calc q * (1 + q) / 2 * ((G ^ 2 + 2 * G * n + Ξ ^ 2) / Y ^ 2)
          ≤ q * (1 + q) / 2 * ((Gmax ^ 2 + 2 * Gmax * b) / Y ^ 2 + Ξ ^ 2 / Y ^ 2 +
            2 * (Gmax / B1 * Q) / Y ^ 2) := this
        _ = _ := by field_simp
    have s2 : 40 * ((G ^ r' + n ^ r') / Y ^ r') ≤
        40 * ((Gmax ^ r' + b ^ r') / Y ^ r') + 40 / (Y ^ r' * B2) * Q := by
      have h : (G ^ r' + n ^ r') / Y ^ r' ≤ (Gmax ^ r' + b ^ r') / Y ^ r' + Q / B2 / Y ^ r' := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hYr.le
      have := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 40)
      calc 40 * ((G ^ r' + n ^ r') / Y ^ r') ≤ 40 * ((Gmax ^ r' + b ^ r') / Y ^ r' +
            Q / B2 / Y ^ r') := this
        _ = _ := by field_simp
    have e3 : -(q * Ξ / Y) = (-(q / Y)) * Ξ := by ring
    linarith
  -- the drop term
  have hdrop : (2 * n / Y) ^ r' ≤ 8 * b ^ r' / Y ^ r' + 8 / (Y ^ r' * B2) * Q := by
    have h2 : (2 * n / Y) ^ r' ≤ 8 * (n ^ r' / Y ^ r') := by
      rw [div_rpow (by positivity) hYpos.le, mul_rpow (by norm_num) hn, mul_div_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (2 : ℝ) ^ r' ≤ 2 ^ (3 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num)
            (by simp only [r']; linarith)
        _ = 8 := by norm_num
    have h3 : 8 * (n ^ r' / Y ^ r') ≤ 8 * b ^ r' / Y ^ r' + 8 / (Y ^ r' * B2) * Q := by
      have : n ^ r' / Y ^ r' ≤ (b ^ r' + Q / B2) / Y ^ r' :=
        div_le_div_of_nonneg_right hcr hYr.le
      calc 8 * (n ^ r' / Y ^ r') ≤ 8 * ((b ^ r' + Q / B2) / Y ^ r') :=
            mul_le_mul_of_nonneg_left this (by norm_num)
        _ = _ := by field_simp
    linarith
  -- the correction, expanded
  have hB : lam * (p' ^ β / (max Y' 1) ^ κ) ≤
      lam * ((ρ ^ β * p ^ β + ag ^ β * Y ^ β + bx ^ β * b ^ β) / D) +
        lam * bx ^ β / (D * B3) * Q + lam * Ko ^ β * b ^ r' / (η' * Y) ^ r' +
        lam * Ko ^ β / ((η' * Y) ^ r' * B2) * Q := by
    have h1 : bx ^ β * n ^ β ≤ bx ^ β * b ^ β + bx ^ β * (Q / B3) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hcβ (rpow_nonneg hbx _)
    have h2 : Ko ^ β * (n / (η' * Y)) ^ r' ≤
        Ko ^ β * b ^ r' / (η' * Y) ^ r' + Ko ^ β / ((η' * Y) ^ r' * B2) * Q := by
      rw [div_rpow hn (by positivity)]
      have : n ^ r' / (η' * Y) ^ r' ≤ (b ^ r' + Q / B2) / (η' * Y) ^ r' :=
        div_le_div_of_nonneg_right hcr hηYr.le
      calc Ko ^ β * (n ^ r' / (η' * Y) ^ r') ≤ Ko ^ β * ((b ^ r' + Q / B2) / (η' * Y) ^ r') :=
            mul_le_mul_of_nonneg_left this (rpow_nonneg hKo _)
        _ = _ := by field_simp
    have h3 : (ρ ^ β * p ^ β + ag ^ β * Y ^ β + bx ^ β * n ^ β) / D ≤
        (ρ ^ β * p ^ β + ag ^ β * Y ^ β + bx ^ β * b ^ β) / D + bx ^ β / (D * B3) * Q := by
      have : (ρ ^ β * p ^ β + ag ^ β * Y ^ β + bx ^ β * n ^ β) / D ≤
          (ρ ^ β * p ^ β + ag ^ β * Y ^ β + bx ^ β * b ^ β + bx ^ β * (Q / B3)) / D :=
        div_le_div_of_nonneg_right (by linarith) hD.le
      calc _ ≤ _ := this
        _ = _ := by field_simp
    have h4 : p' ^ β / (max Y' 1) ^ κ ≤
        (ρ ^ β * p ^ β + ag ^ β * Y ^ β + bx ^ β * b ^ β) / D + bx ^ β / (D * B3) * Q +
          (Ko ^ β * b ^ r' / (η' * Y) ^ r' + Ko ^ β / ((η' * Y) ^ r' * B2) * Q) := by
      linarith [hcor]
    have := mul_le_mul_of_nonneg_left h4 hlam
    calc lam * (p' ^ β / (max Y' 1) ^ κ) ≤ _ := this
      _ = _ := by ring
  -- assemble
  have hmul := mul_le_mul_of_nonneg_left hin hYq.le
  simp only [phi0Two, phi3Two]
  have e4 : Y ^ (-q) * ((-(q * Glow / Y) + q * (1 + q) / 2 * ((Gmax ^ 2 + 2 * Gmax * b) / Y ^ 2) +
        40 * ((Gmax ^ r' + b ^ r') / Y ^ r')) + (-(q / Y)) * Ξ + (q * (1 + q) / 2 / Y ^ 2) * Ξ ^ 2 +
      (q * (1 + q) * Gmax / (Y ^ 2 * B1) + 40 / (Y ^ r' * B2)) * Q) =
      Y ^ (-q) * (-(q * Glow / Y) + q * (1 + q) / 2 * ((Gmax ^ 2 + 2 * Gmax * b) / Y ^ 2) +
        40 * ((Gmax ^ r' + b ^ r') / Y ^ r')) + (-(Y ^ (-q) * q / Y)) * Ξ +
      (Y ^ (-q) * (q * (1 + q) / 2) / Y ^ 2) * Ξ ^ 2 +
      Y ^ (-q) * (q * (1 + q) * Gmax / (Y ^ 2 * B1) + 40 / (Y ^ r' * B2)) * Q := by ring
  rw [e4] at hmul
  linarith [hpow, hmul, hdrop, hB]

set_option maxHeartbeats 1000000 in
-- The choice of the parameters and the bounds they give form one long elaboration.
/-- **Choice of parameters for the second criterion.** -/
private theorem exists_params_two {α δ δ' β γ ρ Ko Ko' bx c1 c2' d1 d2 A1 Ch Cg Cs : ℝ}
    (hα2 : α < 1) (hδ' : 0 < δ') (hδδ' : δ' ≤ δ) (hβ0 : 0 < β) (hγ : γ = β + 1 - α)
    (hγ1 : 1 ≤ γ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hKo : 0 ≤ Ko) (hbx : 0 ≤ bx)
    (hc1 : 0 < c1) (hc2' : 0 ≤ c2') (hd1 : 0 < d1) (hcd : d1 / 2 < c1)
    (hA1 : 0 < A1) (hCh : 0 ≤ Ch) (hCg : 0 ≤ Cg) (hCs : 0 ≤ Cs)
    (hh : ∀ Y p ny : ℝ, 1 ≤ Y → 0 ≤ ny → ny ≤ p → ny ≤ Ko' * Y →
      c2' * ny ^ α / Y + d2 * ny ^ (1 + α) / (2 * Y ^ 2) ≤ Ch * (p ^ β / Y ^ γ))
    (hG : ∀ Y ny : ℝ, 1 ≤ Y → 0 ≤ ny → ny ≤ Ko' * Y →
      (c1 + 1) * Y ^ α + c2' * ny ^ α ≤ Cg * Y ^ α) :
    ∃ q η' lam η agm C : ℝ, 0 < q ∧ q ≤ 1 / 2 ∧ 0 < η' ∧ η' ≤ 1 / 2 ∧ 0 ≤ lam ∧ 0 < η ∧
      η ≤ 1 ∧ 0 < agm ∧
      ∀ s0 : ℝ, ∃ s, s0 ≤ s ∧ 2 ≤ s ∧ 1 ≤ (1 - η') * s ∧
        ∀ Y ag p ny S : ℝ, s ≤ Y → 0 ≤ ag → ag ≤ agm → 0 ≤ ny → ny ≤ p → p ≤ Ko * Y →
          ny ≤ Ko' * Y → 0 ≤ S → S ≤ (d1 + η) * Y ^ (1 + α) + d2 * ny ^ (1 + α) →
          S ≤ Cs * Y ^ (1 + α) →
          phi0Two α δ' β (γ + q) q ρ η' lam Ko ag bx ((c1 - η) * Y ^ α - c2' * ny ^ α)
              (Cg * Y ^ α) Y p + (Y ^ (-q) * (q * (1 + q) / 2) / Y ^ 2) * S +
              phi3Two α δ δ' β (γ + q) q η' lam Ko bx (Cg * Y ^ α) Y * (A1 * S ^ ((2 + δ) / 2))
                ≤ 0 ∧
            |phi0Two α δ' β (γ + q) q ρ η' lam Ko ag bx ((c1 - η) * Y ^ α - c2' * ny ^ α)
              (Cg * Y ^ α) Y p| ≤ C ∧ |(-(Y ^ (-q) * q / Y))| ≤ C ∧
            |Y ^ (-q) * (q * (1 + q) / 2) / Y ^ 2| * S ≤ C ∧
            0 ≤ phi3Two α δ δ' β (γ + q) q η' lam Ko bx (Cg * Y ^ α) Y ∧
            phi3Two α δ δ' β (γ + q) q η' lam Ko bx (Cg * Y ^ α) Y * (A1 * S ^ ((2 + δ) / 2)) ≤
              C := by
  -- the exponent `q`
  set q := min (1 / 2) (min ((2 * c1 / d1 - 1) / 2) ((1 - α) * δ' / 4)) with hqdef
  have hcd' : 0 < 2 * c1 / d1 - 1 := by
    rw [sub_pos, lt_div_iff₀ hd1]; linarith
  have hq0 : 0 < q := lt_min (by norm_num) (lt_min (by linarith)
    (by have := mul_pos (sub_pos.2 hα2) hδ'; linarith))
  have hq12 : q ≤ 1 / 2 := min_le_left _ _
  have hq1 : q ≤ 1 := by linarith
  have hqc : q ≤ (2 * c1 / d1 - 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hqδ : q ≤ (1 - α) * δ' / 4 := (min_le_right _ _).trans (min_le_right _ _)
  set κ := γ + q with hκ
  have hβκ : β - κ = α - 1 - q := by rw [hκ, hγ]; ring
  have hκ1 : 1 ≤ κ := by linarith
  have hκpos : 0 < κ := by linarith
  set m := c1 - (1 + q) * d1 / 2 with hm
  have hm0 : 0 < m := by
    have h1 : q * d1 ≤ (2 * c1 / d1 - 1) / 2 * d1 := mul_le_mul_of_nonneg_right hqc hd1.le
    have h2 : (2 * c1 / d1 - 1) / 2 * d1 = c1 - d1 / 2 := by field_simp
    rw [hm]; linarith
  set ρβ := ρ ^ β with hρβ
  have hρβ0 : 0 ≤ ρβ := rpow_nonneg hρ0 _
  have hρβ1 : ρβ < 1 := rpow_lt_one hρ0 hρ1 hβ0
  set η' := min (1 / 2) ((1 - ρβ) / (4 * κ)) with hη'
  have hη'0 : 0 < η' := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hη'1 : η' ≤ 1 / 2 := min_le_left _ _
  have hη'2 : κ * η' ≤ (1 - ρβ) / 4 := by
    have := min_le_right (1 / 2) ((1 - ρβ) / (4 * κ))
    calc κ * η' ≤ κ * ((1 - ρβ) / (4 * κ)) := mul_le_mul_of_nonneg_left this hκpos.le
      _ = (1 - ρβ) / 4 := by field_simp
  have hbern : 1 - κ * η' ≤ (1 - η') ^ κ := by
    have := one_add_mul_self_le_rpow_one_add (s := -η') (by linarith) hκ1
    rw [← sub_eq_add_neg] at this; linarith
  set D0 := (1 - η') ^ κ with hD0
  have hD0pos : 0 < D0 := rpow_pos_of_pos (by linarith) _
  have hcontr : ρβ / D0 ≤ (1 + ρβ) / 2 := by
    rw [div_le_iff₀ hD0pos]
    have h1 : (1 + ρβ) / 2 * (1 - (1 - ρβ) / 4) ≤ (1 + ρβ) / 2 * D0 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  set θ := (1 - ρβ) / 2 with hθ
  have hθ0 : 0 < θ := by rw [hθ]; linarith
  set lam := q * (1 + q) * Ch / θ with hlam
  have hlam0 : 0 ≤ lam := div_nonneg (by positivity) hθ0.le
  have hlamθ : lam * θ = q * (1 + q) * Ch := div_mul_cancel₀ _ hθ0.ne'
  set η := min 1 (m / 8) with hη
  have hη0 : 0 < η := lt_min one_pos (by linarith)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηm : η ≤ m / 8 := min_le_right _ _
  set X := min 1 (q * m * D0 / (4 * (lam + 1))) with hX
  have hX0 : 0 < X := lt_min one_pos (by positivity)
  set agm := X ^ (1 / β) with hagm
  have hagm0 : 0 < agm := rpow_pos_of_pos hX0 _
  have hagmβ : agm ^ β = X := by
    rw [hagm, ← rpow_mul hX0.le, one_div_mul_cancel hβ0.ne', rpow_one]
  have hagterm : lam * X / D0 ≤ q * m / 4 := by
    have hXle : X ≤ q * m * D0 / (4 * (lam + 1)) := min_le_right _ _
    rw [div_le_iff₀ hD0pos]
    calc lam * X ≤ lam * (q * m * D0 / (4 * (lam + 1))) := mul_le_mul_of_nonneg_left hXle hlam0
      _ ≤ q * m / 4 * D0 := by
          rw [show lam * (q * m * D0 / (4 * (lam + 1))) = q * m / 4 * D0 * (lam / (lam + 1)) by
            field_simp]
          have : lam / (lam + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          exact mul_le_of_le_one_right (by positivity) this
  -- constants for the small terms
  set r' := 2 + δ' with hr'
  set Cn := lam * Ko ^ β / η' ^ r' with hCn
  have hCn0 : 0 ≤ Cn := by positivity
  set Ksm := A1 * Cs ^ ((2 + δ) / 2) with hKsm
  have hKsm0 : 0 ≤ Ksm := by positivity
  set Cb := lam * bx ^ β / D0 with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  set ε := q * m / 64 with hε
  have hε0 : 0 < ε := by positivity
  set E2 := α - 1 - q with hE2
  have hκa : 0 < 1 - α := by linarith
  have hκ1' : 0 < (1 - α) / 2 := by linarith
  have hκ2 : 0 < (1 - α) * (1 + δ') := mul_pos (by linarith) (by linarith)
  have hκ3 : 0 < (1 - α) * δ' / 2 := by have := mul_pos (sub_pos.2 hα2) hδ'; linarith
  have hκd : 0 < (1 - α) * δ' / 2 - q := by have := mul_pos (sub_pos.2 hα2) hδ'; linarith
  have hκ5 : 0 < β * (1 - α) / 2 := by have := mul_pos hβ0 (sub_pos.2 hα2); linarith
  have hc30 : 0 ≤ q * (1 + q) / 2 := by positivity
  have ev : ∀ᶠ Y in atTop,
      (q * (1 + q) / 2 * Cg ^ 2 * Y ^ (E2 - (1 - α)) ≤ ε * Y ^ E2) ∧
      (q * (1 + q) / 2 * (2 * Cg) * Y ^ (E2 - (1 - α) / 2) ≤ ε * Y ^ E2) ∧
      (40 * Cg ^ r' * Y ^ (E2 - (1 - α) * (1 + δ')) ≤ ε * Y ^ E2) ∧
      (40 * Y ^ (E2 - (1 - α) * δ' / 2) ≤ ε * Y ^ E2) ∧
      (8 * Y ^ (E2 - ((1 - α) * δ' / 2 - q)) ≤ ε * Y ^ E2) ∧
      (Cb * Y ^ (E2 - β * (1 - α) / 2) ≤ ε * Y ^ E2) ∧
      (Cn * Y ^ (E2 - ((1 - α) * δ' / 2 - q)) ≤ ε * Y ^ E2) ∧
      (q * (1 + q) * Cg * Ksm * Y ^ (E2 - (1 - α) / 2) ≤ ε * Y ^ E2) ∧
      (40 * Ksm * Y ^ (E2 - (1 - α) * δ' / 2) ≤ ε * Y ^ E2) ∧
      (8 * Ksm * Y ^ (E2 - ((1 - α) * δ' / 2 - q)) ≤ ε * Y ^ E2) ∧
      (Cb * Ksm * Y ^ (E2 - β * (1 - α) / 2) ≤ ε * Y ^ E2) ∧
      (Cn * Ksm * Y ^ (E2 - ((1 - α) * δ' / 2 - q)) ≤ ε * Y ^ E2) :=
    (eventually_mul_rpow_sub_le hκa hε0).and <| (eventually_mul_rpow_sub_le hκ1' hε0).and <|
      (eventually_mul_rpow_sub_le hκ2 hε0).and <| (eventually_mul_rpow_sub_le hκ3 hε0).and <|
      (eventually_mul_rpow_sub_le hκd hε0).and <| (eventually_mul_rpow_sub_le hκ5 hε0).and <|
      (eventually_mul_rpow_sub_le hκd hε0).and <| (eventually_mul_rpow_sub_le hκ1' hε0).and <|
      (eventually_mul_rpow_sub_le hκ3 hε0).and <| (eventually_mul_rpow_sub_le hκd hε0).and <|
      (eventually_mul_rpow_sub_le hκ5 hε0).and (eventually_mul_rpow_sub_le hκd hε0)
  obtain ⟨s1, hs1⟩ := eventually_atTop.1 ev
  set C : ℝ := q * Cg + 12 * ε + lam * (ρβ / D0 * Ko ^ β + X / D0) + lam * Ko ^ β + 1 + Cs + 1
    with hC
  refine ⟨q, η', lam, η, agm, C, hq0, hq12, hη'0, hη'1, hlam0, hη0, hη1, hagm0, fun s0 => ?_⟩
  refine ⟨max s0 (max 2 (max (2 / (1 - η')) s1)), le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _), ?_, ?_⟩
  · have h1 : 2 / (1 - η') ≤ max s0 (max 2 (max (2 / (1 - η')) s1)) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h2 : 0 < 1 - η' := by linarith
    rw [div_le_iff₀ h2] at h1
    have h3 : (1 - η') * max s0 (max 2 (max (2 / (1 - η')) s1)) =
        max s0 (max 2 (max (2 / (1 - η')) s1)) * (1 - η') := mul_comm _ _
    linarith
  intro Y ag p ny S hY hag0 hag hny0 hnyp hpK hnyK hS0 hSup' hSup
  have hYs1 : s1 ≤ Y := ((le_max_right _ _).trans ((le_max_right _ _).trans
    (le_max_right _ _))).trans hY
  have hY2 : 2 ≤ Y := ((le_max_left _ _).trans (le_max_right _ _)).trans hY
  have hYpos : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hs1 Y hYs1
  have hp0 : 0 ≤ p := hny0.trans hnyp
  set b := Y ^ ((1 + α) / 2) with hb
  have hbpos : 0 < b := rpow_pos_of_pos hYpos _
  set YE := Y ^ E2 with hYE
  have hYE0 : 0 < YE := rpow_pos_of_pos hYpos _
  have hYE1 : YE ≤ 1 := rpow_le_one_of_one_le_of_nonpos hY1 (by rw [hE2]; linarith)
  have hYq0 : 0 < Y ^ (-q) := rpow_pos_of_pos hYpos _
  have hYκ : 0 < Y ^ κ := rpow_pos_of_pos hYpos _
  have hYγ : 0 < Y ^ γ := rpow_pos_of_pos hYpos _
  have hDY : ((1 - η') * Y) ^ κ = D0 * Y ^ κ := mul_rpow (by linarith) hYpos.le
  have hY2pos : 0 < Y ^ 2 := by positivity
  have hYr : 0 < Y ^ r' := rpow_pos_of_pos hYpos _
  have hmul : ∀ a c : ℝ, Y ^ a * Y ^ c = Y ^ (a + c) := fun a c => (rpow_add hYpos a c).symm
  have hdiv : ∀ a c : ℝ, Y ^ a / Y ^ c = Y ^ (a - c) := fun a c => rpow_div_self_eq hYpos a c
  have hbp : ∀ r : ℝ, b ^ r = Y ^ ((1 + α) / 2 * r) := fun r => (rpow_mul hYpos.le _ _).symm
  have hsq : Y ^ 2 = Y ^ (2 : ℝ) := sq_eq_rpow Y
  have hY1r : Y = Y ^ (1 : ℝ) := (rpow_one Y).symm
  -- `p^β / Y^κ ≤ Ko^β YE`
  have hpY : p ^ β / Y ^ κ ≤ Ko ^ β * YE := by
    rw [div_le_iff₀ hYκ]
    calc p ^ β ≤ (Ko * Y) ^ β := rpow_le_rpow hp0 hpK hβ0.le
      _ = Ko ^ β * Y ^ β := mul_rpow hKo hYpos.le
      _ = Ko ^ β * YE * Y ^ κ := by
          rw [hYE, mul_assoc, hmul]; congr 2; rw [hE2]; linarith [hβκ]
  have hpY0 : 0 ≤ p ^ β / Y ^ κ := by positivity
  have hYqγ : Y ^ (-q) * (p ^ β / Y ^ γ) = p ^ β / Y ^ κ := by
    rw [hκ, rpow_add hYpos, rpow_neg hYpos.le]; field_simp
  -- the drift and variance terms
  have i_drift : Y ^ (-q) * (-(q * ((c1 - η) * Y ^ α - c2' * ny ^ α) / Y)) =
      -(q * (c1 - η)) * YE + q * (Y ^ (-q) * (c2' * ny ^ α / Y)) := by
    have : Y ^ (-q) * Y ^ α / Y = YE := by
      rw [hYE, hmul, ← rpow_sub_one hYpos.ne']; congr 1; rw [hE2]; ring
    rw [← this]; ring
  have i_var : Y ^ (-q) * (q * (1 + q) / 2) / Y ^ 2 * S ≤
      q * (1 + q) / 2 * (d1 + η) * YE +
        q * (1 + q) / 2 * (Y ^ (-q) * (d2 * ny ^ (1 + α) / Y ^ 2)) := by
    have hc : 0 ≤ Y ^ (-q) * (q * (1 + q) / 2) / Y ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hSup' hc
    have e : Y ^ (-q) * Y ^ (1 + α) / Y ^ 2 = YE := by
      rw [hYE, hmul, hsq, hdiv]; congr 1; rw [hE2]; ring
    calc Y ^ (-q) * (q * (1 + q) / 2) / Y ^ 2 * S
        ≤ Y ^ (-q) * (q * (1 + q) / 2) / Y ^ 2 * ((d1 + η) * Y ^ (1 + α) + d2 * ny ^ (1 + α)) := h1
      _ = q * (1 + q) / 2 * (d1 + η) * (Y ^ (-q) * Y ^ (1 + α) / Y ^ 2) +
          q * (1 + q) / 2 * (Y ^ (-q) * (d2 * ny ^ (1 + α) / Y ^ 2)) := by ring
      _ = _ := by rw [e]
  have i_h : q * (Y ^ (-q) * (c2' * ny ^ α / Y)) +
      q * (1 + q) / 2 * (Y ^ (-q) * (d2 * ny ^ (1 + α) / Y ^ 2))
      ≤ q * (1 + q) * Ch * (p ^ β / Y ^ κ) := by
    have h := hh Y p ny hY1 hny0 hnyp hnyK
    have h1 : 0 ≤ Y ^ (-q) * (c2' * ny ^ α / Y) :=
      mul_nonneg hYq0.le (div_nonneg (mul_nonneg hc2' (rpow_nonneg hny0 _)) hYpos.le)
    have h2 := mul_le_mul_of_nonneg_left h (mul_nonneg (by positivity : (0:ℝ) ≤ q * (1 + q))
      hYq0.le)
    have e : q * (1 + q) * Y ^ (-q) * (Ch * (p ^ β / Y ^ γ)) =
        q * (1 + q) * Ch * (p ^ β / Y ^ κ) := by
      rw [← hYqγ]; ring
    have h3 : q * (Y ^ (-q) * (c2' * ny ^ α / Y)) ≤ q * (1 + q) * (Y ^ (-q) * (c2' * ny ^ α / Y)) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hq0.le (by linarith)) h1
    rw [e] at h2
    have e2 : q * (1 + q) * Y ^ (-q) * (c2' * ny ^ α / Y + d2 * ny ^ (1 + α) / (2 * Y ^ 2)) =
        q * (1 + q) * (Y ^ (-q) * (c2' * ny ^ α / Y)) +
          q * (1 + q) / 2 * (Y ^ (-q) * (d2 * ny ^ (1 + α) / Y ^ 2)) := by ring
    rw [e2] at h2
    linarith
  -- the correction decomposed
  have hcorrEq : (ρ ^ β * p ^ β + ag ^ β * Y ^ β + bx ^ β * b ^ β) / ((1 - η') * Y) ^ κ =
      ρβ / D0 * (p ^ β / Y ^ κ) + ag ^ β / D0 * YE + bx ^ β / D0 * Y ^ (E2 - β * (1 - α) / 2) := by
    have e1 : (ρ ^ β * p ^ β + ag ^ β * Y ^ β + bx ^ β * b ^ β) / ((1 - η') * Y) ^ κ =
        ρβ / D0 * (p ^ β / Y ^ κ) + ag ^ β / D0 * (Y ^ β / Y ^ κ) +
          bx ^ β / D0 * (b ^ β / Y ^ κ) := by
      rw [hDY, hρβ]; field_simp
    have e2 : Y ^ β / Y ^ κ = YE := by rw [hYE, hdiv, hβκ]
    have e3 : b ^ β / Y ^ κ = Y ^ (E2 - β * (1 - α) / 2) := by
      rw [hbp, hdiv]; congr 1; rw [hE2, hκ, hγ]; ring
    rw [e1, e2, e3]
  have hag' : ag ^ β ≤ X := hagmβ ▸ rpow_le_rpow hag0 hag hβ0.le
  have hagβ0 : 0 ≤ ag ^ β := rpow_nonneg hag0 _
  have hYα0 : 0 < Y ^ α := rpow_pos_of_pos hYpos _
  have hnyα0 : 0 ≤ ny ^ α := rpow_nonneg hny0 _
  -- small terms of `φ₀`
  have S1 : Y ^ (-q) * (q * (1 + q) / 2 * (((Cg * Y ^ α) ^ 2 + 2 * (Cg * Y ^ α) * b) / Y ^ 2)) =
      q * (1 + q) / 2 * Cg ^ 2 * Y ^ (E2 - (1 - α)) +
        q * (1 + q) / 2 * (2 * Cg) * Y ^ (E2 - (1 - α) / 2) := by
    have e0 : (Cg * Y ^ α) ^ 2 = Cg ^ 2 * Y ^ (α * 2) := by
      rw [mul_pow, ← rpow_natCast (Y ^ α), ← rpow_mul hYpos.le]; norm_num
    have ea : Y ^ (-q) * Y ^ (α * 2) / Y ^ 2 = Y ^ (E2 - (1 - α)) := by
      rw [hmul, hsq, hdiv]; congr 1; rw [hE2]; ring
    have eb : Y ^ (-q) * (Y ^ α * b) / Y ^ 2 = Y ^ (E2 - (1 - α) / 2) := by
      rw [hb, hmul, hmul, hsq, hdiv]; congr 1; rw [hE2]; ring
    rw [e0, ← ea, ← eb]; ring
  have S2 : Y ^ (-q) * (40 * (((Cg * Y ^ α) ^ r' + b ^ r') / Y ^ r')) =
      40 * Cg ^ r' * Y ^ (E2 - (1 - α) * (1 + δ')) + 40 * Y ^ (E2 - (1 - α) * δ' / 2) := by
    have e0 : (Cg * Y ^ α) ^ r' = Cg ^ r' * Y ^ (α * r') := by
      rw [mul_rpow hCg hYα0.le, ← rpow_mul hYpos.le]
    have ec : Y ^ (-q) * Y ^ (α * r') / Y ^ r' = Y ^ (E2 - (1 - α) * (1 + δ')) := by
      rw [hmul, hdiv]; congr 1; rw [hE2, hr']; ring
    have ed : Y ^ (-q) * b ^ r' / Y ^ r' = Y ^ (E2 - (1 - α) * δ' / 2) := by
      rw [hbp, hmul, hdiv]; congr 1; rw [hE2, hr']; ring
    rw [e0, ← ec, ← ed]; ring
  have S3 : 8 * b ^ r' / Y ^ r' = 8 * Y ^ (E2 - ((1 - α) * δ' / 2 - q)) := by
    rw [hbp, mul_div_assoc, hdiv]; congr 2; rw [hE2, hr']; ring
  have S4 : lam * Ko ^ β * b ^ r' / (η' * Y) ^ r' = Cn * Y ^ (E2 - ((1 - α) * δ' / 2 - q)) := by
    rw [mul_rpow hη'0.le hYpos.le, hbp, hCn]
    have : Y ^ ((1 + α) / 2 * r') / Y ^ r' = Y ^ (E2 - ((1 - α) * δ' / 2 - q)) := by
      rw [hdiv]; congr 1; rw [hE2, hr']; ring
    rw [← this]; field_simp
  -- the terms of `φ₃`, multiplied by the moment bound
  have hT : A1 * S ^ ((2 + δ) / 2) ≤ Ksm * Y ^ ((1 + α) * ((2 + δ) / 2)) := by
    have h1 : S ^ ((2 + δ) / 2) ≤ (Cs * Y ^ (1 + α)) ^ ((2 + δ) / 2) :=
      rpow_le_rpow hS0 hSup (by linarith only [hδ', hδδ'])
    rw [mul_rpow hCs (rpow_nonneg hYpos.le _), ← rpow_mul hYpos.le] at h1
    rw [hKsm, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hA1.le
  set Yq := Y ^ ((1 + α) * ((2 + δ) / 2)) with hYq
  have J1 : Y ^ (-q) * (q * (1 + q) * (Cg * Y ^ α) / (Y ^ 2 * b ^ (1 + δ))) * Yq =
      q * (1 + q) * Cg * Y ^ (E2 - (1 - α) / 2) := by
    have e : Y ^ (-q) * Y ^ α / (Y ^ 2 * b ^ (1 + δ)) * Yq = Y ^ (E2 - (1 - α) / 2) := by
      rw [hbp, hsq, hmul (-q) α, hmul 2, hdiv, hYq, hmul]; congr 1; rw [hE2]; ring
    rw [← e]; ring
  have J2 : Y ^ (-q) * (40 / (Y ^ r' * b ^ (δ - δ'))) * Yq = 40 * Y ^ (E2 - (1 - α) * δ' / 2) := by
    have e : Y ^ (-q) / (Y ^ r' * b ^ (δ - δ')) * Yq = Y ^ (E2 - (1 - α) * δ' / 2) := by
      rw [hbp, hmul r', hdiv, hYq, hmul]; congr 1; rw [hE2, hr']; ring
    rw [← e]; ring
  have J3 : 8 / (Y ^ r' * b ^ (δ - δ')) * Yq = 8 * Y ^ (E2 - ((1 - α) * δ' / 2 - q)) := by
    have e : Yq / (Y ^ r' * b ^ (δ - δ')) = Y ^ (E2 - ((1 - α) * δ' / 2 - q)) := by
      rw [hbp, hmul r', hYq, hdiv]; congr 1; rw [hE2, hr']; ring
    rw [← e]; ring
  have J4 : lam * bx ^ β / (((1 - η') * Y) ^ κ * b ^ (2 + δ - β)) * Yq =
      Cb * Y ^ (E2 - β * (1 - α) / 2) := by
    have e : Yq / (Y ^ κ * b ^ (2 + δ - β)) = Y ^ (E2 - β * (1 - α) / 2) := by
      rw [hbp, hmul κ, hYq, hdiv]; congr 1; rw [hE2, hκ, hγ]; ring
    rw [hDY, hCb, ← e]; ring
  have J5 : lam * Ko ^ β / ((η' * Y) ^ r' * b ^ (δ - δ')) * Yq =
      Cn * Y ^ (E2 - ((1 - α) * δ' / 2 - q)) := by
    have e : Yq / (Y ^ r' * b ^ (δ - δ')) = Y ^ (E2 - ((1 - α) * δ' / 2 - q)) := by
      rw [hbp, hmul r', hYq, hdiv]; congr 1; rw [hE2, hr']; ring
    rw [mul_rpow hη'0.le hYpos.le, hCn, ← e]; ring
  -- assorted facts
  have hGupp : (c1 + η) * Y ^ α + c2' * ny ^ α ≤ Cg * Y ^ α := by
    have := hG Y ny hY1 hny0 hnyK
    have := mul_le_mul_of_nonneg_right hη1 hYα0.le
    linarith only [this, hG Y ny hY1 hny0 hnyK, mul_le_mul_of_nonneg_right hη1 hYα0.le]
  have hGlowabs : |(c1 - η) * Y ^ α - c2' * ny ^ α| ≤ Cg * Y ^ α := by
    rw [abs_le]; constructor
    · have h1 : 0 ≤ c2' * ny ^ α := mul_nonneg hc2' hnyα0
      have h2 := mul_le_mul_of_nonneg_right hη1 hYα0.le
      have h3 : 0 ≤ c1 * Y ^ α := mul_nonneg hc1.le hYα0.le
      linarith only [hGupp, h1, h2, h3]
    · have h1 : 0 ≤ c2' * ny ^ α := mul_nonneg hc2' hnyα0
      have h2 : 0 ≤ η * Y ^ α := mul_nonneg hη0.le hYα0.le
      linarith only [hGupp, h1, h2]
  have hphi3 : 0 ≤ phi3Two α δ δ' β κ q η' lam Ko bx (Cg * Y ^ α) Y := by
    rw [phi3Two]
    have hb1 : 0 < b ^ (1 + δ) := rpow_pos_of_pos hbpos _
    have hb2 : 0 < b ^ (δ - δ') := rpow_pos_of_pos hbpos _
    have hb3 : 0 < b ^ (2 + δ - β) := rpow_pos_of_pos hbpos _
    have hηr : 0 < (η' * Y) ^ (2 + δ') := rpow_pos_of_pos (mul_pos hη'0 hYpos) _
    have hDκ : 0 < ((1 - η') * Y) ^ κ := by rw [hDY]; exact mul_pos hD0pos hYκ
    have hYr' : 0 < Y ^ (2 + δ') := rpow_pos_of_pos hYpos _
    refine add_nonneg (add_nonneg (add_nonneg (mul_nonneg hYq0.le (add_nonneg ?_ ?_)) ?_) ?_) ?_
    · exact div_nonneg (mul_nonneg (by positivity) (mul_nonneg hCg hYα0.le))
        (mul_nonneg hY2pos.le hb1.le)
    · exact div_nonneg (by norm_num) (mul_nonneg hYr'.le hb2.le)
    · exact div_nonneg (by norm_num) (mul_nonneg hYr'.le hb2.le)
    · exact div_nonneg (mul_nonneg hlam0 (rpow_nonneg hbx _)) (mul_nonneg hDκ.le hb3.le)
    · exact div_nonneg (mul_nonneg hlam0 (rpow_nonneg hKo _)) (mul_nonneg hηr.le hb2.le)
  have hphi3T : phi3Two α δ δ' β κ q η' lam Ko bx (Cg * Y ^ α) Y * (A1 * S ^ ((2 + δ) / 2)) ≤
      Ksm * (q * (1 + q) * Cg * Y ^ (E2 - (1 - α) / 2) + 40 * Y ^ (E2 - (1 - α) * δ' / 2) +
        8 * Y ^ (E2 - ((1 - α) * δ' / 2 - q)) + Cb * Y ^ (E2 - β * (1 - α) / 2) +
        Cn * Y ^ (E2 - ((1 - α) * δ' / 2 - q))) := by
    calc phi3Two α δ δ' β κ q η' lam Ko bx (Cg * Y ^ α) Y * (A1 * S ^ ((2 + δ) / 2))
        ≤ phi3Two α δ δ' β κ q η' lam Ko bx (Cg * Y ^ α) Y * (Ksm * Yq) :=
          mul_le_mul_of_nonneg_left hT hphi3
      _ = Ksm * (Y ^ (-q) * (q * (1 + q) * (Cg * Y ^ α) / (Y ^ 2 * b ^ (1 + δ))) * Yq +
            Y ^ (-q) * (40 / (Y ^ r' * b ^ (δ - δ'))) * Yq + 8 / (Y ^ r' * b ^ (δ - δ')) * Yq +
            lam * bx ^ β / (((1 - η') * Y) ^ κ * b ^ (2 + δ - β)) * Yq +
            lam * Ko ^ β / ((η' * Y) ^ r' * b ^ (δ - δ')) * Yq) := by
          rw [phi3Two]; ring
      _ = _ := by rw [J1, J2, J3, J4, J5]
  have hεYE : ε * YE = q * m / 64 * YE := by rw [hε]
  have hmYE : q * m * YE = q * c1 * YE - q * ((1 + q) * d1 / 2) * YE := by rw [hm]; ring
  have hηYE : q * η * YE ≤ q * (m / 8) * YE :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hηm hq0.le) hYE0.le
  have hqηYE : q * (1 + q) / 2 * η * YE ≤ q * (m / 8) * YE := by
    have h1 : q * (1 + q) / 2 ≤ q := by
      have := mul_le_mul_of_nonneg_left hq1 hq0.le
      linarith only [this]
    have h2 : q * (1 + q) / 2 * η ≤ q * (m / 8) :=
      mul_le_mul h1 hηm hη0.le hq0.le
    exact mul_le_mul_of_nonneg_right h2 hYE0.le
  have hXYE : lam * X / D0 * YE ≤ q * m / 4 * YE := mul_le_mul_of_nonneg_right hagterm hYE0.le
  have hagYE : lam * (ag ^ β / D0 * YE) ≤ lam * X / D0 * YE := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hag' hD0pos.le) hYE0.le) hlam0
    calc lam * (ag ^ β / D0 * YE) ≤ lam * (X / D0 * YE) := this
      _ = lam * X / D0 * YE := by ring
  have hρYE : lam * (ρβ / D0 * (p ^ β / Y ^ κ)) ≤ lam * ((1 + ρβ) / 2 * (p ^ β / Y ^ κ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcontr hpY0) hlam0
  have hθ' : θ = 1 - (1 + ρβ) / 2 := by rw [hθ]; ring
  have hlamθ' : lam * ((1 + ρβ) / 2 * (p ^ β / Y ^ κ)) - lam * (p ^ β / Y ^ κ) =
      -(q * (1 + q) * Ch * (p ^ β / Y ^ κ)) := by
    rw [← hlamθ, hθ']; ring
  have hCbYE : lam * (bx ^ β / D0 * Y ^ (E2 - β * (1 - α) / 2)) =
      Cb * Y ^ (E2 - β * (1 - α) / 2) := by rw [hCb]; ring
  have hmYE0 : 0 < q * m * YE := mul_pos (mul_pos hq0 hm0) hYE0
  have hKoβ : 0 ≤ Ko ^ β := rpow_nonneg hKo β
  have hpKo : p ^ β / Y ^ κ ≤ Ko ^ β := hpY.trans (mul_le_of_le_one_right hKoβ hYE1)
  have hlp : lam * (p ^ β / Y ^ κ) ≤ lam * Ko ^ β := mul_le_mul_of_nonneg_left hpKo hlam0
  have hlp0 : 0 ≤ lam * (p ^ β / Y ^ κ) := mul_nonneg hlam0 hpY0
  have hCpos1 : 0 ≤ lam * (ρβ / D0 * Ko ^ β + X / D0) :=
    mul_nonneg hlam0 (add_nonneg (mul_nonneg (div_nonneg hρβ0 hD0pos.le) hKoβ)
      (div_nonneg hX0.le hD0pos.le))
  have hCpos2 : 0 ≤ lam * Ko ^ β := mul_nonneg hlam0 hKoβ
  have hεYE1 : ε * YE ≤ ε := mul_le_of_le_one_right hε0.le hYE1
  have hqCg : 0 ≤ q * Cg := mul_nonneg hq0.le hCg
  refine ⟨?_, ?_, ?_, ?_, hphi3, ?_⟩
  · -- negativity
    simp only [phi0Two]
    have hdr : Y ^ (-q) * (-(q * ((c1 - η) * Y ^ α - c2' * ny ^ α) / Y) +
        q * (1 + q) / 2 * (((Cg * Y ^ α) ^ 2 + 2 * (Cg * Y ^ α) * b) / Y ^ 2) +
        40 * (((Cg * Y ^ α) ^ r' + b ^ r') / Y ^ r')) =
        Y ^ (-q) * (-(q * ((c1 - η) * Y ^ α - c2' * ny ^ α) / Y)) +
        Y ^ (-q) * (q * (1 + q) / 2 * (((Cg * Y ^ α) ^ 2 + 2 * (Cg * Y ^ α) * b) / Y ^ 2)) +
        Y ^ (-q) * (40 * (((Cg * Y ^ α) ^ r' + b ^ r') / Y ^ r')) := by ring
    rw [hdr, i_drift, S1, S2, S3, S4, hcorrEq]
    have h1 := i_var
    have h2 := hphi3T
    linarith only [h1, h2, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, i_h, hηYE, hqηYE,
      hXYE, hagYE, hρYE, hlamθ', hεYE, hmYE, hCbYE, hmYE0]
  · -- the bound on `φ₀`
    simp only [phi0Two]
    have hdr : Y ^ (-q) * (-(q * ((c1 - η) * Y ^ α - c2' * ny ^ α) / Y) +
        q * (1 + q) / 2 * (((Cg * Y ^ α) ^ 2 + 2 * (Cg * Y ^ α) * b) / Y ^ 2) +
        40 * (((Cg * Y ^ α) ^ r' + b ^ r') / Y ^ r')) =
        Y ^ (-q) * (-(q * ((c1 - η) * Y ^ α - c2' * ny ^ α) / Y)) +
        Y ^ (-q) * (q * (1 + q) / 2 * (((Cg * Y ^ α) ^ 2 + 2 * (Cg * Y ^ α) * b) / Y ^ 2)) +
        Y ^ (-q) * (40 * (((Cg * Y ^ α) ^ r' + b ^ r') / Y ^ r')) := by ring
    rw [hdr, S1, S2, S3, S4, hcorrEq]
    have hdrb : |Y ^ (-q) * (-(q * ((c1 - η) * Y ^ α - c2' * ny ^ α) / Y))| ≤ q * Cg := by
      have e : Y ^ (-q) * Y ^ α / Y = YE := by
        rw [hYE, hmul, ← rpow_sub_one hYpos.ne']; congr 1; rw [hE2]; ring
      have h1 : |Y ^ (-q) * (-(q * ((c1 - η) * Y ^ α - c2' * ny ^ α) / Y))| =
          q * (Y ^ (-q) * |(c1 - η) * Y ^ α - c2' * ny ^ α| / Y) := by
        rw [abs_mul, abs_of_pos hYq0, abs_neg, abs_div, abs_mul, abs_of_pos hq0,
          abs_of_pos hYpos]; ring
      have h2 : Y ^ (-q) * |(c1 - η) * Y ^ α - c2' * ny ^ α| / Y ≤ Cg * YE := by
        rw [← e]
        calc Y ^ (-q) * |(c1 - η) * Y ^ α - c2' * ny ^ α| / Y ≤ Y ^ (-q) * (Cg * Y ^ α) / Y :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hGlowabs hYq0.le) hYpos.le
          _ = Cg * (Y ^ (-q) * Y ^ α / Y) := by ring
      have h3 : Cg * YE ≤ Cg := mul_le_of_le_one_right hCg hYE1
      rw [h1]
      have := mul_le_mul_of_nonneg_left (h2.trans h3) hq0.le
      linarith only [this]
    have hdrb' := abs_le.1 hdrb
    have hT1 : 0 ≤ q * (1 + q) / 2 * Cg ^ 2 * Y ^ (E2 - (1 - α)) :=
      mul_nonneg (mul_nonneg hc30 (sq_nonneg _)) (rpow_nonneg hYpos.le _)
    have hT2 : 0 ≤ q * (1 + q) / 2 * (2 * Cg) * Y ^ (E2 - (1 - α) / 2) :=
      mul_nonneg (mul_nonneg hc30 (by linarith only [hCg])) (rpow_nonneg hYpos.le _)
    have hT3 : 0 ≤ 40 * Cg ^ r' * Y ^ (E2 - (1 - α) * (1 + δ')) :=
      mul_nonneg (mul_nonneg (by norm_num) (rpow_nonneg hCg _)) (rpow_nonneg hYpos.le _)
    have hT4 : 0 ≤ 40 * Y ^ (E2 - (1 - α) * δ' / 2) :=
      mul_nonneg (by norm_num) (rpow_nonneg hYpos.le _)
    have hT5 : 0 ≤ 8 * Y ^ (E2 - ((1 - α) * δ' / 2 - q)) :=
      mul_nonneg (by norm_num) (rpow_nonneg hYpos.le _)
    have hT7 : 0 ≤ Cn * Y ^ (E2 - ((1 - α) * δ' / 2 - q)) :=
      mul_nonneg hCn0 (rpow_nonneg hYpos.le _)
    have hpart : 0 ≤ lam * (ρβ / D0 * (p ^ β / Y ^ κ) + ag ^ β / D0 * YE +
        bx ^ β / D0 * Y ^ (E2 - β * (1 - α) / 2)) :=
      mul_nonneg hlam0 (add_nonneg (add_nonneg (mul_nonneg (div_nonneg hρβ0 hD0pos.le) hpY0)
        (mul_nonneg (div_nonneg hagβ0 hD0pos.le) hYE0.le))
        (mul_nonneg (div_nonneg (rpow_nonneg hbx _) hD0pos.le) (rpow_nonneg hYpos.le _)))
    have hρp : lam * (ρβ / D0 * (p ^ β / Y ^ κ)) ≤ lam * (ρβ / D0 * Ko ^ β) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpKo (div_nonneg hρβ0 hD0pos.le)) hlam0
    have hXp : lam * X / D0 * YE ≤ lam * X / D0 :=
      mul_le_of_le_one_right (div_nonneg (mul_nonneg hlam0 hX0.le) hD0pos.le) hYE1
    have u5 : lam * (ρβ / D0 * (p ^ β / Y ^ κ) + ag ^ β / D0 * YE +
        bx ^ β / D0 * Y ^ (E2 - β * (1 - α) / 2) - p ^ β / Y ^ κ) ≤
        lam * (ρβ / D0 * Ko ^ β) + lam * X / D0 + ε := by
      have e : lam * (ρβ / D0 * (p ^ β / Y ^ κ) + ag ^ β / D0 * YE +
          bx ^ β / D0 * Y ^ (E2 - β * (1 - α) / 2) - p ^ β / Y ^ κ) =
          lam * (ρβ / D0 * (p ^ β / Y ^ κ)) + lam * (ag ^ β / D0 * YE) +
          lam * (bx ^ β / D0 * Y ^ (E2 - β * (1 - α) / 2)) - lam * (p ^ β / Y ^ κ) := by ring
      rw [e, hCbYE]
      linarith only [hρp, hagYE, hXp, b6, hεYE1, hlp0]
    have e2 : lam * (ρβ / D0 * Ko ^ β + X / D0) = lam * (ρβ / D0 * Ko ^ β) + lam * X / D0 := by
      ring
    rw [abs_le]; constructor
    · rw [hC]
      linarith only [hdrb'.1, hT1, hT2, hT3, hT4, hT5, hT7, hpart, hlp, hqCg, hε0, hCpos1,
        hCpos2, hCs]
    · rw [hC, e2]
      linarith only [hdrb'.2, b1, b2, b3, b4, b5, b7, hεYE1, u5, hCpos2, hCs, hε0]
  · rw [abs_neg, abs_of_pos (by positivity)]
    have h1 : Y ^ (-q) * q / Y ≤ 1 := by
      rw [div_le_one hYpos]
      have : Y ^ (-q) * q ≤ 1 * 1 := mul_le_mul (rpow_le_one_of_one_le_of_nonpos hY1 (by
        linarith only [hq0])) hq1 hq0.le zero_le_one
      linarith only [this, hY1]
    rw [hC]; linarith only [h1, hqCg, hε0, hCpos1, hCpos2, hCs]
  · rw [abs_of_pos (by positivity)]
    have e : Y ^ (-q) * Y ^ (1 + α) / Y ^ 2 = YE := by
      rw [hYE, hmul, hsq, hdiv]; congr 1; rw [hE2]; ring
    have h1 : Y ^ (-q) * (q * (1 + q) / 2) / Y ^ 2 * S ≤ q * (1 + q) / 2 * Cs * YE := by
      calc Y ^ (-q) * (q * (1 + q) / 2) / Y ^ 2 * S ≤
            Y ^ (-q) * (q * (1 + q) / 2) / Y ^ 2 * (Cs * Y ^ (1 + α)) :=
            mul_le_mul_of_nonneg_left hSup (by positivity)
        _ = q * (1 + q) / 2 * Cs * (Y ^ (-q) * Y ^ (1 + α) / Y ^ 2) := by ring
        _ = _ := by rw [e]
    have h2 : q * (1 + q) / 2 * Cs * YE ≤ Cs := by
      have h3 : q * (1 + q) / 2 ≤ 1 := by
        have := mul_le_mul hq1 (show 1 + q ≤ 2 by linarith only [hq1]) (by linarith only [hq0])
          zero_le_one
        linarith only [this]
      have h4 : q * (1 + q) / 2 * Cs ≤ Cs := mul_le_of_le_one_left hCs h3
      have h5 : q * (1 + q) / 2 * Cs * YE ≤ q * (1 + q) / 2 * Cs :=
        mul_le_of_le_one_right (mul_nonneg hc30 hCs) hYE1
      linarith only [h4, h5]
    rw [hC]; linarith only [h1, h2, hqCg, hε0, hCpos1, hCpos2]
  · have h1 := hphi3T
    rw [hC]; linarith only [h1, b8, b9, b10, b11, b12, hεYE1, hqCg, hε0, hCpos1, hCpos2, hCs]

end

section

open MeasureTheory ProbabilityTheory Filter Topology Matrix Asymptotics Set Real
open MathlibExt.Probability.LyapunovAboveLevel

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
-- The one-step bound, the escape bound and the strip argument form one long elaboration.
/-- **Part (2): unlimited growth above the threshold.** If `c1 > d1 / 2` and (A3)–(A5) hold,
the event `eNorm d (X n) → ∞` has positive probability. -/
private theorem part_two (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : Matrix (Fin d) (Fin d) ℝ) (g : (Fin d → ℝ) → (Fin d → ℝ))
    (X : ℕ → Ω → (Fin d → ℝ)) (xi : ℕ → Ω → (Fin d → ℝ)) (u v : Fin d → ℝ)
    (sig2 : (Fin d → ℝ) → ℝ) (α c1 d1 c2 d2 : ℝ) (h1 h2 f1 f2 : (Fin d → ℝ) → ℝ) (δ A1 : ℝ)
    (hM_nonneg : ∀ i j, 0 ≤ M i j) (hM_prim : Matrix.IsPrimitive M) (hu_pos : ∀ i, 0 < u i)
    (hv_pos : ∀ i, 0 < v i)
    (hu_eig : M *ᵥ u = u) (hv_eig : v ᵥ* M = v) (huv_norm : v ⬝ᵥ u = 1)
    (huu_norm : u ⬝ᵥ u = 1)
    (hg_nonneg : ∀ x, (∀ i, 0 ≤ x i) → ∀ j, 0 ≤ g x j)
    (hg_littleo : (fun x => eNorm d (g x)) =o[Filter.atTop.comap (fun x : Fin d → ℝ => eNorm d x) ⊓
      Filter.principal {x | ∀ i, 0 ≤ x i}] (fun x => eNorm d x))
    (hX_nonneg : ∀ n ω i, 0 ≤ X n ω i)
    (hX_meas : ∀ n, StronglyMeasurable (X n))
    (hxi_meas : ∀ n, StronglyMeasurable (xi n))
    (hxi_int : ∀ n, Integrable (xi n) μ)
    (hdyn : ∀ n ω, X (n + 1) ω = (X n ω) ᵥ* M + g (X n ω) + xi n ω)
    (hxi_mean : ∀ n, μ[xi n | Filtration.natural X hX_meas n] =ᵐ[μ] fun _ => 0)
    (hsig2_eq : ∀ n, MeasureTheory.condLExp (Filtration.natural X hX_meas n) μ
      (fun ω => ENNReal.ofReal (((xi n ω) ⬝ᵥ u) ^ 2)) =ᵐ[μ]
      fun ω => ENNReal.ofReal (sig2 (X n ω)))
    (hsig2_nonneg : ∀ x, (∀ i, 0 ≤ x i) → 0 ≤ sig2 x)
    (hα : -1 < α ∧ α < 1) (hc1 : 0 < c1) (hd1 : 0 < d1) (hc2 : 0 ≤ c2) (hd2 : 0 ≤ d2)
    (hA1_drift : ∀ x, (∀ i, 0 ≤ x i) → 0 < x ⬝ᵥ u →
      (g x) ⬝ᵥ u = c1 * (x ⬝ᵥ u) ^ α + h1 (x - (x ⬝ᵥ u) • v) + f1 x)
    (hA1_var : ∀ x, (∀ i, 0 ≤ x i) → 0 < x ⬝ᵥ u →
      sig2 x = d1 * (x ⬝ᵥ u) ^ (1 + α) + h2 (x - (x ⬝ᵥ u) • v) + f2 x)
    (hA1_h1 : ∀ y, |h1 y| ≤ c2 * (eNorm d y) ^ α)
    (hA1_h1_zero : α ≤ 0 → ∀ y, h1 y = 0)
    (hA1_h2 : ∀ y, |h2 y| ≤ d2 * (eNorm d y) ^ (1 + α))
    (hA1_f1 : f1 =o[Filter.atTop.comap (fun x : Fin d → ℝ => x ⬝ᵥ u) ⊓
      Filter.principal {x | ∀ i, 0 ≤ x i}] (fun x => (x ⬝ᵥ u) ^ α))
    (hA1_f2 : f2 =o[Filter.atTop.comap (fun x : Fin d → ℝ => x ⬝ᵥ u) ⊓
      Filter.principal {x | ∀ i, 0 ≤ x i}] (fun x => (x ⬝ᵥ u) ^ (1 + α)))
    (hδ : 0 < δ) (hA1pos : 0 < A1)
    (hA2 : ∀ n, ∀ᵐ ω ∂μ, (MeasureTheory.condLExp (Filtration.natural X hX_meas n) μ
      (fun ω => ENNReal.ofReal ((eNorm d (xi n ω)) ^ (2 + δ))) ω) ≤
      ENNReal.ofReal (A1 * (sig2 (X n ω)) ^ ((2 + δ) / 2)))
    (hc : c1 > d1 / 2)
    (hA3 : ∀ C, 0 < C → ∃ n, 0 < μ {ω | C ≤ (X n ω) ⬝ᵥ u})
    (hA4 : ∃ s1, ∀ a b, s1 < a → a < b → ∃ ε, 0 < ε ∧ ∀ x, (∀ i, 0 ≤ x i) →
        a < x ⬝ᵥ u → x ⬝ᵥ u < b → ε ≤ (g x) ⬝ᵥ u)
    (hA5 : ∀ R, ∃ B, ∀ x, (∀ i, 0 ≤ x i) → eNorm d x ≤ R → sig2 x ≤ B) :
    0 < μ {ω | Tendsto (fun n => eNorm d (X n ω)) atTop atTop} := by
  classical
  obtain ⟨hα1, hα2⟩ := hα
  set ℱ := Filtration.natural X hX_meas with hℱ
  set O : Set (Fin d → ℝ) := {x | ∀ i, 0 ≤ x i} with hO
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  -- constants of the geometry
  set umin := Finset.univ.inf' Finset.univ_nonempty u with humin
  have humin0 : 0 < umin := (Finset.lt_inf'_iff _).2 fun i _ => hu_pos i
  have humin_le : ∀ i, umin ≤ u i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  obtain ⟨P, ρ, K, hρ0, hρ1, hK0, hPc, hPge, hPle, hPadd, hPsmul, hPcon⟩ :=
    exists_transverse_gauge hM_prim hM_nonneg hu_pos hv_pos hu_eig hv_eig huv_norm
  set eNv := eNorm d v with heNv
  have heNv0 : 0 ≤ eNv := eNorm_nonneg v
  set Kt := K * (1 + eNv) with hKt
  have hKt0 : 0 < Kt := mul_pos hK0 (by linarith)
  set Ko := Kt / umin with hKo
  have hKo0 : 0 ≤ Ko := div_nonneg hKt0.le humin0.le
  set Ko' := (1 + eNv) / umin with hKo'
  have hKo'0 : 0 ≤ Ko' := div_nonneg (by linarith) humin0.le
  have hPtr : ∀ z, P (tr u v z) ≤ Kt * eNorm d z := fun z => by
    have h1 := hPle (tr u v z)
    have h2 := eNorm_tr_le huu_norm z (v := v)
    calc P (tr u v z) ≤ K * eNorm d (tr u v z) := h1
      _ ≤ K * ((1 + eNv) * eNorm d z) := mul_le_mul_of_nonneg_left h2 hK0.le
      _ = Kt * eNorm d z := by rw [hKt]; ring
  have hNle : ∀ x ∈ O, eNorm d x ≤ (x ⬝ᵥ u) / umin := fun x hx =>
    eNorm_le_dotProduct_div humin0 hx humin_le
  have hnyle : ∀ x ∈ O, eNorm d (tr u v x) ≤ Ko' * (x ⬝ᵥ u) := fun x hx => by
    have h1 := eNorm_tr_le huu_norm x (v := v)
    have h2 := hNle x hx
    calc eNorm d (tr u v x) ≤ (1 + eNv) * eNorm d x := h1
      _ ≤ (1 + eNv) * ((x ⬝ᵥ u) / umin) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = Ko' * (x ⬝ᵥ u) := by rw [hKo']; ring
  have hpleK : ∀ x ∈ O, P (tr u v x) ≤ Ko * (x ⬝ᵥ u) := fun x hx => by
    calc P (tr u v x) ≤ Kt * eNorm d x := hPtr x
      _ ≤ Kt * ((x ⬝ᵥ u) / umin) := mul_le_mul_of_nonneg_left (hNle x hx) hKt0.le
      _ = Ko * (x ⬝ᵥ u) := by rw [hKo]; ring
  -- exponents and constants
  obtain ⟨β, γ, c2', Ch, Cg, hβ0, hβ1, hγ, hγ1, hc2', hCh, hCg, hh, hG, hh1⟩ :=
    exists_exponents hα1 hα2 hc2 hd2 hKo'0 hc1 hA1_h1 hA1_h1_zero (d := d) (Ko' := Ko')
  set δ' := min δ 1 with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ one_pos
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  have hδδ' : δ' ≤ δ := min_le_left _ _
  set Cs := d1 + 1 + d2 * Ko' ^ (1 + α) with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  obtain ⟨q, η', lam, η, agm, C, hq0, hq12, hη'0, hη'1, hlam0, hη0, hη1, hagm0, hpar⟩ :=
    exists_params_two (δ := δ) (δ' := δ') (ρ := ρ) (Ko := Ko) (Ko' := Ko') (bx := Kt) (d2 := d2)
      (A1 := A1) (Cs := Cs) hα2 hδ'0 hδδ' hβ0 hγ hγ1 hρ0 hρ1 hKo0 hKt0.le hc1 hc2' hd1 hc
      hA1pos hCh hCg hCs0 hh hG
  have hq1 : q ≤ 1 := by linarith
  set κ := γ + q with hκ
  -- little-o thresholds
  set ηg := agm * umin / Kt with hηg
  have hηg0 : 0 < ηg := by positivity
  obtain ⟨af1, haf1⟩ := exists_bound_of_isLittleO hA1_f1 hη0
  obtain ⟨af2, haf2⟩ := exists_bound_of_isLittleO hA1_f2 hη0
  obtain ⟨ag0, hag0⟩ := exists_bound_of_isLittleO hg_littleo hηg0
  obtain ⟨s4, hs4⟩ := hA4
  obtain ⟨s, hs0, hs2, hsη, hsmain⟩ := hpar (max 1 (max af1 (max af2 (max ag0 (s4 + 1)))))
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hs0
  have hsf1 : af1 ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs0
  have hsf2 : af2 ≤ s :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hs0
  have hsg : ag0 ≤ s := ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))).trans hs0
  have hs4' : s4 + 1 ≤ s := ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))).trans hs0
  have hP0 : ∀ y, 0 ≤ P y := fun y => (eNorm_nonneg y).trans (hPge y)
  -- the processes
  set Yp : ℕ → Ω → ℝ := fun n ω => X n ω ⬝ᵥ u with hYp
  set Λ : ℕ → Ω → ℝ := fun n ω =>
    (max (Yp n ω) 1) ^ (-q) + lam * (P (tr u v (X n ω)) ^ β / (max (Yp n ω) 1) ^ κ) with hΛ
  have hXa : StronglyAdapted ℱ X := Filtration.stronglyAdapted_natural hX_meas
  have hYa : StronglyAdapted ℱ Yp := fun n => by
    have : Yp n = (dotCLM u) ∘ X n := funext fun ω => (dotCLM_apply u _).symm
    rw [this]; exact (dotCLM u).continuous.comp_stronglyMeasurable (hXa n)
  have hpa : ∀ n, StronglyMeasurable[ℱ n] (fun ω => P (tr u v (X n ω))) := fun n =>
    (hPc.comp (continuous_tr u v)).comp_stronglyMeasurable (hXa n)
  have hnya : ∀ n, StronglyMeasurable[ℱ n] (fun ω => eNorm d (tr u v (X n ω))) := fun n =>
    (continuous_eNorm.comp (continuous_tr u v)).comp_stronglyMeasurable (hXa n)
  have hΛa : StronglyAdapted ℱ Λ := fun n => by
    have hYm := (hYa n).measurable
    have hpm := (hpa n).measurable
    exact (((hYm.max measurable_const).pow_const _).add (measurable_const.mul
      ((hpm.pow_const β).div ((hYm.max measurable_const).pow_const κ)))).stronglyMeasurable
  have hxO : ∀ m ω, X m ω ∈ O := fun m ω => hX_nonneg m ω
  have hYp0 : ∀ n ω, 0 ≤ Yp n ω := fun n ω => dotProduct_nonneg_of_nonneg (hX_nonneg n ω) hu_pos
  set cΛ := 1 + lam * Ko ^ β with hcΛ
  have hcΛ1 : 1 ≤ cΛ := by have := mul_nonneg hlam0 (rpow_nonneg hKo0 β); linarith
  have hΛ0 : ∀ n ω, 0 ≤ Λ n ω := fun n ω =>
    add_nonneg (rpow_nonneg (by positivity) _) (mul_nonneg hlam0
      (div_nonneg (rpow_nonneg (hP0 _) _) (rpow_nonneg (by positivity) _)))
  have hΛlow : ∀ n ω, (max (Yp n ω) 1) ^ (-q) ≤ Λ n ω := fun n ω => by
    have : 0 ≤ lam * (P (tr u v (X n ω)) ^ β / (max (Yp n ω) 1) ^ κ) := mul_nonneg hlam0
      (div_nonneg (rpow_nonneg (hP0 _) _) (rpow_nonneg (by positivity) _))
    simp only [hΛ]; linarith
  have hΛup : ∀ n ω, Λ n ω ≤ cΛ * (max (Yp n ω) 1) ^ (-q) := fun n ω => by
    set M1 := max (Yp n ω) 1 with hM1
    have hM1 : 1 ≤ M1 := le_max_right _ _
    have hM0 : 0 < M1 := by linarith
    have hpM : P (tr u v (X n ω)) ≤ Ko * M1 :=
      (hpleK _ (hxO n ω)).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hKo0)
    have h1 : P (tr u v (X n ω)) ^ β / M1 ^ κ ≤ Ko ^ β * M1 ^ (-q) := by
      rw [div_le_iff₀ (rpow_pos_of_pos hM0 _)]
      calc P (tr u v (X n ω)) ^ β ≤ (Ko * M1) ^ β := rpow_le_rpow (hP0 _) hpM hβ0.le
        _ = Ko ^ β * M1 ^ β := mul_rpow hKo0 hM0.le
        _ ≤ Ko ^ β * (M1 ^ (-q) * M1 ^ κ) := by
            rw [← rpow_add hM0]
            refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hM1 ?_)
              (rpow_nonneg hKo0 _)
            rw [hκ, hγ]; linarith
        _ = Ko ^ β * M1 ^ (-q) * M1 ^ κ := by ring
    simp only [hΛ, hcΛ]
    have := mul_le_mul_of_nonneg_left h1 hlam0
    nlinarith [rpow_nonneg hM0.le (-q)]
  have hΛbdd : ∀ n ω, Λ n ω ≤ cΛ := fun n ω =>
    (hΛup n ω).trans (mul_le_of_le_one_right (by linarith)
      (rpow_le_one_of_one_le_of_nonpos (le_max_right _ _) (by linarith)))
  -- the one-step inequality above `s`
  have hstep : ∀ n (B : Set Ω), MeasurableSet[ℱ n] B → B ⊆ {ω | s < Yp n ω} →
      ∫ ω in B, Λ (n + 1) ω ∂μ ≤ ∫ ω in B, Λ n ω ∂μ := by
    intro n B hB hBs
    have hFle := ℱ.le n
    have hBm : MeasurableSet B := hFle _ hB
    have hΛint : ∀ m, Integrable (Λ m) μ := fun m =>
      Integrable.mono' (integrable_const cΛ) ((hΛa m).mono (ℱ.le m)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hΛ0 m ω)]; exact hΛbdd m ω)
    set Ξ : Ω → ℝ := fun ω => xi n ω ⬝ᵥ u with hΞdef
    set Q : Ω → ℝ := fun ω => eNorm d (xi n ω) ^ (2 + δ) with hQdef
    set S : Ω → ℝ := fun ω => sig2 (X n ω) with hSdef
    set T : Ω → ℝ := fun ω => A1 * S ω ^ ((2 + δ) / 2) with hTdef
    set Yf : Ω → ℝ := Yp n with hYf
    set pf : Ω → ℝ := fun ω => P (tr u v (X n ω)) with hpf
    set nyf : Ω → ℝ := fun ω => eNorm d (tr u v (X n ω)) with hnyf
    set φ0 : Ω → ℝ := fun ω => phi0Two α δ' β κ q ρ η' lam Ko agm Kt
      ((c1 - η) * Yf ω ^ α - c2' * nyf ω ^ α) (Cg * Yf ω ^ α) (Yf ω) (pf ω) with hφ0
    set φ1 : Ω → ℝ := fun ω => -(Yf ω ^ (-q) * q / Yf ω) with hφ1
    set φ2 : Ω → ℝ := fun ω => Yf ω ^ (-q) * (q * (1 + q) / 2) / Yf ω ^ 2 with hφ2
    set φ3 : Ω → ℝ := fun ω => max (phi3Two α δ δ' β κ q η' lam Ko Kt (Cg * Yf ω ^ α) (Yf ω)) 0
      with hφ3
    have hΞeq : Ξ = (dotCLM u) ∘ xi n := funext fun ω => (dotCLM_apply u _).symm
    have hΞint : Integrable Ξ μ := by rw [hΞeq]; exact (dotCLM u).integrable_comp (hxi_int n)
    have hmean : μ[Ξ | ℱ n] =ᵐ[μ] 0 := by
      rw [hΞeq]
      have h1 := (dotCLM u).comp_condExp_comm (hxi_int n) (m := ℱ n) (μ := μ)
      filter_upwards [h1, hxi_mean n] with ω h h'
      rw [← h]; simp [h']
    have hQm : AEStronglyMeasurable Q μ :=
      ((continuous_eNorm.measurable.comp (hxi_meas n).measurable).pow_const _).aestronglyMeasurable
    have hQ0 : ∀ ω, 0 ≤ Q ω := fun ω => rpow_nonneg (eNorm_nonneg _) _
    have hS0 : ∀ ω, 0 ≤ S ω := fun ω => hsig2_nonneg _ (hX_nonneg n ω)
    have hSm : AEStronglyMeasurable S μ := by
      have hc : Measurable (μ⁻[(fun ω => ENNReal.ofReal ((xi n ω ⬝ᵥ u) ^ 2)) | ℱ n]) :=
        (measurable_condLExp _ _ _).mono hFle le_rfl
      have : S =ᵐ[μ] fun ω =>
          (μ⁻[(fun ω => ENNReal.ofReal ((xi n ω ⬝ᵥ u) ^ 2)) | ℱ n] ω).toReal := by
        filter_upwards [hsig2_eq n] with ω h
        rw [h, ENNReal.toReal_ofReal (hS0 ω)]
      exact (hc.ennreal_toReal.aestronglyMeasurable).congr this.symm
    have hT0 : ∀ ω, 0 ≤ T ω := fun ω => mul_nonneg hA1pos.le (rpow_nonneg (hS0 ω) _)
    have hTm : AEStronglyMeasurable T μ :=
      ((hSm.aemeasurable.pow_const _).const_mul A1).aestronglyMeasurable
    have hYm : Measurable[ℱ n] Yf := (hYa n).measurable
    have hpm : Measurable[ℱ n] pf := (hpa n).measurable
    have hnym : Measurable[ℱ n] nyf := (hnya n).measurable
    have hφ0m : StronglyMeasurable[ℱ n] φ0 := by
      refine Measurable.stronglyMeasurable ?_
      simp only [hφ0, phi0Two]
      fun_prop
    have hφ1m : StronglyMeasurable[ℱ n] φ1 := by
      refine Measurable.stronglyMeasurable ?_
      simp only [hφ1]
      fun_prop
    have hφ2m : StronglyMeasurable[ℱ n] φ2 := by
      refine Measurable.stronglyMeasurable ?_
      simp only [hφ2]
      fun_prop
    have hφ3m : StronglyMeasurable[ℱ n] φ3 := by
      refine Measurable.stronglyMeasurable ?_
      simp only [hφ3, phi3Two]
      fun_prop
    have hφ30 : ∀ ω, 0 ≤ φ3 ω := fun ω => le_max_right _ _
    have hpoint : ∀ ω ∈ B, s < Yf ω := fun ω hω => hBs hω
    have hsfacts : ∀ ω ∈ B,
        S ω ≤ (d1 + η) * Yf ω ^ (1 + α) + d2 * nyf ω ^ (1 + α) ∧ S ω ≤ Cs * Yf ω ^ (1 + α) := by
      intro ω hω
      have hY := hpoint ω hω
      have hYpos : 0 < Yf ω := by linarith
      have hvar := hA1_var (X n ω) (hX_nonneg n ω) hYpos
      have hh2 := hA1_h2 (tr u v (X n ω))
      have hf2 := haf2 (X n ω) (hxO n ω) (by linarith)
      have hYa' : 0 < Yf ω ^ (1 + α) := rpow_pos_of_pos hYpos _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hYa'] at hf2
      have hny : nyf ω ≤ Ko' * Yf ω := hnyle _ (hxO n ω)
      have hny0 : 0 ≤ nyf ω := eNorm_nonneg _
      have hnyp : nyf ω ^ (1 + α) ≤ Ko' ^ (1 + α) * Yf ω ^ (1 + α) := by
        rw [← mul_rpow hKo'0 hYpos.le]; exact rpow_le_rpow hny0 hny (by linarith)
      have e1 : S ω = d1 * Yf ω ^ (1 + α) + h2 (tr u v (X n ω)) + f2 (X n ω) := hvar
      have hh2' := abs_le.1 hh2
      have hf2' := abs_le.1 hf2
      constructor
      · rw [e1]; linarith only [hh2'.2, hf2'.2]
      · rw [e1, hCs]
        have t1 := mul_le_mul_of_nonneg_left hnyp hd2
        have t2 := mul_le_mul_of_nonneg_right hη1 hYa'.le
        linarith only [hh2'.2, hf2'.2, t1, t2]
    have hφ3eq : ∀ ω ∈ B, φ3 ω = phi3Two α δ δ' β κ q η' lam Ko Kt (Cg * Yf ω ^ α) (Yf ω) := by
      intro ω hω
      obtain ⟨-, -, -, -, h, -⟩ := hsmain (Yf ω) agm (pf ω) (nyf ω) (S ω)
        (hpoint ω hω).le hagm0.le le_rfl (eNorm_nonneg _) (hPge _) (hpleK _ (hxO n ω))
        (hnyle _ (hxO n ω)) (hS0 ω) (hsfacts ω hω).1 (hsfacts ω hω).2
      exact max_eq_left h
    have hpt : ∀ ω ∈ B, Λ (n + 1) ω - Λ n ω ≤
        φ0 ω + φ1 ω * Ξ ω + φ2 ω * Ξ ω ^ 2 + φ3 ω * Q ω := by
      intro ω hω
      have hY := hpoint ω hω
      have hY2 : 2 ≤ Yf ω := by linarith
      have hYpos : 0 < Yf ω := by linarith
      have hx := hxO n ω
      have hx' := hxO (n + 1) ω
      have hdynY : Yp (n + 1) ω = Yf ω + g (X n ω) ⬝ᵥ u + Ξ ω := by
        simp only [hYp, hYf, hΞdef]; rw [hdyn n ω]; exact dotProduct_step hu_eig _ _ _
      have hY' : 0 ≤ Yp (n + 1) ω := hYp0 _ ω
      have hG0 : 0 ≤ g (X n ω) ⬝ᵥ u := dotProduct_nonneg_of_nonneg (hg_nonneg _ hx) hu_pos
      have hGeq : g (X n ω) ⬝ᵥ u = c1 * Yf ω ^ α + h1 (tr u v (X n ω)) + f1 (X n ω) :=
        hA1_drift (X n ω) hx hYpos
      have hf1 := haf1 (X n ω) hx (by simp only [hYf, hYp] at hY; linarith)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hYpos _)] at hf1
      have hh1' := abs_le.1 (hh1 (tr u v (X n ω)))
      have hf1' := abs_le.1 hf1
      have hGlow : (c1 - η) * Yf ω ^ α - c2' * nyf ω ^ α ≤ g (X n ω) ⬝ᵥ u := by
        rw [hGeq]; linarith only [hh1'.1, hf1'.1]
      have hGup : g (X n ω) ⬝ᵥ u ≤ (c1 + η) * Yf ω ^ α + c2' * nyf ω ^ α := by
        rw [hGeq]; linarith only [hh1'.2, hf1'.2]
      have hGmax : g (X n ω) ⬝ᵥ u ≤ Cg * Yf ω ^ α := by
        have h1 := hG (Yf ω) (nyf ω) (by linarith) (eNorm_nonneg _) (hnyle _ hx)
        have h2 := mul_le_mul_of_nonneg_right hη1 (rpow_pos_of_pos hYpos α).le
        linarith only [hGup, h1, h2]
      have hΞle : |Ξ ω| ≤ eNorm d (xi n ω) := abs_dotProduct_le_eNorm huu_norm
      have hgx : eNorm d (g (X n ω)) ≤ ηg * eNorm d (X n ω) := by
        have hle : ag0 ≤ eNorm d (X n ω) :=
          hsg.trans (hY.le.trans (dotProduct_le_eNorm (x := X n ω) huu_norm))
        have h := hag0 (X n ω) hx hle
        rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (eNorm_nonneg _),
          abs_of_nonneg (eNorm_nonneg _)] at h
      have hpp : P (tr u v (X (n + 1) ω)) ≤ ρ * pf ω + agm * Yf ω + Kt * eNorm d (xi n ω) := by
        rw [hdyn n ω, tr_step hu_eig hv_eig]
        have h1 := hPadd (tr u v (X n ω) ᵥ* M + tr u v (g (X n ω))) (tr u v (xi n ω))
        have h2 := hPadd (tr u v (X n ω) ᵥ* M) (tr u v (g (X n ω)))
        have h3 := hPcon (tr u v (X n ω)) (tr_dotProduct huv_norm (X n ω))
        have h4 := hPtr (g (X n ω))
        have h5 := hPtr (xi n ω)
        have h6 : Kt * eNorm d (g (X n ω)) ≤ agm * Yf ω := by
          calc Kt * eNorm d (g (X n ω)) ≤ Kt * (ηg * eNorm d (X n ω)) :=
                mul_le_mul_of_nonneg_left hgx hKt0.le
            _ ≤ Kt * (ηg * (Yf ω / umin)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hNle _ hx) hηg0.le) hKt0.le
            _ = agm * Yf ω := by rw [hηg]; field_simp
        simp only [hpf]
        linarith only [h1, h2, h3, h4, h5, h6]
      have hpK : P (tr u v (X (n + 1) ω)) ≤ Ko * Yp (n + 1) ω := hpleK _ hx'
      have hYη : 1 ≤ (1 - η') * Yf ω :=
        hsη.trans (mul_le_mul_of_nonneg_left hY.le (by linarith))
      have hstep1 := step_le_two (α := α) (δ := δ) (δ' := δ') (β := β) (κ := κ) (q := q) (ρ := ρ)
        (η' := η') (lam := lam) (Ko := Ko) (ag := agm) (bx := Kt)
        (Glow := (c1 - η) * Yf ω ^ α - c2' * nyf ω ^ α) (Gmax := Cg * Yf ω ^ α) hY2 hYη hdynY
        hY' hG0 hGlow hGmax hΞle (hP0 _) (hP0 _) hpp hpK hδ'0.le hδ'1 hδδ' hβ0 hβ1
        (by rw [hκ, hγ]; linarith) hq0 hq1 hη'0 hη'1 hlam0 hρ0 hagm0.le hKt0.le hKo0
      have hmax : max (Yf ω) 1 = Yf ω := max_eq_left (by linarith)
      have hΛn : Λ n ω = Yf ω ^ (-q) + lam * (pf ω ^ β / Yf ω ^ κ) := by
        simp only [hΛ, hYf, hpf] at hmax ⊢; rw [hmax]
      rw [hΛn, hφ3eq ω hω]
      exact hstep1
    have hneg : ∀ ω ∈ B, φ0 ω + φ2 ω * S ω + φ3 ω * T ω ≤ 0 := by
      intro ω hω
      obtain ⟨h, -, -, -, -, -⟩ := hsmain (Yf ω) agm (pf ω) (nyf ω) (S ω)
        (hpoint ω hω).le hagm0.le le_rfl (eNorm_nonneg _) (hPge _) (hpleK _ (hxO n ω))
        (hnyle _ (hxO n ω)) (hS0 ω) (hsfacts ω hω).1 (hsfacts ω hω).2
      rw [hφ3eq ω hω]; exact h
    have hb0 : ∀ ω ∈ B, |φ0 ω| ≤ C := fun ω hω =>
      (hsmain (Yf ω) agm (pf ω) (nyf ω) (S ω)
        (hpoint ω hω).le hagm0.le le_rfl (eNorm_nonneg _) (hPge _) (hpleK _ (hxO n ω))
        (hnyle _ (hxO n ω)) (hS0 ω) (hsfacts ω hω).1 (hsfacts ω hω).2).2.1
    have hb1 : ∀ ω ∈ B, |φ1 ω| ≤ C := fun ω hω =>
      (hsmain (Yf ω) agm (pf ω) (nyf ω) (S ω)
        (hpoint ω hω).le hagm0.le le_rfl (eNorm_nonneg _) (hPge _) (hpleK _ (hxO n ω))
        (hnyle _ (hxO n ω)) (hS0 ω) (hsfacts ω hω).1 (hsfacts ω hω).2).2.2.1
    have hb2 : ∀ ω ∈ B, |φ2 ω| * S ω ≤ C := fun ω hω =>
      (hsmain (Yf ω) agm (pf ω) (nyf ω) (S ω)
        (hpoint ω hω).le hagm0.le le_rfl (eNorm_nonneg _) (hPge _) (hpleK _ (hxO n ω))
        (hnyle _ (hxO n ω)) (hS0 ω) (hsfacts ω hω).1 (hsfacts ω hω).2).2.2.2.1
    have hb3 : ∀ ω ∈ B, φ3 ω * T ω ≤ C := by
      intro ω hω
      rw [hφ3eq ω hω]
      exact (hsmain (Yf ω) agm (pf ω) (nyf ω) (S ω)
        (hpoint ω hω).le hagm0.le le_rfl (eNorm_nonneg _) (hPge _) (hpleK _ (hxO n ω))
        (hnyle _ (hxO n ω)) (hS0 ω) (hsfacts ω hω).1 (hsfacts ω hω).2).2.2.2.2.2
    have hΔm : AEStronglyMeasurable (fun ω => Λ (n + 1) ω - Λ n ω) μ :=
      (hΛint (n + 1)).aestronglyMeasurable.sub (hΛint n).aestronglyMeasurable
    have hL : IntegrableOn (fun ω => -Λ n ω) B μ := (hΛint n).integrableOn.neg
    have hLΔ : ∀ ω ∈ B, -Λ n ω ≤ Λ (n + 1) ω - Λ n ω := fun ω _ => by linarith [hΛ0 (n + 1) ω]
    obtain ⟨hΔi, hΔle⟩ := integrableOn_and_setIntegral_le_zero hFle (C := C) hB hΞint hQm hQ0
      hSm hS0 hTm hT0 hmean (hsig2_eq n) (hA2 n) hφ0m hφ1m hφ2m hφ3m hb0 hb1 hb2 hb3 hφ30 hΔm hL
      hLΔ hpt hneg
    have e : ∫ ω in B, Λ (n + 1) ω ∂μ =
        ∫ ω in B, (Λ (n + 1) ω - Λ n ω) ∂μ + ∫ ω in B, Λ n ω ∂μ := by
      rw [← integral_add hΔi (hΛint n).integrableOn]; congr 1; funext ω; ring
    linarith
  have hΛint : ∀ m, Integrable (Λ m) μ := fun m =>
    Integrable.mono' (integrable_const cΛ) ((hΛa m).mono (ℱ.le m)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hΛ0 m ω)]; exact hΛbdd m ω)
  have hspos : 0 < s := by linarith
  -- escape with positive probability
  have hlow : ∀ n ω, Yp n ω ≤ s → s ^ (-q) ≤ Λ n ω := fun n ω h => by
    have hM : max (Yp n ω) 1 ≤ s := max_le h hs1
    have : s ^ (-q) ≤ (max (Yp n ω) 1) ^ (-q) :=
      rpow_le_rpow_of_nonpos (by positivity) hM (by linarith)
    exact this.trans (hΛlow n ω)
  have hslam : 0 < s ^ (-q) := rpow_pos_of_pos hspos _
  set C' := s * (2 * cΛ) ^ (1 / q) with hC'
  have h2c : 1 ≤ 2 * cΛ := by linarith
  have hC'1 : 1 ≤ C' := by
    have : 1 ≤ (2 * cΛ) ^ (1 / q) := one_le_rpow h2c (by positivity)
    nlinarith
  have hC'pos : 0 < C' := by linarith
  have hC'q : cΛ * C' ^ (-q) = s ^ (-q) / 2 := by
    rw [hC', mul_rpow hspos.le (by positivity), ← rpow_mul (by positivity),
      show 1 / q * -q = -1 by field_simp, rpow_neg_one]
    field_simp
  obtain ⟨T, hT⟩ := hA3 C' hC'pos
  set A : Set Ω := {ω | C' ≤ Yp T ω} with hAdef
  have hA : MeasurableSet[ℱ T] A := (hYa T).measurable measurableSet_Ici
  have hAm : MeasurableSet A := ℱ.le T _ hA
  have hstepI : ∀ n (B : Set Ω), MeasurableSet[ℱ n] B → B ⊆ {ω | s < Yp n ω} →
      IntegrableOn (Λ n) B μ → IntegrableOn (Λ (n + 1)) B μ ∧
        ∫ ω in B, Λ (n + 1) ω ∂μ ≤ ∫ ω in B, Λ n ω ∂μ :=
    fun n B hB hBs _ => ⟨(hΛint (n + 1)).integrableOn, hstep n B hB hBs⟩
  have hesc := measure_inter_exists_le_le ℱ hYa hΛa hΛ0 hΛbdd hlow hstep T hA
  have hintA : ∫ ω in A, Λ T ω ∂μ ≤ s ^ (-q) / 2 * μ.real A := by
    calc ∫ ω in A, Λ T ω ∂μ ≤ ∫ ω in A, s ^ (-q) / 2 ∂μ := by
          refine setIntegral_mono_on (hΛint T).integrableOn
            (integrableOn_const (measure_ne_top _ _)) hAm fun ω hω => (hΛup T ω).trans ?_
          rw [← hC'q]
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          exact rpow_le_rpow_of_nonpos hC'pos (hω.trans (le_max_left _ _)) (by linarith)
      _ = s ^ (-q) / 2 * μ.real A := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  set R0 : Set Ω := {ω | ∃ j, Yp (T + j) ω ≤ s} with hR0
  have hR0m : MeasurableSet R0 := by
    have : R0 = ⋃ j, {ω | Yp (T + j) ω ≤ s} := by ext ω; simp [hR0]
    rw [this]
    exact MeasurableSet.iUnion fun j => ((hYa (T + j)).measurable.mono (ℱ.le _) le_rfl)
      measurableSet_Iic
  have hret : μ.real (A ∩ R0) ≤ μ.real A / 2 := by
    have h := hesc.trans hintA
    have : s ^ (-q) * μ.real (A ∩ R0) ≤ s ^ (-q) * (μ.real A / 2) := by linarith
    exact le_of_mul_le_mul_left this hslam
  set E : Set Ω := A ∩ {ω | ∀ j, s < Yp (T + j) ω} with hEdef
  have hEeq : E = A \ (A ∩ R0) := by
    ext ω; simp only [hEdef, hR0, mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq, not_and, not_exists,
      not_le]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun _ j => h2 j⟩, fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩⟩
  have hEpos : 0 < μ E := by
    have hApos : 0 < μ.real A := ENNReal.toReal_pos hT.ne' (measure_ne_top _ _)
    have h1 : μ.real E = μ.real A - μ.real (A ∩ R0) := by
      rw [hEeq, measureReal_sdiff inter_subset_left (hAm.inter hR0m)]
    have h2 : 0 < μ.real E := by linarith
    refine pos_iff_ne_zero.2 fun h0 => ?_
    have : μ.real E = 0 := by simp [measureReal_def, h0]
    linarith
  -- the stopped process from `T` converges almost surely
  have hconv : ∀ᵐ ω ∂μ, ∃ c, Tendsto (fun m => stoppedFrom Λ Yp s T m ω) atTop (𝓝 c) := by
    have hS := supermartingale_indicator_stoppedFrom ℱ hYa hΛa s T hstepI MeasurableSet.univ
      (hΛint T).integrableOn
    obtain ⟨_, -, hc⟩ := hS.exists_ae_tendsto_of_negPart_bdd (C := 0) fun m => by
      refine le_of_eq (integral_eq_zero_of_ae (Eventually.of_forall fun ω => ?_))
      simp only [Pi.zero_apply]
      refine negPart_eq_zero.2 (indicator_nonneg (fun ω _ => ?_) ω)
      induction m with
      | zero =>
        rw [stoppedFrom_eq_of_mem Λ Yp s T 0 ω fun j hj => absurd hj (Nat.not_lt_zero j)]
        exact hΛ0 _ ω
      | succ m ih =>
        by_cases h : ω ∈ AboveUpTo Yp s T (m + 1)
        · rw [stoppedFrom_eq_of_mem Λ Yp s T (m + 1) ω h]; exact hΛ0 _ ω
        · rw [stoppedFrom_succ_eq_of_not_mem Λ Yp s T m ω h]; exact ih
    filter_upwards [hc] with ω hω
    exact ⟨_, by simpa only [indicator_univ] using hω⟩
  -- the process cannot stay in a strip above `s`
  have hstrip : ∀ N b : ℕ, μ {ω | ∀ j, s < Yp (N + j) ω ∧ Yp (N + j) ω < b} = 0 := by
    intro N b
    by_cases hb : (b : ℝ) ≤ s
    · refine measure_mono_null (fun ω hω => ?_) measure_empty
      have := hω 0
      exact absurd (this.1.trans this.2) (not_lt.2 hb)
    push Not at hb
    obtain ⟨ε, hε, hεg⟩ := hs4 s b (by linarith) hb
    obtain ⟨Bs, hBs⟩ := hA5 (b / umin)
    refine measure_forall_mem_Ioo_eq_zero ℱ (D := fun n ω => g (X n ω) ⬝ᵥ u)
      (N := fun n ω => xi n ω ⬝ᵥ u) (K := max Bs 0) hε (le_max_right _ _) hYa hYp0 ?_ ?_ ?_ ?_ ?_ N
    · intro n ω
      simp only [hYp]; rw [hdyn n ω]; exact dotProduct_step hu_eig _ _ _
    · intro n ω h1 h2
      exact hεg (X n ω) (hX_nonneg n ω) h1 h2
    · intro n
      have : (fun ω => xi n ω ⬝ᵥ u) = (dotCLM u) ∘ xi n := funext fun ω => (dotCLM_apply u _).symm
      rw [this]; exact (dotCLM u).integrable_comp (hxi_int n)
    · intro n B hB
      have hΞint : Integrable (fun ω => xi n ω ⬝ᵥ u) μ := by
        have : (fun ω => xi n ω ⬝ᵥ u) = (dotCLM u) ∘ xi n :=
          funext fun ω => (dotCLM_apply u _).symm
        rw [this]; exact (dotCLM u).integrable_comp (hxi_int n)
      have hmean : μ[(fun ω => xi n ω ⬝ᵥ u) | ℱ n] =ᵐ[μ] 0 := by
        have h1 := (dotCLM u).comp_condExp_comm (hxi_int n) (m := ℱ n) (μ := μ)
        have e : (fun ω => xi n ω ⬝ᵥ u) = (dotCLM u) ∘ xi n :=
          funext fun ω => (dotCLM_apply u _).symm
        rw [e]
        filter_upwards [h1, hxi_mean n] with ω h h'
        rw [← h]; simp [h']
      rw [← setIntegral_condExp (ℱ.le n) hΞint hB]
      exact setIntegral_eq_zero_of_ae_eq_zero (hmean.mono fun ω h _ => h)
    · intro n B hB hBs_strip
      have hBm : MeasurableSet B := ℱ.le n _ hB
      rw [← setLIntegral_condLExp (hm := ℱ.le n) μ _ hB]
      calc ∫⁻ ω in B, μ⁻[(fun ω => ENNReal.ofReal ((xi n ω ⬝ᵥ u) ^ 2)) | ℱ n] ω ∂μ
          = ∫⁻ ω in B, ENNReal.ofReal (sig2 (X n ω)) ∂μ :=
            setLIntegral_congr_fun_ae hBm ((hsig2_eq n).mono fun ω h _ => h)
        _ ≤ ∫⁻ _ in B, ENNReal.ofReal (max Bs 0) ∂μ := by
            refine setLIntegral_mono measurable_const fun ω hω => ENNReal.ofReal_le_ofReal ?_
            have hY := hBs_strip hω
            have hN : eNorm d (X n ω) ≤ b / umin := by
              refine (hNle _ (hxO n ω)).trans ?_
              exact div_le_div_of_nonneg_right hY.2.le humin0.le
            exact (hBs (X n ω) (hX_nonneg n ω) hN).trans (le_max_left _ _)
        _ = ENNReal.ofReal (max Bs 0 * μ.real B) := by
            rw [setLIntegral_const, ENNReal.ofReal_mul (le_max_right _ _), ofReal_measureReal]
  -- on `E`, the process tends to infinity almost surely
  have hnull : ∀ᵐ ω ∂μ, ∀ N b : ℕ, ¬ (∀ j, s < Yp (N + j) ω ∧ Yp (N + j) ω < b) := by
    rw [ae_all_iff]; intro N; rw [ae_all_iff]; intro b
    exact measure_eq_zero_iff_ae_notMem.1 (hstrip N b)
  have hfinal : ∀ᵐ ω ∂μ, ω ∈ E → Tendsto (fun n => Yp n ω) atTop atTop := by
    filter_upwards [hconv, hnull] with ω hc hn hE
    obtain ⟨L, hL⟩ := hc
    have hmem : ∀ m, ω ∈ AboveUpTo Yp s T m := fun m j _ => hE.2 j
    have heq : (fun m => stoppedFrom Λ Yp s T m ω) = fun m => Λ (T + m) ω := by
      funext m; exact stoppedFrom_eq_of_mem Λ Yp s T m ω (hmem m)
    rw [heq] at hL
    by_contra hnt
    have hnt' : ¬ Tendsto (fun m => Yp (T + m) ω) atTop atTop := fun h =>
      hnt ((tendsto_add_atTop_iff_nat T).1 (by simpa [add_comm] using h))
    rw [tendsto_atTop] at hnt'
    push Not at hnt'
    obtain ⟨R, hR⟩ := hnt'
    set ℓ := (max R 1) ^ (-q) with hℓ
    have hℓ0 : 0 < ℓ := rpow_pos_of_pos (by positivity) _
    have hfreq : ∃ᶠ m in atTop, ℓ ≤ Λ (T + m) ω := hR.mono fun m hm => by
      have hle : max (Yp (T + m) ω) 1 ≤ max R 1 := max_le_max hm.le le_rfl
      exact (rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)).trans (hΛlow _ _)
    have hLℓ : ℓ ≤ L := by
      by_contra h
      push Not at h
      have hev : ∀ᶠ m in atTop, Λ (T + m) ω < ℓ := hL.eventually (gt_mem_nhds h)
      obtain ⟨m, h1, h2⟩ := (hfreq.and_eventually hev).exists
      linarith
    have hev : ∀ᶠ m in atTop, ℓ / 2 < Λ (T + m) ω := hL.eventually (lt_mem_nhds (by linarith))
    set c0 := ℓ / (2 * cΛ) with hc0
    have hc00 : 0 < c0 := by positivity
    set R' := c0 ^ (-1 / q) with hR'
    have hR'q : R' ^ (-q) = c0 := by
      rw [hR', ← rpow_mul hc00.le, show -1 / q * -q = 1 by field_simp, rpow_one]
    have hR'pos : 0 < R' := rpow_pos_of_pos hc00 _
    have hbound : ∀ᶠ m in atTop, Yp (T + m) ω < R' + 1 := hev.mono fun m hm => by
      have h1 : ℓ / 2 < cΛ * (max (Yp (T + m) ω) 1) ^ (-q) := hm.trans_le (hΛup _ _)
      have h2 : c0 < (max (Yp (T + m) ω) 1) ^ (-q) := by
        rw [hc0, div_lt_iff₀ (by positivity)]
        linarith
      have h3 : max (Yp (T + m) ω) 1 < R' := by
        by_contra h
        push Not at h
        have := rpow_le_rpow_of_nonpos hR'pos h (by linarith : -q ≤ 0)
        rw [hR'q] at this
        linarith
      linarith [le_max_left (Yp (T + m) ω) 1]
    obtain ⟨N, hN⟩ := eventually_atTop.1 hbound
    obtain ⟨b, hb⟩ := exists_nat_gt (R' + 1)
    refine hn (T + N) b fun j => ⟨?_, ?_⟩
    · have := hE.2 (N + j); rwa [← add_assoc] at this
    · have := hN (N + j) (Nat.le_add_right _ _)
      rw [← add_assoc] at this
      linarith
  -- conclusion
  have hsub : E ≤ᵐ[μ] {ω | Tendsto (fun n => eNorm d (X n ω)) atTop atTop} := by
    filter_upwards [hfinal] with ω h hE
    exact tendsto_atTop_mono (fun n => dotProduct_le_eNorm (x := X n ω) huu_norm) (h hE)
  exact hEpos.trans_le (measure_mono_ae hsub)

end

/-- **Unlimited growth criterion for critical stochastic difference equations.**
Let `(X n)` be random row vectors in `ℝ₊^d` satisfying
`X (n+1) = (X n) ᵥ* M + g (X n) + xi n`, where `M` is a non-negative primitive
`d × d` matrix with Perron root `1` (critical case), `g` maps `ℝ₊^d` into itself
with `eNorm d (g x) = o(eNorm d x)`,
and `E (xi n ∣ F n) = 0` for the natural filtration. Let `u` and `v` be the right
and left Perron eigenvectors normalized by `v ⬝ᵥ u = u ⬝ᵥ u = 1`, and let
`sig2` satisfy `E (((xi n) ⬝ᵥ u)^2 ∣ F n) = sig2 (X n)` as an identity of
extended conditional expectations (`MeasureTheory.condLExp` of the
`ENNReal.ofReal` images, so no unconditional moment integrability is assumed).
Write `x - (x ⬝ᵥ u) • v` for the component transverse to the Perron direction
(`x (I - u v)` for row vectors), and `eNorm d x = √(∑ i, x i ^ 2)` for the
Euclidean norm used throughout the source.

Assume (A1): for some `α ∈ (-1, 1)` and `c1, d1 > 0`,
`(g x) ⬝ᵥ u = c1 (x ⬝ᵥ u)^α + h1 y + f1 x` and
`sig2 x = d1 (x ⬝ᵥ u)^(1+α) + h2 y + f2 x` with `|h1 y| ≤ c2 (eNorm d y)^α`
(`h1 ≡ 0` if `α ≤ 0`), `|h2 y| ≤ d2 (eNorm d y)^(1+α)`, `f1 = o((x ⬝ᵥ u)^α)` and
`f2 = o((x ⬝ᵥ u)^(1+α))`; and (A2):
`E ((eNorm d (xi n))^(2+δ) ∣ F n) ≤ A1 (sig2 (X n))^((2+δ)/2)` for some
`δ, A1 > 0`, again as extended conditional expectations.
Then (1) if `c1 < d1 / 2` then `P (eNorm d (X n) → ∞) = 0`, and (2) if
`c1 > d1 / 2` and (A3) each level is reached with positive probability,
(A4) `(g x) ⬝ᵥ u` is bounded away from `0` on strips above a threshold, and
(A5) `sig2` is bounded on `eNorm`-bounded sets, then
`P (eNorm d (X n) → ∞) > 0`.

Standard hypotheses omitted from the terse page are supplied: `0 < d`,
strict positivity of `u` and `v`, measurability of `X` and `xi`,
integrability of `xi` (for the mean-zero condition only), non-negativity of
`sig2` on the orthant, and `0 ≤ c2`, `0 ≤ d2`.
The critical case `ρ = 1` is encoded by the eigenvalue equations
`M *ᵥ u = u` and `v ᵥ* M = v` for a primitive non-negative `M`.

Source: E. Adam, _Criterion of unlimited growth for critical multidimensional
stochastic models_, arXiv:1502.04046 (2015),
https://doi.org/10.48550/arXiv.1502.04046. Published version: Advances in
Applied Probability 48(4) (2016), 972–988,
https://doi.org/10.1017/apr.2016.61; Theorem 2.1. -/
theorem unlimited_growth_criterion
    (d : ℕ) (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : Matrix (Fin d) (Fin d) ℝ)
    (g : (Fin d → ℝ) → (Fin d → ℝ))
    (X : ℕ → Ω → (Fin d → ℝ))
    (xi : ℕ → Ω → (Fin d → ℝ))
    (u v : Fin d → ℝ)
    (sig2 : (Fin d → ℝ) → ℝ)
    (α c1 d1 c2 d2 : ℝ)
    (h1 h2 f1 f2 : (Fin d → ℝ) → ℝ)
    (δ A1 : ℝ)
    (hM_nonneg : ∀ i j, 0 ≤ M i j)
    (hM_prim : Matrix.IsPrimitive M)
    (hu_pos : ∀ i, 0 < u i)
    (hv_pos : ∀ i, 0 < v i)
    (hu_eig : M *ᵥ u = u)
    (hv_eig : v ᵥ* M = v)
    (huv_norm : v ⬝ᵥ u = 1)
    (huu_norm : u ⬝ᵥ u = 1)
    (hg_nonneg : ∀ x, (∀ i, 0 ≤ x i) → ∀ j, 0 ≤ g x j)
    (hg_littleo : (fun x => eNorm d (g x)) =o[Filter.atTop.comap (fun x : Fin d → ℝ => eNorm d x) ⊓
      Filter.principal {x | ∀ i, 0 ≤ x i}] (fun x => eNorm d x))
    (hX_nonneg : ∀ n ω i, 0 ≤ X n ω i)
    (hX_meas : ∀ n, StronglyMeasurable (X n))
    (hxi_meas : ∀ n, StronglyMeasurable (xi n))
    (hxi_int : ∀ n, Integrable (xi n) μ)
    (hdyn : ∀ n ω, X (n + 1) ω = (X n ω) ᵥ* M + g (X n ω) + xi n ω)
    (hxi_mean : ∀ n, μ[xi n | Filtration.natural X hX_meas n] =ᵐ[μ] fun _ => 0)
    (hsig2_eq : ∀ n, MeasureTheory.condLExp (Filtration.natural X hX_meas n) μ
      (fun ω => ENNReal.ofReal (((xi n ω) ⬝ᵥ u) ^ 2)) =ᵐ[μ]
      fun ω => ENNReal.ofReal (sig2 (X n ω)))
    (hsig2_nonneg : ∀ x, (∀ i, 0 ≤ x i) → 0 ≤ sig2 x)
    (hα : -1 < α ∧ α < 1)
    (hc1 : 0 < c1)
    (hd1 : 0 < d1)
    (hc2 : 0 ≤ c2)
    (hd2 : 0 ≤ d2)
    (hA1_drift : ∀ x, (∀ i, 0 ≤ x i) → 0 < x ⬝ᵥ u →
      (g x) ⬝ᵥ u = c1 * (x ⬝ᵥ u) ^ α + h1 (x - (x ⬝ᵥ u) • v) + f1 x)
    (hA1_var : ∀ x, (∀ i, 0 ≤ x i) → 0 < x ⬝ᵥ u →
      sig2 x = d1 * (x ⬝ᵥ u) ^ (1 + α) + h2 (x - (x ⬝ᵥ u) • v) + f2 x)
    (hA1_h1 : ∀ y, |h1 y| ≤ c2 * (eNorm d y) ^ α)
    (hA1_h1_zero : α ≤ 0 → ∀ y, h1 y = 0)
    (hA1_h2 : ∀ y, |h2 y| ≤ d2 * (eNorm d y) ^ (1 + α))
    (hA1_f1 : f1 =o[Filter.atTop.comap (fun x : Fin d → ℝ => x ⬝ᵥ u) ⊓
      Filter.principal {x | ∀ i, 0 ≤ x i}] (fun x => (x ⬝ᵥ u) ^ α))
    (hA1_f2 : f2 =o[Filter.atTop.comap (fun x : Fin d → ℝ => x ⬝ᵥ u) ⊓
      Filter.principal {x | ∀ i, 0 ≤ x i}] (fun x => (x ⬝ᵥ u) ^ (1 + α)))
    (hδ : 0 < δ)
    (hA1pos : 0 < A1)
    (hA2 : ∀ n, ∀ᵐ ω ∂μ, (MeasureTheory.condLExp (Filtration.natural X hX_meas n) μ
      (fun ω => ENNReal.ofReal ((eNorm d (xi n ω)) ^ (2 + δ))) ω) ≤
      ENNReal.ofReal (A1 * (sig2 (X n ω)) ^ ((2 + δ) / 2))) :
    (c1 < d1 / 2 → μ {ω | Tendsto (fun n => eNorm d (X n ω)) atTop atTop} = 0) ∧
    (c1 > d1 / 2 →
      (∀ C, 0 < C → ∃ n, 0 < μ {ω | C ≤ (X n ω) ⬝ᵥ u}) →
      (∃ s1, ∀ a b, s1 < a → a < b → ∃ ε, 0 < ε ∧ ∀ x, (∀ i, 0 ≤ x i) →
        a < x ⬝ᵥ u → x ⬝ᵥ u < b → ε ≤ (g x) ⬝ᵥ u) →
      (∀ R, ∃ B, ∀ x, (∀ i, 0 ≤ x i) → eNorm d x ≤ R → sig2 x ≤ B) →
      0 < μ {ω | Tendsto (fun n => eNorm d (X n ω)) atTop atTop}) := by
  refine ⟨fun hc => part_one hd μ M g X xi u v sig2 α c1 d1 c2 d2 h1 h2 f1 f2 δ A1 hM_nonneg
    hM_prim hu_pos hv_pos hu_eig hv_eig huv_norm huu_norm hg_nonneg hg_littleo hX_nonneg hX_meas
    hxi_meas hxi_int hdyn hxi_mean hsig2_eq hsig2_nonneg hα hc1 hd1 hc2 hd2 hA1_drift hA1_var hA1_h1
    hA1_h1_zero hA1_h2 hA1_f1 hA1_f2 hδ hA1pos hA2 hc, fun hc hA3 hA4 hA5 => part_two hd μ M g X xi
    u v sig2 α c1 d1 c2 d2 h1 h2 f1 f2 δ A1 hM_nonneg hM_prim hu_pos hv_pos hu_eig hv_eig huv_norm
    huu_norm hg_nonneg hg_littleo hX_nonneg hX_meas hxi_meas hxi_int hdyn hxi_mean hsig2_eq
    hsig2_nonneg hα hc1 hd1 hc2 hd2 hA1_drift hA1_var hA1_h1 hA1_h1_zero hA1_h2 hA1_f1 hA1_f2 hδ
    hA1pos hA2 hc hA3 hA4 hA5⟩

end WantedExt.Biology.UnlimitedGrowthCriterionWanted
