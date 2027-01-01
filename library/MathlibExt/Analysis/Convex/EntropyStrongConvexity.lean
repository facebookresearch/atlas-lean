/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.MirrorDescentEntropy
public import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Strong convexity of the entropy on the simplex

The entropy `H(x) = ∑ xᵢ log xᵢ` is `1`-strongly convex on the probability simplex `Δₙ` with
respect to the `ℓ₁` norm (`strongConvexOn_entropy`). For `z = a x + b y`, the convexity gap
`a H(x) + b H(y) - H(z)` is `a KL(x ‖ z) + b KL(y ‖ z)`, and Pinsker's inequality bounds each
divergence below by half the squared `ℓ₁` distance, `‖x - z‖₁ = b ‖x - y‖₁` and
`‖y - z‖₁ = a ‖x - y‖₁`. Boundary points of the simplex are included.

The undocumented results give what follow-the-regularized-leader with the entropy needs: the
simplex is convex and compact, the entropy is continuous, minimized on the simplex by the uniform
point, and its range there is at most `log n`.

## Main results

* `strongConvexOn_entropy`: the strong convexity.

## References

* S. Shalev-Shwartz, *Online Learning and Online Convex Optimization*, Foundations and Trends in
  Machine Learning 4 (2012), Example 2.5.
-/

@[expose] public section

namespace MathlibExt.Analysis.Convex.EntropyStrongConvexity

open Finset Real MathlibExt.Analysis.Convex.MirrorDescentEntropy

variable {n : ℕ}

theorem convex_simplex : Convex ℝ (simplex n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hx.2,
      hy.2, mul_one, hab]

theorem isCompact_simplex : IsCompact (simplex n) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h1 : IsClosed {x : L1 n | ∀ i, 0 ≤ x i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (PiLp.continuous_apply 1 _ i)
    have h2 : IsClosed {x : L1 n | ∑ i, x i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => PiLp.continuous_apply 1 _ i) continuous_const
    exact h1.inter h2
  · refine (Metric.isBounded_closedBall (x := (0 : L1 n)) (r := 1)).subset fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L1]
    simp only [Real.norm_eq_abs, abs_of_nonneg (hx.1 _), hx.2, le_refl]

theorem continuous_entropy : Continuous (entropy : L1 n → ℝ) := by
  unfold entropy
  exact continuous_finsetSum _ fun i _ => continuous_mul_log.comp (PiLp.continuous_apply 1 _ i)

theorem entropy_nonpos {u : L1 n} (hu : u ∈ simplex n) : entropy u ≤ 0 := by
  unfold entropy
  refine sum_nonpos fun i _ => mul_log_nonpos (hu.1 i) ?_
  rw [← hu.2]
  exact single_le_sum (fun j _ => hu.1 j) (mem_univ i)

theorem entropy_uniform : entropy (uniform n) = -log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [entropy]
  unfold entropy
  simp only [uniform_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, log_inv]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

-- The uniform point minimizes the entropy on the simplex (empty when `n = 0`).
theorem isMinOn_entropy_uniform :
    IsMinOn entropy (simplex n) (uniform n) := by
  intro u hu
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd hu.2 (by simp)
  have hb := bregman_entropy_ge (uniform_mem_posSimplex hn) hu
  have hd : entropyDeriv (uniform n) (u - uniform n) = 0 := by
    rw [entropyDeriv_apply]
    simp only [uniform_apply, PiLp.sub_apply, ← mul_sum, sum_sub_distrib, hu.2]
    simp [hn.ne']
  simp only [MathlibExt.Analysis.Convex.MirrorDescent.bregman, hd, sub_zero] at hb
  exact sub_nonneg.1 (le_trans (by positivity) hb)

theorem entropy_sub_entropy_uniform_le {u : L1 n} (hu : u ∈ simplex n) :
    entropy u - entropy (uniform n) ≤ log n := by
  rw [entropy_uniform]
  linarith [entropy_nonpos hu]

-- The convexity gap of the entropy as two divergences, for nonnegative weights and vectors.
private theorem gap_eq {x y : L1 n} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * entropy x + b * entropy y - entropy (a • x + b • y) =
      a * ∑ i, x i * log (x i / (a • x + b • y) i) +
        b * ∑ i, y i * log (y i / (a • x + b • y) i) := by
  unfold entropy
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  set z := a * x i + b * y i
  have hlog : ∀ c w : ℝ, 0 ≤ c → 0 ≤ w → (0 < c → 0 < w → 0 < z) →
      c * (w * log (w / z)) = c * (w * log w) - c * (w * log z) := by
    intro c w hc hw h
    rcases hc.eq_or_lt with rfl | hc'
    · simp
    rcases hw.eq_or_lt with rfl | hw'
    · simp
    rw [log_div hw'.ne' (h hc' hw').ne']
    ring
  rw [hlog a (x i) ha (hx i) fun h1 h2 => by linarith [mul_pos h1 h2, mul_nonneg hb (hy i)],
    hlog b (y i) hb (hy i) fun h1 h2 => by linarith [mul_pos h1 h2, mul_nonneg ha (hx i)]]
  ring

/-- **The entropy is 1-strongly convex on the closed simplex, in convex-combination form.** On
the probability simplex $\Delta_n$, boundary included, viewed in $\mathbb{R}^n$ with the $\ell_1$
norm $\lVert x \rVert_1 = \sum_i |x_i|$, the entropy $H(x) = \sum_i x_i \log x_i$ (with
$0 \log 0 = 0$) is 1-strongly convex: for all $x, y \in \Delta_n$ and $a, b \ge 0$ with
$a + b = 1$, $H(a x + b y) \le a H(x) + b H(y) - \frac{a b}{2} \lVert x - y \rVert_1^2$.

Source: S. Shalev-Shwartz, *Online Learning and Online Convex Optimization*, Foundations and
Trends in Machine Learning 4 (2012), Example 2.5, which states it over the positive vectors summing
to $1$; the boundary points are derived here. -/
theorem strongConvexOn_entropy : StrongConvexOn (simplex n) 1 (entropy : L1 n → ℝ) := by
  refine ⟨convex_simplex, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rcases ha.eq_or_lt with ha0 | ha0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    simp
  rcases hb.eq_or_lt with hb0 | hb0
  · subst hb0
    have ha1 : a = 1 := by linarith
    subst ha1
    simp
  set z := a • x + b • y
  have hz : z ∈ simplex n := convex_simplex hx hy ha hb hab
  have hzx : ∀ i, z i = 0 → x i = 0 := fun i h => by
    have h' : a * x i + b * y i = 0 := by simpa [z] using h
    nlinarith [hx.1 i, hy.1 i]
  have hzy : ∀ i, z i = 0 → y i = 0 := fun i h => by
    have h' : a * x i + b * y i = 0 := by simpa [z] using h
    nlinarith [hx.1 i, hy.1 i]
  have hpx := MathlibExt.InformationTheory.Pinsker.csiszar_kullback_pinsker_of_support
    (fun i => x i) (fun i => z i) hx.1 hz.1 hx.2 hz.2 hzx
  have hpy := MathlibExt.InformationTheory.Pinsker.csiszar_kullback_pinsker_of_support
    (fun i => y i) (fun i => z i) hy.1 hz.1 hy.2 hz.2 hzy
  have hnorm : ‖x - y‖ = ∑ i, |x i - y i| := by
    rw [PiLp.norm_eq_of_L1]
    simp [Real.norm_eq_abs]
  have hdx : ∑ i, |x i - z i| = b * ‖x - y‖ := by
    rw [hnorm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have : x i - z i = b * (x i - y i) := by
      simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have : a = 1 - b := by linarith
      subst this
      ring
    rw [this, abs_mul, abs_of_pos hb0]
  have hdy : ∑ i, |y i - z i| = a * ‖x - y‖ := by
    rw [hnorm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have : y i - z i = a * (y i - x i) := by
      simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have : b = 1 - a := by linarith
      subst this
      ring
    rw [this, abs_mul, abs_of_pos ha0, abs_sub_comm]
  rw [hdx] at hpx
  rw [hdy] at hpy
  have hgap := gap_eq hx.1 hy.1 ha0.le hb0.le
  have key : a * (b * ‖x - y‖) ^ 2 + b * (a * ‖x - y‖) ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    have : b = 1 - a := by linarith
    subst this
    ring
  nlinarith [mul_le_mul_of_nonneg_left hpx ha0.le, mul_le_mul_of_nonneg_left hpy hb0.le]

end MathlibExt.Analysis.Convex.EntropyStrongConvexity
