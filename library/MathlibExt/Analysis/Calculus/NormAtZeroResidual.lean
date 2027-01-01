/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# First-order approximation of the norm of a vanishing map

If a differentiable map vanishes at a point, taking its norm gives a cusp unless the
map's derivative vanishes too. The optimal asymptotic error of a scalar linear approximation
is the operator norm of that derivative. The zero functional is always optimal, but other
functionals can tie it.
-/

public section

open Filter Set Metric Asymptotics
open scoped Topology

namespace NormAtZeroResidual

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p : E} {A : E →L[ℝ] F}

private theorem bound_transfer (hf : HasFDerivAt f A p) (h0 : f p = 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 p, |‖f y‖ - ‖A (y - p)‖| ≤ ε * ‖y - p‖ := by
  filter_upwards [hf.isLittleO.bound he] with y hy
  exact (abs_norm_sub_norm_le _ _).trans (by simpa [h0] using hy)

private theorem direction (hf : HasFDerivAt f A p) (h0 : f p = 0) (L : E →L[ℝ] ℝ) {c : ℝ}
    (hc : ∀ ε > 0, ∀ᶠ y in 𝓝 p, |‖f y‖ - L (y - p)| ≤ (c + ε) * ‖y - p‖)
    {u : E} (hu : ‖u‖ = 1) : |‖A u‖ - L u| ≤ c := by
  apply le_of_forall_pos_le_add; intro ε he
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
    ((hc (ε / 2) (half_pos he)).and (bound_transfer hf h0 (half_pos he)))
  let t := r / 2; have ht : 0 < t := half_pos hr
  have hd : dist (p + t • u) p < r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg ht.le, hu, mul_one]
    exact half_lt_self hr
  obtain ⟨h1, h2⟩ := h hd
  simp only [add_sub_cancel_left, map_smul, norm_smul_of_nonneg ht.le, hu, mul_one,
    smul_eq_mul] at h1 h2
  have ht' := abs_sub_le (t * ‖A u‖) ‖f (p + t • u)‖ (t * L u)
  rw [← mul_sub, abs_mul, abs_of_pos ht] at ht'
  rw [abs_sub_comm ‖f (p + t • u)‖] at h2
  apply (mul_le_mul_iff_right₀ ht).mp; linarith

/-- **Which linear functionals approximate the norm to a given first-order accuracy?**
Let $f:E\to F$ have Fréchet derivative $A$ at $p$ in real normed spaces, with $f(p)=0$.
Fix a continuous real linear functional $L$ on $E$ and a real number $c$. The following are
equivalent: (i) for each $\varepsilon>0$ there is a neighborhood of $p$ on which
$|\|f(y)\|-L(y-p)|\le(c+\varepsilon)\|y-p\|$; (ii) every unit vector $u$ satisfies
$\|Au\|+|Lu|\le c$.

Source: proved here. -/
theorem residual_bound_iff (hf : HasFDerivAt f A p) (h0 : f p = 0) (L : E →L[ℝ] ℝ) (c : ℝ) :
    (∀ ε > 0, ∀ᶠ y in 𝓝 p, |‖f y‖ - L (y - p)| ≤ (c + ε) * ‖y - p‖) ↔
      ∀ u : E, ‖u‖ = 1 → ‖A u‖ + |L u| ≤ c := by
  constructor
  · intro hc u hu
    have h := direction hf h0 L hc hu
    have hn := direction hf h0 L hc (show ‖-u‖ = 1 by simpa using hu)
    rw [map_neg, norm_neg, map_neg, sub_neg_eq_add] at hn
    rcases le_or_gt 0 (L u) with hpos | hneg
    · rw [abs_of_nonneg hpos]; exact (le_abs_self _).trans hn
    · rw [abs_of_neg hneg]; linarith [(le_abs_self _).trans h]
  · intro h ε he; filter_upwards [bound_transfer hf h0 he] with y hy
    let v := y - p
    have hv : ‖A v‖ + |L v| ≤ c * ‖v‖ := by
      by_cases hz : v = 0
      · simp [hz]
      have hn := norm_pos_iff.mpr hz
      let u := ‖v‖⁻¹ • v
      have hu : ‖u‖ = 1 := by simp [u, norm_smul, hn.ne']
      have H := mul_le_mul_of_nonneg_left (h u hu) hn.le
      have heq := smul_inv_smul₀ hn.ne' v
      have hr : ‖v‖ • u = v := heq
      calc
        _ = ‖A (‖v‖ • u)‖ + |L (‖v‖ • u)| := by rw [hr]
        _ ≤ _ := by simpa only [map_smul, norm_smul_of_nonneg hn.le, smul_eq_mul, abs_mul,
                      abs_of_nonneg hn.le, mul_add, mul_comm c] using H
    calc
      |‖f y‖ - L v| ≤ |‖f y‖ - ‖A v‖| + |‖A v‖ - L v| := abs_sub_le ..
      _ ≤ ε * ‖v‖ + (‖A v‖ + |L v|) := add_le_add hy (by simpa using abs_sub (‖A v‖) (L v))
      _ ≤ (c + ε) * ‖v‖ := by linarith

/-- **Optimal first-order linear approximation error for the norm at a zero.**
Let $f:E\to F$ be a map between real normed spaces with $f(p)=0$ and Fréchet derivative $A$
at $p$. Among all nonnegative $c$ such that some continuous real linear functional $L$ obeys
$|\|f(y)\|-L(y-p)|\le(c+\varepsilon)\|y-p\|$ near $p$ for every $\varepsilon>0$, the least
is $\|A\|$. The neighborhood may depend on $\varepsilon$ but $L$ does not.

Source: proved here. -/
theorem least_error (hf : HasFDerivAt f A p) (h0 : f p = 0) :
    IsLeast {c : ℝ | 0 ≤ c ∧ ∃ L : E →L[ℝ] ℝ,
      ∀ ε > 0, ∀ᶠ y in 𝓝 p, |‖f y‖ - L (y - p)| ≤ (c + ε) * ‖y - p‖} ‖A‖ := by
  refine ⟨⟨norm_nonneg _, 0, (residual_bound_iff hf h0 0 _).mpr ?_⟩, ?_⟩
  · intro u hu; simpa [hu] using A.le_opNorm u
  · rintro c ⟨hc, L, h⟩; apply ContinuousLinearMap.opNorm_le_of_unit_norm hc; intro u hu
    have H := (residual_bound_iff hf h0 L c).mp h u hu; linarith [abs_nonneg (L u)]

/-- **Differentiability of the norm of a differentiable map at a zero.**
Let $f:E\to F$ be a map between real normed spaces, with $f(p)=0$ and Fréchet derivative
$A$ at $p$. For a continuous real linear functional $L$ on $E$, the function $y\mapsto\|f(y)\|$
has Fréchet derivative $L$ at $p$ if and only if both $A$ and $L$ are zero.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3, Exercise
8.3.2, p. 43, asks about failure of differentiability of the Euclidean norm at the planar
origin. Taking $f$ to be the identity recovers that case. The criterion is derived here. -/
theorem hasFDerivAt_iff (hf : HasFDerivAt f A p) (h0 : f p = 0) (L : E →L[ℝ] ℝ) :
    HasFDerivAt (fun y => ‖f y‖) L p ↔ A = 0 ∧ L = 0 := by
  have hform : HasFDerivAt (fun y => ‖f y‖) L p ↔
      ∀ ε > 0, ∀ᶠ y in 𝓝 p, |‖f y‖ - L (y - p)| ≤ (0 + ε) * ‖y - p‖ := by
    simp only [hasFDerivAt_iff_isLittleO, isLittleO_iff, h0, norm_zero, sub_zero,
      Real.norm_eq_abs, zero_add]
  rw [hform, residual_bound_iff hf h0]; constructor
  · intro h
    have hA : ‖A‖ ≤ 0 := ContinuousLinearMap.opNorm_le_of_unit_norm le_rfl (fun u hu => by
      linarith [h u hu, abs_nonneg (L u)])
    have hL : ‖L‖ ≤ 0 := ContinuousLinearMap.opNorm_le_of_unit_norm le_rfl (fun u hu => by
      rw [Real.norm_eq_abs]; linarith [h u hu, norm_nonneg (A u)])
    exact ⟨norm_le_zero_iff.mp hA, norm_le_zero_iff.mp hL⟩
  · rintro ⟨rfl, rfl⟩; simp

end NormAtZeroResidual
