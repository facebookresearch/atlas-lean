/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import MathlibExt.Analysis.Convex.FirstOrderCondition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Module

/-!
# The second-order condition for convexity

A twice differentiable function on a convex set with nonempty interior is convex if and only if
its Hessian is positive semidefinite at every point. The case of an open convex set (necessarily
with nonempty interior when nonempty) is Boyd–Vandenberghe §3.1.4, a special case of the results
here. We pass the first and second
derivatives explicitly: `f' y : E →L[ℝ] ℝ` is the derivative of `f` at `y` and
`f'' y : E →L[ℝ] E →L[ℝ] ℝ` the derivative of `f'` at `y`, so `f'' y v v` is the Hessian quadratic
form `vᵀ ∇²f(y) v`.

The proof restricts `f` to lines: `g t = f (x + t d)` has `g' t = f' (x + t d) d` and
`g'' t = f'' (x + t d) d d`. Nonnegative `g''` makes `g'` monotone and `g` convex; conversely,
for convex `f` the first-order condition makes `t ↦ f' (y + t v) v` nondecreasing, so its
derivative `f'' y v v` at `0` is nonnegative. At a point `y` that need not be interior, the
same argument is run along the two segments from `y` towards `z ± δ v` for an interior point `z`.

## Main results

* `convexOn_of_hessian_nonneg`: PSD Hessian on a convex set implies convexity.
* `hessian_nonneg_of_convexOn`: convexity on a set with nonempty interior implies a PSD Hessian.
* `convexOn_iff_hessian_nonneg`: the equivalence (Boyd–Vandenberghe §3.1.4, exercise 3.8).
-/

@[expose] public section

namespace MathlibExt.Analysis.Convex.SecondOrderCondition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem hasDerivAt_line_point (x d : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • d) d t := by
  simpa using ((hasDerivAt_id t).smul_const d).const_add x

/-- Along a line, the derivative of `t ↦ f' (x + t d) d` is `f'' (x + t d) d d`. -/
private theorem hasDerivAt_line_deriv {f' : E → E →L[ℝ] ℝ} {f'' : E → E →L[ℝ] E →L[ℝ] ℝ}
    {x d : E} {t : ℝ} (h : HasFDerivAt f' (f'' (x + t • d)) (x + t • d)) :
    HasDerivAt (fun s : ℝ => f' (x + s • d) d) (f'' (x + t • d) d d) t := by
  have hc : HasDerivAt (fun s : ℝ => f' (x + s • d)) (f'' (x + t • d) d) t := by
    simpa [Function.comp_def] using (h.comp t (hasDerivAt_line_point x d t).hasFDerivAt).hasDerivAt
  simpa using hc.clm_apply (hasDerivAt_const t d)

/-- **Positive semidefinite Hessian implies convexity.** Let `s` be convex, and let `f` have
derivative `f' y` and second derivative `f'' y` at every `y ∈ s`. If `0 ≤ f'' y v v` for all
`y ∈ s` and all `v`, then `f` is convex on `s`. The set `s` need not be open: the derivatives are
two-sided (`HasFDerivAt`) at every point of `s`.

Source: S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
§3.1.4 (proof left as exercise 3.8), where `s` is open; that statement is the special case of an
open `s`. -/
theorem convexOn_of_hessian_nonneg {s : Set E} {f : E → ℝ} {f' : E → E →L[ℝ] ℝ}
    {f'' : E → E →L[ℝ] E →L[ℝ] ℝ} (hs : Convex ℝ s)
    (hf : ∀ y ∈ s, HasFDerivAt f (f' y) y) (hf' : ∀ y ∈ s, HasFDerivAt f' (f'' y) y)
    (hpsd : ∀ y ∈ s, ∀ v, 0 ≤ f'' y v v) : ConvexOn ℝ s f := by
  refine ⟨hs, fun x hx y hy a b ha hb hab => ?_⟩
  set d := y - x with hd
  set T : Set ℝ := {t | x + t • d ∈ s} with hT
  have hTc : Convex ℝ T := by
    intro t₁ ht₁ t₂ ht₂ p q hp hq hpq
    have h := hs ht₁ ht₂ hp hq hpq
    have : p • (x + t₁ • d) + q • (x + t₂ • d) = x + (p • t₁ + q • t₂) • d := by
      calc p • (x + t₁ • d) + q • (x + t₂ • d) = (p + q) • x + (p * t₁ + q * t₂) • d := by
            module
        _ = x + (p • t₁ + q • t₂) • d := by rw [hpq, one_smul, smul_eq_mul, smul_eq_mul]
    rw [this] at h
    exact h
  have h0 : (0 : ℝ) ∈ T := by simp [hT, hx]
  have h1 : (1 : ℝ) ∈ T := by simp [hT, hd, hy]
  set g : ℝ → ℝ := fun t => f (x + t • d) with hg
  have hgd : ∀ t ∈ T, HasDerivAt g (f' (x + t • d) d) t := by
    intro t ht
    simpa [hg, Function.comp_def] using
      ((hf _ ht).comp t (hasDerivAt_line_point x d t).hasFDerivAt).hasDerivAt
  have hφd : ∀ t ∈ T, HasDerivAt (fun s : ℝ => f' (x + s • d) d) (f'' (x + t • d) d d) t :=
    fun t ht => hasDerivAt_line_deriv (hf' _ ht)
  have hmono : MonotoneOn (fun s : ℝ => f' (x + s • d) d) T := by
    refine monotoneOn_of_deriv_nonneg hTc (fun t ht => (hφd t ht).continuousAt.continuousWithinAt)
      ?_ ?_
    · exact fun t ht => (hφd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ T := interior_subset ht
      rw [(hφd t ht').deriv]
      exact hpsd _ ht' d
  have hgconv : ConvexOn ℝ T g := by
    refine MonotoneOn.convexOn_of_deriv hTc
      (fun t ht => (hgd t ht).continuousAt.continuousWithinAt) ?_ ?_
    · exact fun t ht => (hgd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t₁ ht₁ t₂ ht₂ h12
      rw [(hgd t₁ (interior_subset ht₁)).deriv, (hgd t₂ (interior_subset ht₂)).deriv]
      exact hmono (interior_subset ht₁) (interior_subset ht₂) h12
  have key := hgconv.2 h0 h1 ha hb hab
  simp only [hg, smul_eq_mul, mul_zero, mul_one, zero_smul, add_zero, one_smul, zero_add] at key
  have hpt : x + b • d = a • x + b • y := by
    obtain rfl : a = 1 - b := by linarith
    rw [hd]
    module
  have hy' : x + d = y := by rw [hd]; abel
  rw [hpt, hy'] at key
  simpa [smul_eq_mul] using key

/-- **Convexity implies a positive semidefinite Hessian.** Let `s` have nonempty interior, let
`f` be convex on `s`, with derivative `f' z` at every `z ∈ s` and second derivative `f'' y` at
`y ∈ s`. Then `0 ≤ f'' y v v` for every `v`. The point `y` may lie on the boundary of `s`. The
interior cannot simply be dropped: on `s = {0} ⊆ ℝ`, `f x = -x²` is convex but `f'' 0 1 1 = -2`.

Source: S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
§3.1.4 (proof left as exercise 3.8), where `s` is open; that statement is the special case of an
open nonempty `s`. -/
theorem hessian_nonneg_of_convexOn {s : Set E} {f : E → ℝ} {f' : E → E →L[ℝ] ℝ}
    {f'' : E → E →L[ℝ] E →L[ℝ] ℝ} (hso : (interior s).Nonempty) (hconv : ConvexOn ℝ s f)
    (hf : ∀ z ∈ s, HasFDerivAt f (f' z) z) {y : E} (hy : y ∈ s)
    (hf'' : HasFDerivAt f' (f'' y) y) (v : E) : 0 ≤ f'' y v v := by
  obtain ⟨z, hz⟩ := hso
  have hzn : s ∈ nhds z := mem_interior_iff_mem_nhds.mp hz
  have hcont : Continuous (fun t : ℝ => z + t • v) := by fun_prop
  have hev : {t : ℝ | z + t • v ∈ s} ∈ nhds (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hzn)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hev
  have hδpos : 0 < ε / 2 := by positivity
  have hplus : z + (ε / 2) • v ∈ s := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδpos]; linarith)
  have hminus : z + (-(ε / 2)) • v ∈ s := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδpos]; linarith)
  have hmem : ∀ w ∈ s, ∀ t ∈ Set.Icc (0 : ℝ) 1, y + t • (w - y) ∈ s := by
    intro w hw t ht
    have := hconv.1 hy hw (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t) ht.1 (by ring)
    convert this using 1
    module
  have hline : ∀ w : E, HasDerivAt (fun t : ℝ => f' (y + t • w) v) (f'' y w v) 0 := by
    intro w
    have hl : HasDerivAt (fun t : ℝ => y + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
    have h0 : HasFDerivAt f' (f'' y) (y + (0 : ℝ) • w) := by simpa using hf''
    have hc : HasDerivAt (fun t : ℝ => f' (y + t • w)) (f'' y w) 0 := by
      simpa [Function.comp_def] using (h0.comp (0 : ℝ) hl.hasFDerivAt).hasDerivAt
    simpa using hc.clm_apply (hasDerivAt_const (0 : ℝ) v)
  set p := z + (ε / 2) • v - y with hp
  set q := z + (-(ε / 2)) • v - y with hq
  have hφ := (hline p).sub (hline q)
  have hpq : p - q = (2 * (ε / 2)) • v := by rw [hp, hq]; module
  have hderiv : f'' y p v - f'' y q v = (2 * (ε / 2)) * f'' y v v := by
    rw [← sub_apply, ← map_sub, hpq, map_smul, smul_apply, smul_eq_mul]
  have hmono : ∀ a ∈ s, ∀ b ∈ s, 0 ≤ f' a (a - b) - f' b (a - b) := by
    intro a ha b hb
    have h1 := FirstOrderCondition.add_fderiv_le_of_convexOn hconv ha hb (hf a ha)
    have h2 := FirstOrderCondition.add_fderiv_le_of_convexOn hconv hb ha (hf b hb)
    have e1 : f' a (a - b) = -f' a (b - a) := by rw [← map_neg, neg_sub]
    rw [e1]
    linarith
  have hpos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 ≤ t⁻¹ • ((f' (y + (0 + t) • p) v - f' (y + (0 + t) • q) v) -
        (f' (y + (0 : ℝ) • p) v - f' (y + (0 : ℝ) • q) v)) := by
    have hmemI : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hmemI] with t ht
    simp only [zero_add, zero_smul, add_zero, sub_self, sub_zero, smul_eq_mul]
    have ha := hmem _ hplus t ⟨ht.1.le, ht.2.le⟩
    have hb := hmem _ hminus t ⟨ht.1.le, ht.2.le⟩
    have hm := hmono _ ha _ hb
    have hab : (y + t • p) - (y + t • q) = (t * (2 * (ε / 2))) • v := by
      rw [add_sub_add_left_eq_sub, ← smul_sub, hpq, smul_smul]
    rw [hab, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub] at hm
    have hX : 0 ≤ f' (y + t • p) v - f' (y + t • q) v :=
      (mul_nonneg_iff_of_pos_left (mul_pos ht.1 (by positivity))).mp hm
    exact mul_nonneg (inv_nonneg.2 ht.1.le) hX
  have hlim := hφ.tendsto_slope_zero_right
  have h2 := ge_of_tendsto hlim hpos
  rw [hderiv] at h2
  exact (mul_nonneg_iff_of_pos_left (by positivity)).mp h2

/-- **Second-order characterization of convexity.** On a convex set `s` with nonempty interior
where `f` is twice differentiable, `f` is convex if and only if its Hessian is positive
semidefinite at every point: `0 ≤ f'' y v v` for all `y ∈ s` and all `v`.

Source: S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
§3.1.4 (proof left as exercise 3.8), where `s` is open; that statement is the special case of an
open nonempty `s`. -/
theorem convexOn_iff_hessian_nonneg {s : Set E} {f : E → ℝ} {f' : E → E →L[ℝ] ℝ}
    {f'' : E → E →L[ℝ] E →L[ℝ] ℝ} (hso : (interior s).Nonempty) (hs : Convex ℝ s)
    (hf : ∀ y ∈ s, HasFDerivAt f (f' y) y) (hf' : ∀ y ∈ s, HasFDerivAt f' (f'' y) y) :
    ConvexOn ℝ s f ↔ ∀ y ∈ s, ∀ v, 0 ≤ f'' y v v :=
  ⟨fun h y hy v => hessian_nonneg_of_convexOn hso h hf hy (hf' y hy) v,
    convexOn_of_hessian_nonneg hs hf hf'⟩

end MathlibExt.Analysis.Convex.SecondOrderCondition
