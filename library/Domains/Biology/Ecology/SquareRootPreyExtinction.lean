/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-time prey extinction under a square-root functional response

`WantedExt.Biology.SquareRootPreyExtinctionWanted.IsSolution` specifies nonnegative solutions of
the predator–prey equations on the forward half-line.

## Main results

* `WantedExt.Biology.SquareRootPreyExtinctionWanted.finite_time_prey_extinction` proves extinction
  under the strict initial threshold and constructs a global solution with the stated
  nonconvergence property.

The private helpers `WantedExt.Biology.SquareRootPreyExtinctionWanted.predator_lower` and
`WantedExt.Biology.SquareRootPreyExtinctionWanted.universal_extinction` use exponential integrating
factors. `WantedExt.Biology.SquareRootPreyExtinctionWanted.local_axis_curve` constructs a polynomial
ODE trajectory backward from the extinction axis.
`WantedExt.Biology.SquareRootPreyExtinctionWanted.join_derivative` and
`WantedExt.Biology.SquareRootPreyExtinctionWanted.extinguishing_solution` join its squared prey
coordinate to zero and its predator coordinate to an exponential tail.

## References

Source: Kendall H. Bearden and Kwadwo Antwi-Fordjour,
"On a Predator-Prey Model with Square Root Functional Response",
Journal of Applied Nonlinear Dynamics 15 (2026), 401–408,
https://doi.org/10.5890/jand.2026.06.011;
Preprint: Bearden and Antwi-Fordjour, “Comment on predator-prey dynamical behavior and
stability with square root functional response”, arXiv:2307.06793v1, §2, Theorem 2.3 and its
proof, https://arxiv.org/abs/2307.06793v1.
-/

@[expose] public section
namespace WantedExt.Biology.SquareRootPreyExtinctionWanted
open Filter Topology Set
def IsSolution (r α β : ℝ) (x y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    0 ≤ x t ∧ 0 ≤ y t ∧
      HasDerivAt x (r * x t * (1 - x t) - y t * Real.sqrt (x t)) t ∧
      HasDerivAt y (-α * y t + β * y t * Real.sqrt (x t)) t

private theorem predator_lower (r α β : ℝ) (hβ : 0 < β)
    (x y : ℝ → ℝ) (hsol : IsSolution r α β x y) (t : ℝ) (ht : 0 ≤ t) :
    y 0 ≤ Real.exp (α * t) * y t := by
  let f := fun s => Real.exp (α * s) * y s
  let f' := fun s => Real.exp (α * s) * (β * y s * Real.sqrt (x s))
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivAt f (f' s) s := by
    convert (((hasDerivAt_id s).const_mul α).exp.mul (hsol s hs).2.2.2) using 1 <;>
      dsimp [f, f'] <;> first | rfl | ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt)
    intro s hs
    exact mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg hβ.le (hsol s (interior_subset hs)).2.1)
        (Real.sqrt_nonneg _))
  simpa [f] using hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht

private theorem universal_extinction (r α β : ℝ) (hr : 0 < r) (hα : 0 < α)
    (hβ : 0 < β) (x y : ℝ → ℝ) (hsol : IsSolution r α β x y)
    (hx0 : 0 < x 0) (hthreshold : (r + 2 * α) * Real.sqrt (x 0) < y 0) :
    ∃ T : ℝ, 0 < T ∧ x T = 0 := by
  by_contra! hn
  have hx (t : ℝ) (ht : 0 ≤ t) : 0 < x t := by
    rcases ht.eq_or_lt with h | h
    · simpa [← h] using hx0
    · exact lt_of_le_of_ne (hsol t ht).1 (Ne.symm (hn t h))
  let c := r / 2 + α
  have hc : 0 < c := by dsimp [c]; linarith
  have hc0 : c ≠ 0 := ne_of_gt hc
  let a := y 0 / (2 * c)
  let f := fun t => Real.exp (-(r / 2) * t) * Real.sqrt (x t) -
    a * Real.exp (-c * t)
  let f' := fun t => Real.exp (-(r / 2) * t) *
      (-r / 2 * Real.sqrt (x t) ^ 3 - y t / 2) +
      a * c * Real.exp (-c * t)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f (f' t) t := by
    have hs := (hsol t ht).2.2.1.sqrt (ne_of_gt (hx t ht))
    have hsq := Real.sq_sqrt (hsol t ht).1
    have hs0 : Real.sqrt (x t) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hx t ht))
    convert ((((hasDerivAt_id t).const_mul (-(r / 2))).exp.mul hs).sub
      (((hasDerivAt_id t).const_mul (-c)).exp.const_mul a)) using 1
    all_goals first
    | rfl
    | (dsimp [f']; rw [← hsq, Real.sqrt_sq (Real.sqrt_nonneg _)]; field_simp; ring)
  have hnpos (t : ℝ) (ht : 0 ≤ t) : f' t ≤ 0 := by
    have hl := predator_lower r α β hβ x y hsol t ht
    have hexp : Real.exp (-c * t) =
        Real.exp (-(r / 2) * t) / Real.exp (α * t) := by
      rw [← Real.exp_sub]
      congr 1
      dsimp [c]
      ring
    have ha : a * c = y 0 / 2 := by dsimp [a]; field_simp
    have hl' : y 0 * Real.exp (-c * t) ≤
        Real.exp (-(r / 2) * t) * y t := by
      rw [hexp, ← mul_div_assoc]
      apply (div_le_iff₀ (Real.exp_pos (α * t))).2
      nlinarith [mul_le_mul_of_nonneg_left hl (Real.exp_pos (-(r / 2) * t)).le]
    have hcube : 0 ≤ Real.sqrt (x t) ^ 3 := pow_nonneg (Real.sqrt_nonneg _) _
    have hneg : Real.exp (-(r / 2) * t) * (r * Real.sqrt (x t) ^ 3) ≥ 0 :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg hr.le hcube)
    dsimp [f']
    rw [ha]
    nlinarith
  have hm : AntitoneOn f (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hnpos t (interior_subset ht))
  have hbound : ∀ᶠ t : ℝ in atTop, -a * Real.exp (-c * t) ≤ f 0 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have := hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
    have := mul_nonneg (Real.exp_pos (-(r / 2) * t)).le (Real.sqrt_nonneg (x t))
    dsimp [f] at *
    linarith
  have hlim : Tendsto (fun t : ℝ => -a * Real.exp (-c * t)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos hc).2 tendsto_id)
    simpa using h.const_mul (-a)
  have hnonneg : 0 ≤ f 0 := le_of_tendsto hlim hbound
  have ha' : Real.sqrt (x 0) < a := by
    dsimp [a]
    apply (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hc)).2
    dsimp [c]
    nlinarith
  have : 0 ≤ Real.sqrt (x 0) - a := by simpa [f] using hnonneg
  linarith

private theorem join_derivative (f g : ℝ → ℝ) (d : ℝ)
    (hf : HasDerivAt f d 0) (hg : HasDerivAt g d 0) (hfg : f 0 = g 0) :
    HasDerivAt (fun t => if t ≤ 0 then f t else g t) d 0 := by
  have hl : HasDerivWithinAt (fun t => if t ≤ 0 then f t else g t) d (Iic 0) 0 :=
    hf.hasDerivWithinAt.congr_of_mem (fun t ht => ite_eq_left ht) le_rfl
  have hr : HasDerivWithinAt (fun t => if t ≤ 0 then f t else g t) d (Ici 0) 0 := by
    apply hg.hasDerivWithinAt.congr_of_mem _ le_rfl
    intro t ht
    by_cases h : t ≤ 0
    · have : t = 0 := le_antisymm h ht
      simp [this, hfg]
    · exact ite_eq_right h
  have h := hl.union hr
  simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using h

private theorem local_axis_curve (r α β : ℝ) :
    ∃ (u v : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ u 0 = 0 ∧ v 0 = 1 ∧
      (∀ t ∈ Icc (-δ) 0,
        0 ≤ u t ∧ 0 < v t ∧ u t ^ 2 < 1 ∧
        (r + 2 * α) * u t < v t ∧
        HasDerivAt u (r / 2 * u t * (1 - u t ^ 2) - v t / 2) t ∧
        HasDerivAt v (-α * v t + β * v t * u t) t) ∧
      0 < u (-δ) := by
  let f := fun p : ℝ × ℝ =>
    (r / 2 * p.1 * (1 - p.1 ^ 2) - p.2 / 2, -α * p.2 + β * p.2 * p.1)
  have hf : ContDiff ℝ 1 f := by dsimp [f]; fun_prop
  obtain ⟨z, hz, ε, hε, hd⟩ :=
    hf.contDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
      (x₀ := ((0, 1) : ℝ × ℝ)) 0
  have hz0 := hd 0 (by constructor <;> linarith)
  have hv : ContinuousAt (fun t => (z t).2) 0 := hz0.continuousAt.snd
  have hu : ContinuousAt (fun t => (z t).1) 0 := hz0.continuousAt.fst
  have hfield : ContinuousAt (fun t => (f (z t)).1) 0 :=
    (hf.continuous.continuousAt.comp hz0.continuousAt).fst
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (z t).2 :=
    hv.eventually (Ioi_mem_nhds (by simp [hz]))
  have heu : ∀ᶠ t in 𝓝 (0 : ℝ), (z t).1 ^ 2 < 1 :=
    (hu.pow 2).eventually (Iio_mem_nhds (by simp [hz]))
  have het : ∀ᶠ t in 𝓝 (0 : ℝ), (r + 2 * α) * (z t).1 < (z t).2 :=
    (hu.const_mul (r + 2 * α)).eventually_lt hv (by simp [hz])
  have hed : ∀ᶠ t in 𝓝 (0 : ℝ), (f (z t)).1 < 0 :=
    hfield.eventually (Iio_mem_nhds (by simp [f, hz]))
  obtain ⟨η, hη, hηprop⟩ := Metric.eventually_nhds_iff.mp
    (hev.and (heu.and (het.and hed)))
  let δ := min ε η / 2
  have hδ : 0 < δ := by dsimp [δ]; exact div_pos (lt_min hε hη) (by norm_num)
  have hδε : δ < ε := by dsimp [δ]; have := min_le_left ε η; linarith
  have hδη : δ < η := by dsimp [δ]; have := min_le_right ε η; linarith
  have hmem (t : ℝ) (ht : t ∈ Icc (-δ) 0) : t ∈ Ioo (0 - ε) (0 + ε) := by
    constructor <;> linarith [ht.1, ht.2]
  have hp (t : ℝ) (ht : t ∈ Icc (-δ) 0) :=
    hηprop (show dist t 0 < η by rw [Real.dist_eq, sub_zero, abs_of_nonpos ht.2]; linarith [ht.1])
  have hm : StrictAntiOn (fun t => (z t).1) (Icc (-δ) 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t ht => (hd t (hmem t ht)).continuousAt.fst.continuousWithinAt)
    intro t ht
    have hd' : HasDerivAt (fun t => (z t).1) ((f (z t)).1) t := by
      simpa using HasFDerivAt.hasDerivAt ((hd t (hmem t (interior_subset ht))).fst)
    rw [hd'.deriv]
    exact (hp t (interior_subset ht)).2.2.2
  have hupos (t : ℝ) (ht : t ∈ Icc (-δ) 0) (ht0 : t < 0) : 0 < (z t).1 := by
    have := hm ht (show (0 : ℝ) ∈ Icc (-δ) 0 by constructor <;> linarith) ht0
    simpa [hz] using this
  refine ⟨fun t => (z t).1, fun t => (z t).2, δ, hδ, by simp [hz], by simp [hz], ?_,
    hupos (-δ) ⟨le_rfl, by linarith⟩ (by linarith)⟩
  intro t ht
  refine ⟨?_, (hp t ht).1, (hp t ht).2.1, (hp t ht).2.2.1, ?_, ?_⟩
  · rcases ht.2.eq_or_lt with heq | hlt
    · simp [heq, hz]
    · exact (hupos t ht hlt).le
  · simpa [f] using HasFDerivAt.hasDerivAt ((hd t (hmem t ht)).fst)
  · simpa [f] using HasFDerivAt.hasDerivAt ((hd t (hmem t ht)).snd)

private theorem extinguishing_solution (r α β : ℝ) :
    ∃ (x y : ℝ → ℝ), IsSolution r α β x y ∧
      0 < x 0 ∧ x 0 ≤ 1 ∧ 0 < y 0 ∧
      (r + 2 * α) * Real.sqrt (x 0) < y 0 ∧
      ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t → x t = 0 := by
  obtain ⟨u, v, δ, hδ, hu0, hv0, hl, hup⟩ := local_axis_curve r α β
  let X := fun s : ℝ => if s ≤ 0 then u s ^ 2 else 0
  let Y := fun s : ℝ => if s ≤ 0 then v s else Real.exp (-α * s)
  have h00 : (0 : ℝ) ∈ Icc (-δ) 0 := ⟨by linarith, le_rfl⟩
  have hdX0 : HasDerivAt X 0 0 := by
    apply join_derivative (fun s => u s ^ 2) (fun _ => 0) 0
    · convert (hl 0 h00).2.2.2.2.1.pow 2 using 1; simp [hu0]
    · exact hasDerivAt_const _ _
    · simp [hu0]
  have hdY0 : HasDerivAt Y (-α) 0 := by
    apply join_derivative v (fun s => Real.exp (-α * s)) (-α)
    · simpa [hu0, hv0] using (hl 0 h00).2.2.2.2.2
    · simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-α)).exp
    · simp [hv0]
  have hdX (s : ℝ) (hs : -δ ≤ s) (hs0 : s ≤ 0) :
      HasDerivAt X (r * X s * (1 - X s) - Y s * Real.sqrt (X s)) s := by
    rcases hs0.eq_or_lt with heq | hlt
    · subst s
      simpa [X, Y, hu0, hv0] using hdX0
    · have he : X =ᶠ[𝓝 s] fun t => u t ^ 2 := by
        filter_upwards [Iio_mem_nhds hlt] with t ht
        exact ite_eq_left ht.le
      convert ((hl s ⟨hs, hs0⟩).2.2.2.2.1.pow 2).congr_of_eventuallyEq he using 1
      dsimp [X, Y]
      rw [ite_eq_left hs0, ite_eq_left hs0, Real.sqrt_sq (hl s ⟨hs, hs0⟩).1]
      ring
  have hdY (s : ℝ) (hs : -δ ≤ s) (hs0 : s ≤ 0) :
      HasDerivAt Y (-α * Y s + β * Y s * Real.sqrt (X s)) s := by
    rcases hs0.eq_or_lt with heq | hlt
    · subst s
      simpa [X, Y, hu0, hv0] using hdY0
    · have he : Y =ᶠ[𝓝 s] v := by
        filter_upwards [Iio_mem_nhds hlt] with t ht
        exact ite_eq_left ht.le
      convert (hl s ⟨hs, hs0⟩).2.2.2.2.2.congr_of_eventuallyEq he using 1
      simp [X, Y, hs0, Real.sqrt_sq (hl s ⟨hs, hs0⟩).1]
  have hdXp (s : ℝ) (hs : 0 < s) : HasDerivAt X 0 s := by
    apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact ite_eq_right (not_le_of_gt ht)
  have hdYp (s : ℝ) (hs : 0 < s) : HasDerivAt Y (-α * Y s) s := by
    have he : Y =ᶠ[𝓝 s] fun t => Real.exp (-α * t) := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      exact ite_eq_right (not_le_of_gt ht)
    convert (((hasDerivAt_id s).const_mul (-α)).exp).congr_of_eventuallyEq he using 1
    dsimp [Y]
    rw [ite_eq_right (not_le_of_gt hs)]
    ring
  let x := fun t => X (t - δ)
  let y := fun t => Y (t - δ)
  have hsol : IsSolution r α β x y := by
    intro t ht
    have hs : -δ ≤ t - δ := by linarith
    by_cases h : t - δ ≤ 0
    · have hl' := hl (t - δ) ⟨hs, h⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp [x, X]
        rw [ite_eq_left h]
        exact sq_nonneg _
      · dsimp [y, Y]
        rw [ite_eq_left h]
        exact hl'.2.1.le
      · simpa only [x, y, Function.comp_def, id_eq, mul_one] using
          (hdX (t - δ) hs h).comp t ((hasDerivAt_id t).sub_const δ)
      · simpa only [x, y, Function.comp_def, id_eq, mul_one] using
          (hdY (t - δ) hs h).comp t ((hasDerivAt_id t).sub_const δ)
    · have hp : 0 < t - δ := lt_of_not_ge h
      refine ⟨by simp only [x, X, ite_eq_right h, le_refl], ?_, ?_, ?_⟩
      · simpa only [y, Y, ite_eq_right h] using (Real.exp_pos (-α * (t - δ))).le
      · simpa only [x, y, X, ite_eq_right h, Real.sqrt_zero, mul_zero, sub_zero, add_zero,
          Function.comp_def, id_eq, mul_one] using
          (hdXp (t - δ) hp).comp t ((hasDerivAt_id t).sub_const δ)
      · simpa only [x, y, X, ite_eq_right h, Real.sqrt_zero, mul_zero, sub_zero, add_zero,
          Function.comp_def, id_eq, mul_one] using
          (hdYp (t - δ) hp).comp t ((hasDerivAt_id t).sub_const δ)
  have hm : (-δ) ∈ Icc (-δ) 0 := ⟨le_rfl, by linarith⟩
  refine ⟨x, y, hsol, ?_, ?_, ?_, ?_, δ, hδ, ?_⟩
  · simpa [x, X, hδ.le] using pow_pos hup 2
  · simpa [x, X, hδ.le] using (hl (-δ) hm).2.2.1.le
  · simpa [y, Y, hδ.le] using (hl (-δ) hm).2.1
  · simpa [x, X, y, Y, hδ.le, Real.sqrt_sq hup.le] using (hl (-δ) hm).2.2.2.1
  · intro t ht
    dsimp [x, X]
    by_cases h : t - δ ≤ 0
    · have heq : t - δ = 0 := by linarith
      simp [heq, hu0]
    · exact ite_eq_right h

/-- **Finite-time prey extinction under a square-root functional response.**
Let $r,\alpha,\beta>0$. A solution consists of two real functions $x,y$ of real time. For every
$t\ge0$ they are nonnegative and satisfy $x'=rx(1-x)-y\sqrt{x}$ and
$y'=-\alpha y+\beta y\sqrt{x}$. Every such solution with $0<x(0)\le1$, $y(0)>0$ and
$(r+2\alpha)\sqrt{x(0)}<y(0)$ has $x(T)=0$ for some $T>0$. For every positive parameter choice
there exists a solution satisfying these initial conditions and hitting the axis in finite time. If
$\alpha<\beta$, this same solution can be chosen not to converge to
$((\alpha/\beta)^2,r\alpha(\beta^2-\alpha^2)/\beta^3)$ as $t\to\infty$.

Source: Kendall H. Bearden and Kwadwo Antwi-Fordjour,
"On a Predator-Prey Model with Square Root Functional Response",
Journal of Applied Nonlinear Dynamics 15 (2026), 401–408,
https://doi.org/10.5890/jand.2026.06.011;
Preprint: Bearden and Antwi-Fordjour, “Comment on predator-prey dynamical behavior and
stability with square root functional response”, arXiv:2307.06793v1, §2, Theorem 2.3 and its
proof, https://arxiv.org/abs/2307.06793v1. The strict extinction threshold is the source’s. This
formulation restricts the initial prey population to at most one and specifies a solution on the
entire forward half-line; the paper does not separately prove that continuation statement. -/
public theorem finite_time_prey_extinction
    (r α β : ℝ) (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β) :
    (∀ (x y : ℝ → ℝ)
      (hsol : IsSolution r α β x y)
      (hx0 : 0 < x 0) (hx1 : x 0 ≤ 1) (hy0 : 0 < y 0)
      (hthreshold : (r + 2 * α) * Real.sqrt (x 0) < y 0),
      ∃ T : ℝ, 0 < T ∧ x T = 0) ∧
    (∃ x y : ℝ → ℝ,
      IsSolution r α β x y ∧
      0 < x 0 ∧ x 0 ≤ 1 ∧ 0 < y 0 ∧
      (r + 2 * α) * Real.sqrt (x 0) < y 0 ∧
      (∃ T : ℝ, 0 < T ∧ x T = 0) ∧
      (α < β →
        ¬ Tendsto (fun t => (x t, y t)) atTop
          (𝓝 (((α / β) ^ 2, r * α * (β ^ 2 - α ^ 2) / β ^ 3) : ℝ × ℝ)))) := by
  constructor
  · intro x y hsol hx0 _ _ hthreshold
    exact universal_extinction r α β hr hα hβ x y hsol hx0 hthreshold
  · obtain ⟨x, y, hsol, hx0, hx1, hy0, hthreshold, T, hT, hvanish⟩ :=
      extinguishing_solution r α β
    refine ⟨x, y, hsol, hx0, hx1, hy0, hthreshold, ⟨T, hT, hvanish T le_rfl⟩, ?_⟩
    intro _ hconv
    have hzero : Tendsto x atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop T] with t ht
      exact (hvanish t ht).symm
    have heq : (0 : ℝ) = (α / β) ^ 2 := tendsto_nhds_unique hzero hconv.fst_nhds
    exact (ne_of_gt (pow_pos (div_pos hα hβ) 2)) heq.symm

end WantedExt.Biology.SquareRootPreyExtinctionWanted
