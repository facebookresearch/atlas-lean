/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A bounded derivative without a differentiable endpoint extension

On the positive axis the function is the product of the argument and the sine of its logarithm.
The prefactor forces the function to zero, but cancels out of the difference quotient at zero.
-/

public section

open Filter Set Topology

namespace Real

/-- **Derivative of the logarithmically oscillating product.** At every $x\ne0$ the function
$t\mapsto t\sin(\log t)$ has derivative $\sin(\log x)+\cos(\log x)$. Here $\log$ is Mathlib's
`Real.log`, which equals $\log|x|$ and has derivative $1/x$ also for $x<0$; the positive axis
used in the exercise is the special case $x>0$.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.2, Exercise 4.2.14(b), p. 170. This
derivative formula away from zero is derived here for a witness suggested by the exercise's
hint. -/
theorem hasDerivAt_mul_sin_log {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => t * sin (log t)) (sin (log x) + cos (log x)) x := by
  convert (hasDerivAt_id x).fun_mul ((hasDerivAt_sin (log x)).comp x (hasDerivAt_log hx))
    using 1 <;> simp [id_eq, mul_comm, hx]

/-- **A bounded derivative.** For every real $x$, the absolute value of the derivative at $x$ of
$t\mapsto t\sin(\log t)$ is at most $2$. Away from $0$ this is the derivative formula; at $0$
the bound $|t\sin(\log t)|\le|t|$ bounds the derivative by $1$. The open unit interval
$0<x<1$ of the exercise is the special case.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.2, Exercise 4.2.14(b), p. 170. The explicit
bound is derived here for this witness. -/
theorem abs_deriv_mul_sin_log_le_two {x : ℝ} :
    |deriv (fun t : ℝ => t * sin (log t)) x| ≤ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h := norm_deriv_le_of_lip' (f := fun t : ℝ => t * sin (log t)) (x₀ := 0) zero_le_one
      (Filter.Eventually.of_forall fun y => by
        simp only [zero_mul, sub_zero, one_mul, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg y) (abs_sin_le_one _))
    rw [Real.norm_eq_abs] at h
    linarith
  · rw [(hasDerivAt_mul_sin_log hx).deriv]
    exact (abs_add_le _ _).trans (by linarith [abs_sin_le_one (log x), abs_cos_le_one (log x)])

/-- **A continuous endpoint extension of the oscillating product.** Extending
$x\mapsto x\sin(\log x)$ on $(0,1)$ by the value zero at $0$ gives a continuous function on
$[0,1)$. The formula at zero is interpreted with $\log 0=0$.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.2, Exercise 4.2.14(a)–(b), p. 170. Part (a)
asks for a continuous extension. This particular extension is constructed here for part (b). -/
theorem continuousOn_mul_sin_log_Ico : ContinuousOn (fun t : ℝ => t * sin (log t)) (Ico 0 1) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hpos
  · apply ContinuousAt.continuousWithinAt
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun {y} hy => ?_⟩
    simp only [zero_mul, Real.dist_eq, sub_zero, abs_mul] at hy ⊢
    exact (mul_le_of_le_one_right (abs_nonneg y) (abs_sin_le_one _)).trans_lt hy
  · exact (hasDerivAt_mul_sin_log hpos.ne').continuousAt.continuousWithinAt

private theorem sin_log_limit_eq {L : ℝ} (h : Tendsto (fun x => sin (log x)) (𝓝[>] 0) (𝓝 L))
    (u : ℝ) : sin u = L := by
  have ht : Tendsto (fun n : ℕ => u - n * (2 * π)) atTop atBot := by
    simpa only [sub_eq_add_neg, Function.comp_apply] using tendsto_atBot_add_const_left _ u
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const
        (show 0 < 2 * π by positivity)))
  have hseq := h.comp (tendsto_exp_atBot_nhdsGT.comp ht)
  have hc : Tendsto (fun _ : ℕ => sin u) atTop (𝓝 L) := by
    simpa only [Function.comp_def, log_exp, sin_sub_nat_mul_two_pi] using hseq
  exact tendsto_nhds_unique tendsto_const_nhds hc

/-- **No differentiable extension at the left endpoint.** If $g:\mathbb R\to\mathbb R$ agrees
with $x\mapsto x\sin(\log x)$ for all sufficiently small $x>0$, then $g$ is not differentiable
at $0$ relative to $[0,1)$. No choice of $g(0)$ repairs the right derivative. Agreement on all
of $0<x<1$, as in the exercise, is the special case.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.2, Exercise 4.2.14(b), p. 170. The exercise
asks for a counterexample; the obstruction for every agreeing extension is proved here. -/
theorem not_differentiableWithinAt_extension_mul_sin_log {g : ℝ → ℝ}
    (heq : g =ᶠ[𝓝[>] 0] (fun t : ℝ => t * sin (log t))) :
    ¬ DifferentiableWithinAt ℝ g (Ico 0 1) 0 := by
  intro hd
  have hfilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[Ico 0 1] 0 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT (zero_lt_one : (0 : ℝ) < 1)]
    exact nhdsWithin_mono _ Ioo_subset_Ico_self
  have hg0 : g 0 = 0 := by
    have h := (hd.continuousWithinAt.tendsto.mono_left hfilter).congr' heq
    simpa only [zero_mul] using tendsto_nhds_unique h
      ((continuousOn_mul_sin_log_Ico 0 (by simp)).tendsto.mono_left hfilter)
  have hd' := hd.hasDerivWithinAt.mono Ioo_subset_Ico_self
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioo 0 1)).mp hd'
  rw [nhdsWithin_Ioo_eq_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] at hs
  have hsin : Tendsto (fun x => sin (log x)) (𝓝[>] 0) (𝓝 (derivWithin g (Ico 0 1) 0)) := by
    apply hs.congr'
    filter_upwards [heq, self_mem_nhdsWithin] with t ht htpos
    rw [slope_def_field, ht, hg0, sub_zero, sub_zero,
      mul_div_cancel_left₀ _ (ne_of_gt (show (0 : ℝ) < t from htpos))]
  have hzero := sin_log_limit_eq hsin 0
  have hone := sin_log_limit_eq hsin (π / 2)
  rw [sin_zero] at hzero
  rw [sin_pi_div_two] at hone
  linarith

/-- **Bounded derivative need not give a differentiable endpoint extension.** There is a real
function $f$ differentiable on $(0,1)$ with $|f'(x)|\le 2$ there, continuous on $[0,1)$, but
not differentiable at $0$ relative to $[0,1)$.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.2, Exercise 4.2.14(b), p. 170; the bound two
is furnished by the chosen witness. -/
theorem exists_bounded_deriv_not_differentiableWithinAt_endpoint :
    ∃ f : ℝ → ℝ, DifferentiableOn ℝ f (Ioo 0 1) ∧ (∀ x ∈ Ioo 0 1, |deriv f x| ≤ 2) ∧
      ContinuousOn f (Ico 0 1) ∧ ¬ DifferentiableWithinAt ℝ f (Ico 0 1) 0 := by
  refine ⟨fun t => t * sin (log t), fun x hx => (hasDerivAt_mul_sin_log hx.1.ne').differentiableAt
    |>.differentiableWithinAt, fun _ _ => abs_deriv_mul_sin_log_le_two,
    continuousOn_mul_sin_log_Ico, not_differentiableWithinAt_extension_mul_sin_log EventuallyEq.rfl⟩

end Real
