/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.ODE.OrbitalStability

/-!
# Tests for stability of a set and the first variational equation

* For a point `xs`, stability of the set `{xs}` implies Lyapunov stability of `xs`
  (`IsLyapunovStable`). The converse fails: for `x' = x²` on `ℝ`, the point `0` is Lyapunov stable,
  as no forward solution starts at a positive point, but `{0}` is not stable, as the solutions that
  start at positive points blow up in finite time and cannot be continued to all times.
* The empty set is stable for every field. For the zero field, whose solutions are constant, every
  set is stable.
* A periodic orbit: in a finite-dimensional real inner product space, if every solution keeps its
  norm and can be continued to a forward solution, every sphere centred at `0` is stable. For
  `z' = i z` on `ℂ`, whose solutions are `exp(i t) z₀`, the unit circle is stable.
* For a continuous linear field `A`, the first variational equation along any curve is `v' = A v`.
  The zero curve solves the first variational equation along any curve, and sums and real
  multiples of solutions are solutions.
* For `f(x) = x²` on `ℝ` along the constant curve `1`, where `Df(1)` is multiplication by `2`, the
  curve `t ↦ exp(2t)` solves the first variational equation.
-/

namespace MathlibExtTest.Analysis.ODE.OrbitalStability

open Set Filter Topology Metric MathlibExt.Analysis.ODE

section Stability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- For a point, stability of the set `{xs}` implies Lyapunov stability of `xs`. -/
theorem isLyapunovStable_of_isLyapunovStableSet_singleton {f : E → E} {xs : E}
    (h : IsLyapunovStableSet f {xs}) : IsLyapunovStable f xs := by
  intro ε hε
  obtain ⟨V, hV, -, hsol⟩ := h (ball xs ε) (by rw [nhdsSet_singleton]; exact ball_mem_nhds xs hε)
  rw [nhdsSet_singleton] at hV
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨r, hr, fun x hx h0 t ht => ?_⟩
  have hx0 : x 0 ∈ V := hrV (by rwa [mem_ball, dist_eq_norm])
  have h1 := (hsol (t + 1) (by linarith) x (fun s hs => hx s hs.1) hx0).1 t ⟨ht, by linarith⟩
  rwa [mem_ball, dist_eq_norm] at h1

theorem isLyapunovStableSet_empty (f : E → E) : IsLyapunovStableSet f ∅ :=
  fun _ _ => ⟨∅, by simp [nhdsSet_empty], empty_subset _, fun _ _ _ _ h0 => by simp at h0⟩

/- A solution of `x' = 0` on `[0, T)` is constant there. -/
theorem eq_of_hasDerivAt_zero {x : ℝ → E} {T : ℝ} (hx : ∀ t ∈ Ico 0 T, HasDerivAt x 0 t) {t : ℝ}
    (ht : t ∈ Ico 0 T) : x t = x 0 := by
  have hd : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt x 0 s := fun s hs => hx s ⟨hs.1, hs.2.trans_lt ht.2⟩
  exact constant_of_has_deriv_right_zero
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ⟨ht.1, le_rfl⟩

/- For the zero field, every set is stable. -/
theorem isLyapunovStableSet_zero (Γ : Set E) : IsLyapunovStableSet (0 : E → E) Γ := by
  intro U hU
  refine ⟨U, hU, subset_rfl, fun T _ x hx h0 => ⟨fun t ht => ?_, fun _ => x 0, ?_, ?_⟩⟩
  · rw [eq_of_hasDerivAt_zero (x := x) (fun s hs => by simpa using hx s hs) ht]
    exact h0
  · exact fun t _ => by simpa using hasDerivAt_const t (x 0)
  · exact fun t ht => (eq_of_hasDerivAt_zero (x := x) (fun s hs => by simpa using hx s hs) ht).symm

end Stability

section Square

/- A forward solution of `x' = x²` is nonpositive at every `t ≥ 0`: a positive value would make
`1/x` decrease at unit rate and so vanish in finite time. -/
theorem nonpos_of_isForwardSolution_sq {x : ℝ → ℝ} (hx : IsForwardSolution (fun y => y ^ 2) x)
    {t : ℝ} (ht : 0 ≤ t) : x t ≤ 0 := by
  by_contra hpos'
  have hpos : 0 < x t := not_le.1 hpos'
  have hmono : MonotoneOn x (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs => (hx s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hx s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => ?_)
    rw [(hx s (interior_subset hs)).deriv]
    positivity
  set a := x t with ha
  have hxpos : ∀ s ∈ Ici t, 0 < x s := fun s hs => hpos.trans_le (hmono ht (ht.trans hs) hs)
  have hd : ∀ s ∈ Icc t (t + 2 / a), HasDerivAt (fun s => (x s)⁻¹ + s) 0 s := by
    intro s hs
    have hne : x s ≠ 0 := (hxpos s hs.1).ne'
    have h1 := ((hx s (ht.trans hs.1)).inv hne).add (hasDerivAt_id s)
    convert h1 using 1
    · funext u
      simp
    · simp only
      rw [neg_div, div_self (pow_ne_zero 2 hne)]
      ring
  have h2a : 0 < 2 / a := by positivity
  have hT : t ≤ t + 2 / a := by linarith
  have hc := constant_of_has_deriv_right_zero
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (t + 2 / a) ⟨hT, le_rfl⟩
  have hpos2 := hxpos (t + 2 / a) hT
  have hinv : (x (t + 2 / a))⁻¹ = a⁻¹ - 2 / a := by linarith
  have : (x (t + 2 / a))⁻¹ < 0 := by
    rw [hinv]
    have : a⁻¹ - 2 / a = -a⁻¹ := by field_simp; ring
    rw [this]
    exact neg_neg_of_pos (inv_pos.2 hpos)
  exact absurd this (not_lt.2 (inv_pos.2 hpos2).le)

/- For `x' = x²`, the point `0` is Lyapunov stable: forward solutions are nondecreasing and
nonpositive. -/
theorem isLyapunovStable_sq : IsLyapunovStable (fun y : ℝ => y ^ 2) 0 := by
  intro ε hε
  refine ⟨ε, hε, fun x hx h0 t ht => ?_⟩
  have hmono : MonotoneOn x (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs => (hx s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hx s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => ?_)
    rw [(hx s (interior_subset hs)).deriv]
    positivity
  have h1 : x 0 ≤ x t := hmono (le_refl (0 : ℝ)) ht ht
  have h2 : x t ≤ 0 := nonpos_of_isForwardSolution_sq hx ht
  rw [sub_zero, Real.norm_eq_abs] at h0 ⊢
  rw [abs_of_nonpos h2]
  rw [abs_lt] at h0
  linarith [h0.1]

/- For `x' = x²`, the set `{0}` is not stable: the solution `x₀/(1 - x₀ t)` from a positive point
`x₀` blows up at `t = 1/x₀`, so it cannot be continued to a forward solution. -/
theorem not_isLyapunovStableSet_sq : ¬ IsLyapunovStableSet (fun y : ℝ => y ^ 2) {0} := by
  intro h
  obtain ⟨V, hV, -, hsol⟩ := h univ (by simp [nhdsSet_singleton])
  rw [nhdsSet_singleton] at hV
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  set a := r / 2 with ha
  have ha0 : 0 < a := by positivity
  have haV : a ∈ V := hrV (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ha0]; linarith)
  have hsolx : ∀ t ∈ Ico 0 (1 / (2 * a)),
      HasDerivAt (fun s => a / (1 - a * s)) ((fun y : ℝ => y ^ 2) (a / (1 - a * t))) t := by
    intro t ht
    have hden : 1 - a * t ≠ 0 := by
      have : a * t < 1 / 2 := by
        have := ht.2
        rw [lt_div_iff₀ (by positivity)] at this
        linarith
      linarith
    have h1 : HasDerivAt (fun s : ℝ => 1 - a * s) (-a) t := by
      simpa using ((hasDerivAt_id t).const_mul a).const_sub 1
    have h2 := (h1.inv hden).const_mul a
    convert h2 using 1
    · funext s
      rw [div_eq_mul_inv]
      rfl
    · field_simp
  obtain ⟨-, y, hy, hyx⟩ := hsol (1 / (2 * a)) (by positivity) _ hsolx (by simpa using haV)
  have hy0 : y 0 = a := by simpa using hyx 0 ⟨le_rfl, by positivity⟩
  have := nonpos_of_isForwardSolution_sq hy (le_refl (0 : ℝ))
  linarith

end Square

section Sphere

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/- If every solution keeps its norm and can be continued to a forward solution, every sphere
centred at `0` is stable: a thin shell around a sphere is a neighborhood of it. -/
theorem isLyapunovStableSet_sphere {f : F → F}
    (hnorm : ∀ (T : ℝ) (x : ℝ → F), (∀ t ∈ Ico 0 T, HasDerivAt x (f (x t)) t) →
      ∀ t ∈ Ico 0 T, ‖x t‖ = ‖x 0‖)
    (hext : ∀ (T : ℝ) (x : ℝ → F), (∀ t ∈ Ico 0 T, HasDerivAt x (f (x t)) t) →
      ∃ y, IsForwardSolution f y ∧ ∀ t ∈ Ico 0 T, y t = x t) (r : ℝ) :
    IsLyapunovStableSet f (sphere (0 : F) r) := by
  intro U hU
  rcases (sphere (0 : F) r).eq_empty_or_nonempty with he | ⟨z₀, hz₀⟩
  · rw [he]
    exact ⟨∅, by simp [nhdsSet_empty], empty_subset _, fun _ _ _ _ h0 => by simp at h0⟩
  obtain ⟨W, hWo, hsW, hWU⟩ := mem_nhdsSet_iff_exists.1 hU
  obtain ⟨δ, hδ, hδW⟩ := (isCompact_sphere (0 : F) r).exists_thickening_subset_open hWo hsW
  have hr : 0 ≤ r := by
    rw [mem_sphere_zero_iff_norm] at hz₀
    rw [← hz₀]
    exact norm_nonneg _
  have hsub : {y : F | |‖y‖ - r| < δ} ⊆ U := by
    intro y hy
    refine hWU (hδW (mem_thickening_iff.2 ?_))
    by_cases hy0 : y = 0
    · refine ⟨z₀, hz₀, ?_⟩
      rw [mem_sphere_zero_iff_norm] at hz₀
      have hy' : |‖y‖ - r| < δ := hy
      rw [hy0, norm_zero, zero_sub, abs_neg, abs_of_nonneg hr] at hy'
      rwa [hy0, dist_comm, dist_zero_right, hz₀]
    · have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy0
      refine ⟨(r / ‖y‖) • y, ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_div, abs_norm,
          abs_of_nonneg hr, div_mul_cancel₀ _ hn]
      · have hyz : y - (r / ‖y‖) • y = ((‖y‖ - r) / ‖y‖) • y := by
          rw [sub_div, div_self hn, sub_smul, one_smul]
        rw [dist_eq_norm, hyz, norm_smul, Real.norm_eq_abs, abs_div, abs_norm,
          div_mul_cancel₀ _ hn]
        exact hy
  refine ⟨{y : F | |‖y‖ - r| < δ}, ?_, hsub, fun T _ x hx h0 =>
    ⟨fun t ht => hsub ?_, hext T x hx⟩⟩
  · refine (isOpen_lt (continuous_norm.sub continuous_const).abs continuous_const).mem_nhdsSet.2 ?_
    intro y hy
    rw [mem_sphere_zero_iff_norm] at hy
    simp [hy, hδ]
  · have h0' : |‖x 0‖ - r| < δ := h0
    show |‖x t‖ - r| < δ
    rwa [hnorm T x hx t ht]

/- A solution of `z' = i z` on `[0, T)` is `exp(i t) z(0)` there. -/
theorem eq_exp_mul_of_solution {T : ℝ} {x : ℝ → ℂ}
    (hx : ∀ t ∈ Ico 0 T, HasDerivAt x (Complex.I * x t) t) {t : ℝ} (ht : t ∈ Ico 0 T) :
    x t = Complex.exp (Complex.I * t) * x 0 := by
  have hd : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivAt (fun s : ℝ => Complex.exp (-Complex.I * s) * x s) 0 s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => -Complex.I * s) (-Complex.I) s := by
      simpa using (hasDerivAt_id (s : ℝ)).ofReal_comp.const_mul (-Complex.I)
    have h2 := h1.cexp.mul (hx s ⟨hs.1, hs.2.trans_lt ht.2⟩)
    convert h2 using 1
    ring
  have hc := constant_of_has_deriv_right_zero
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ⟨ht.1, le_rfl⟩
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hc
  calc x t = Complex.exp (Complex.I * t) * (Complex.exp (-Complex.I * t) * x t) := by
        rw [← mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]
    _ = Complex.exp (Complex.I * t) * x 0 := by rw [hc]

/- For `z' = i z` on `ℂ`, the unit circle, around which the solutions run, is stable. -/
example : IsLyapunovStableSet (fun z : ℂ => Complex.I * z) (sphere 0 1) := by
  refine isLyapunovStableSet_sphere (fun T x hx t ht => ?_) (fun T x hx => ?_) 1
  · rw [eq_exp_mul_of_solution hx ht, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  · refine ⟨fun t => Complex.exp (Complex.I * t) * x 0, fun t _ => ?_, fun t ht =>
      (eq_exp_mul_of_solution hx ht).symm⟩
    have h1 : HasDerivAt (fun s : ℝ => Complex.I * s) Complex.I t := by
      simpa using (hasDerivAt_id (t : ℝ)).ofReal_comp.const_mul Complex.I
    convert (h1.cexp.mul_const (x 0)) using 1
    ring

end Sphere

section Variational

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- For a continuous linear field `A`, the first variational equation along any curve is
`v' = A v`. -/
theorem isVariationalSolution_continuousLinearMap_iff (A : E →L[ℝ] E) (γ v : ℝ → E) :
    IsVariationalSolution A γ v ↔ ∀ t, HasDerivAt v (A (v t)) t := by
  simp only [IsVariationalSolution, ContinuousLinearMap.fderiv]

theorem isVariationalSolution_zero (f : E → E) (γ : ℝ → E) : IsVariationalSolution f γ 0 := by
  intro t
  rw [Pi.zero_apply, map_zero]
  exact hasDerivAt_const t (0 : E)

theorem IsVariationalSolution.add {f : E → E} {γ v w : ℝ → E} (hv : IsVariationalSolution f γ v)
    (hw : IsVariationalSolution f γ w) : IsVariationalSolution f γ (v + w) :=
  fun t => by simpa using (hv t).add (hw t)

theorem IsVariationalSolution.const_smul {f : E → E} {γ v : ℝ → E} (c : ℝ)
    (hv : IsVariationalSolution f γ v) : IsVariationalSolution f γ (c • v) :=
  fun t => by simpa using (hv t).const_smul c

/- For `f(x) = x²` along the constant curve `1`, `Df(1)` is multiplication by `2`, and
`t ↦ exp(2t)` solves `v' = 2 v`. -/
example : IsVariationalSolution (fun x : ℝ => x ^ 2) (fun _ => 1) (fun t => Real.exp (2 * t)) := by
  intro t
  rw [(hasDerivAt_pow 2 (1 : ℝ)).hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  convert ((hasDerivAt_id t).const_mul (2 : ℝ)).exp using 1 <;> norm_num [id]

end Variational

end MathlibExtTest.Analysis.ODE.OrbitalStability
