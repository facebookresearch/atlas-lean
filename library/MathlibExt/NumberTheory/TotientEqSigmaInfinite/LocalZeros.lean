/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Analytic.Order
public import MathlibExt.NumberTheory.LSeries.ZeroCounts
public import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Complex.JensenFormula
import MathlibExt.Analysis.Complex.FiniteZerosInDiscOfHolomorphic
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.LFunctionBound
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Liouville
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import MathlibExt.NumberTheory.LSeries.RiemannZetaLogDeriv
import MathlibExt.NumberTheory.ShiftedZetaMoments.DiskDerivative

/-!
# Local zeros and logarithmic derivatives

Jensen's bound for the number of zeros in a disc, the division of an analytic function by finitely
many zeros of finite order, Landau's local partial-fraction formula for `f' / f`, a polynomial
bound for Dirichlet `L`-functions of nontrivial characters to every nonzero modulus on
`re s ≥ 1 / 2`, and a bound for `L' / L` for every character of nonzero modulus on the lines
`re s = 1 + d`, `0 < d ≤ 1`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.TotientEqSigmaInfinite

open ComplexZeroCounts

/-- If `f` is analytic on a neighbourhood of every point of `S`, then `countWithMultiplicity` of `f`
over its zeros in `S` equals (as an integer) the finite sum `∑ᶠ` of the divisor of `f` on `S`. Both
sums are totalised: a zero of infinite order contributes zero, and a sum with infinite support is
zero. When `f` has finitely many zeros in `S`, all of finite order, the common value is the number
of zeros of `f` in `S` counted with multiplicity. -/
private theorem count_eq_divisor {f : ℂ → ℂ} {S : Set ℂ} (hf : AnalyticOnNhd ℂ f S) :
    (countWithMultiplicity f {z | z ∈ S ∧ f z = 0} : ℤ) =
      ∑ᶠ z, MeromorphicOn.divisor f S z := by
  rw [countWithMultiplicity, finsum_mem_def]
  refine ((Nat.castAddMonoidHom ℤ).map_finsum_of_injective Nat.cast_injective _).trans ?_
  refine finsum_congr fun z => ?_
  by_cases hz : z ∈ S
  · rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hz]
    by_cases he : f z = 0
    · rw [Set.indicator_of_mem (show z ∈ {u | u ∈ S ∧ f u = 0} from ⟨hz, he⟩)]
      generalize analyticOrderAt f z = e
      cases e using ENat.recTopCoe <;> rfl
    · simp [he, (hf z hz).analyticOrderAt_eq_zero.mpr he]
  · simp [hz]

/-- **Jensen's bound for the zeros in a disc.** If `0 < r < R`, `f` is analytic on the closed disc
of centre `s₀` and radius `R`, `f s₀ ≠ 0` and `‖f s‖ ≤ M ‖f s₀‖` on that disc, then the number of
zeros of `f`, with multiplicity, in the closed disc of radius `r` is at most
`log M / log (R / r)`. -/
theorem zeroCount_closedBall_le_of_lt (f : ℂ → ℂ) (s₀ : ℂ) (r R M : ℝ) (hr : 0 < r)
    (hrR : r < R) (hf : AnalyticOnNhd ℂ f (Metric.closedBall s₀ R)) (h0 : f s₀ ≠ 0)
    (hM : ∀ s ∈ Metric.closedBall s₀ R, ‖f s‖ ≤ M * ‖f s₀‖) :
    (countWithMultiplicity f {ρ | ρ ∈ Metric.closedBall s₀ r ∧ f ρ = 0} : ℝ) ≤
      Real.log M / Real.log (R / r) := by
  -- Normalize the central value to one before using Jensen's inequality.
  have hR : 0 < R := hr.trans hrR
  have hpos := norm_pos_iff.mpr h0
  have hM1 : 1 ≤ M := le_of_mul_le_mul_right
    (by rw [one_mul]; exact hM s₀ (Metric.mem_closedBall_self hR.le)) hpos
  have hcenter : ((f s₀)⁻¹ • f) s₀ = 1 := inv_mul_cancel₀ h0
  have hbound (s : ℂ) (hs : s ∈ Metric.sphere s₀ |R|) : ‖((f s₀)⁻¹ • f) s‖ ≤ M := by
    rw [abs_of_pos hR] at hs
    rw [Pi.smul_apply, norm_smul, norm_inv, inv_mul_le_iff₀ hpos, mul_comm]
    exact hM s (Metric.sphere_subset_closedBall hs)
  have hJ := AnalyticOnNhd.sum_divisor_le (c := s₀) (r := r) (R := R)
    (f := (f s₀)⁻¹ • f) (by rwa [abs_of_pos hr])
    (by rw [abs_of_pos hr, abs_of_pos hR]; linarith) hM1
    (by rw [abs_of_pos hR]; exact hf.const_smul) (by rw [hcenter]; exact one_ne_zero) hbound
  have hsmall := hf.mono (Metric.closedBall_subset_closedBall hrR.le)
  rw [abs_of_pos hr, MeromorphicOn.divisor_const_smul (inv_ne_zero h0),
    ← count_eq_divisor hsmall, Int.cast_natCast, hcenter, norm_one, div_one] at hJ
  exact hJ

/-- **Jensen's bound for the zeros in the half disc.** If `f` is analytic on the closed disc of
centre `s₀` and radius `R > 0`, `f s₀ ≠ 0` and `‖f s‖ ≤ M ‖f s₀‖` on that disc, then the number of
zeros of `f`, with multiplicity, in the closed disc of radius `R / 2` is at most `log M / log 2`. -/
theorem zeroCount_closedBall_le (f : ℂ → ℂ) (s₀ : ℂ) (R M : ℝ) (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall s₀ R)) (h0 : f s₀ ≠ 0)
    (hM : ∀ s ∈ Metric.closedBall s₀ R, ‖f s‖ ≤ M * ‖f s₀‖) :
    (countWithMultiplicity f {ρ | ρ ∈ Metric.closedBall s₀ (R / 2) ∧ f ρ = 0} : ℝ) ≤
      Real.log M / Real.log 2 := by
  have h := zeroCount_closedBall_le_of_lt f s₀ (R / 2) R M (by positivity) (by linarith) hf h0 hM
  rwa [show R / (R / 2) = 2 by field_simp] at h

open MathlibExt.Analysis.Complex.FiniteZerosInDiscOfHolomorphicWanted in
/-- The zeros of an analytic function with `f s₀ ≠ 0` in the closed disc of centre `s₀` and
radius `R / 2` form a finite set, when `f` is analytic on the closed disc of radius `R > 0`. -/
theorem zeros_closedBall_finite {f : ℂ → ℂ} {s₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall s₀ R)) (h0 : f s₀ ≠ 0) :
    {ρ | ρ ∈ Metric.closedBall s₀ (R / 2) ∧ f ρ = 0}.Finite := by
  have hfin := finite_zeros_in_ball_of_not_identically_zero f s₀ (3 * R / 4)
    ⟨Metric.ball s₀ R, Metric.isOpen_ball, Metric.closedBall_subset_ball (by linarith),
      (hf.mono Metric.ball_subset_closedBall).differentiableOn⟩
    (fun h => h0 (h s₀ (Metric.mem_ball_self (by positivity))))
  exact hfin.subset fun ρ hρ => ⟨Metric.closedBall_subset_ball (by linarith) hρ.1, hρ.2⟩

/-- The zero count is monotone under inclusion in a finite set. -/
theorem countWithMultiplicity_le_of_subset {f : ℂ → ℂ} {S S' : Set ℂ} (h : S ⊆ S')
    (hS' : S'.Finite) : countWithMultiplicity f S ≤ countWithMultiplicity f S' := by
  unfold countWithMultiplicity
  rw [finsum_mem_eq_finite_toFinset_sum _ (hS'.subset h), finsum_mem_eq_finite_toFinset_sum _ hS']
  exact Finset.sum_le_sum_of_subset (Set.Finite.toFinset_subset_toFinset.mpr h)

/-- The zero count of a union of two finite sets is at most the sum of the zero counts. -/
theorem countWithMultiplicity_union_le {f : ℂ → ℂ} {S S' : Set ℂ} (hS : S.Finite)
    (hS' : S'.Finite) :
    countWithMultiplicity f (S ∪ S') ≤ countWithMultiplicity f S + countWithMultiplicity f S' := by
  unfold countWithMultiplicity
  exact (Nat.le_add_right _ _).trans_eq
    (finsum_mem_union_inter (f := fun z => (analyticOrderAt f z).toNat) hS hS')

/-- Logarithmic derivative of a zero-free function: there is `C > 0` such that, if `G` is
analytic and has no zero on the closed disc of centre `s₀` and radius `R > 0`, and
`‖G s‖ ≤ M ‖G s₀‖` there, then `‖G'(s) / G(s)‖ ≤ C log M / R` on the closed disc of radius
`R / 2`. -/
private lemma logDeriv_le_of_ne_zero : ∃ C : ℝ, 0 < C ∧ ∀ (G : ℂ → ℂ) (s₀ : ℂ) (R M : ℝ), 0 < R →
    AnalyticOnNhd ℂ G (Metric.closedBall s₀ R) → (∀ s ∈ Metric.closedBall s₀ R, G s ≠ 0) →
    (∀ s ∈ Metric.closedBall s₀ R, ‖G s‖ ≤ M * ‖G s₀‖) →
    ∀ s ∈ Metric.closedBall s₀ (R / 2), ‖deriv G s / G s‖ ≤ C * Real.log M / R := by
  refine ⟨24, by norm_num, fun G s₀ R M hR hG hG0 hM s hs => ?_⟩
  have hGs₀ : G s₀ ≠ 0 := hG0 s₀ (Metric.mem_closedBall_self hR.le)
  have hM1 : 1 ≤ M := by
    have h1 := hM s₀ (Metric.mem_closedBall_self hR.le)
    have h2 : 0 < ‖G s₀‖ := norm_pos_iff.mpr hGs₀
    by_contra h
    push Not at h
    nlinarith
  -- the logarithmic derivative is holomorphic on the open disc
  have hD : DifferentiableOn ℂ (fun z => deriv G z / G z) (Metric.ball s₀ R) := by
    intro z hz
    have hz' : z ∈ Metric.closedBall s₀ R := Metric.ball_subset_closedBall hz
    exact ((hG z hz').deriv.differentiableAt.div (hG z hz').differentiableAt
      (hG0 z hz')).differentiableWithinAt
  -- a logarithm `H` of `G / G s₀` with `H s₀ = 0`
  obtain ⟨H, hH0, hH⟩ := hD.isExactOn_ball.with_val_at s₀ 0
  have hexp : ∀ z ∈ Metric.ball s₀ R, Complex.exp (H z) = G z / G s₀ := by
    have hK : ∀ z ∈ Metric.ball s₀ R,
        HasDerivAt (fun w => G w * Complex.exp (-H w)) 0 z := by
      intro z hz
      have hz' : z ∈ Metric.closedBall s₀ R := Metric.ball_subset_closedBall hz
      have h1 := (hG z hz').differentiableAt.hasDerivAt
      have h2 := ((hH z hz).neg).cexp
      convert h1.mul h2 using 1
      field_simp [hG0 z hz']
      ring
    intro z hz
    have := (Metric.isOpen_ball (x := s₀) (ε := R)).is_const_of_deriv_eq_zero
      (convex_ball s₀ R).isPreconnected
      (fun z hz => (hK z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hK z hz).deriv) hz (Metric.mem_ball_self hR)
    rw [hH0, neg_zero, Complex.exp_zero, mul_one] at this
    rw [eq_div_iff hGs₀, ← this, mul_comm, mul_assoc, ← Complex.exp_add]
    simp
  have hre : ∀ z ∈ Metric.ball s₀ R, (H z).re ≤ Real.log M := by
    intro z hz
    have hz' : z ∈ Metric.closedBall s₀ R := Metric.ball_subset_closedBall hz
    have h1 : Real.exp (H z).re = ‖G z‖ / ‖G s₀‖ := by
      rw [← Complex.norm_exp, hexp z hz, norm_div]
    have h2 : ‖G z‖ / ‖G s₀‖ ≤ M := by
      rw [div_le_iff₀ (norm_pos_iff.mpr hGs₀)]
      exact hM z hz'
    have h3 : 0 < ‖G z‖ / ‖G s₀‖ :=
      div_pos (norm_pos_iff.mpr (hG0 z hz')) (norm_pos_iff.mpr hGs₀)
    calc (H z).re = Real.log (Real.exp (H z).re) := (Real.log_exp _).symm
      _ = Real.log (‖G z‖ / ‖G s₀‖) := by rw [h1]
      _ ≤ Real.log M := Real.log_le_log h3 h2
  have hsb : s ∈ Metric.ball s₀ R := by
    rw [Metric.mem_closedBall] at hs
    rw [Metric.mem_ball]
    linarith
  have hderiv : deriv H s = deriv G s / G s := (hH s hsb).deriv
  rw [← hderiv]
  -- Borel–Carathéodory on the disc of radius `R`, then Cauchy's estimate on the circle of
  -- radius `R / 4` around `s`, with `log M + δ` for every `δ > 0`
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  set M' := Real.log M + δ * R / 24 with hM'
  have hM'0 : 0 < M' := by positivity
  set φ : ℂ → ℂ := fun w => H (s₀ + w) with hφ
  have hφd : DifferentiableOn ℂ φ (Metric.ball 0 R) := by
    intro w hw
    have hw' : s₀ + w ∈ Metric.ball s₀ R := by
      rw [Metric.mem_ball] at hw ⊢
      simpa using hw
    exact ((hH _ hw').differentiableAt.comp w
      ((differentiableAt_const s₀).add differentiableAt_id)).differentiableWithinAt
  have hφre : Set.MapsTo φ (Metric.ball 0 R) {z | z.re ≤ M'} := by
    intro w hw
    have hw' : s₀ + w ∈ Metric.ball s₀ R := by
      rw [Metric.mem_ball] at hw ⊢
      simpa using hw
    have := hre _ hw'
    simp only [Set.mem_ofPred_eq, φ]
    linarith [show 0 < δ * R / 24 by positivity]
  have hφ0 : φ 0 = 0 := by simp [φ, hH0]
  have hHd : DifferentiableOn ℂ H (Metric.ball s₀ R) :=
    fun z hz => (hH z hz).differentiableAt.differentiableWithinAt
  have hsub : Metric.closedBall s (R / 4) ⊆ Metric.ball s₀ R := by
    intro z hz
    rw [Metric.mem_closedBall] at hz hs
    rw [Metric.mem_ball]
    calc dist z s₀ ≤ dist z s + dist s s₀ := dist_triangle _ _ _
      _ < R := by linarith
  have hcl : DiffContOnCl ℂ H (Metric.ball s (R / 4)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball s (by positivity)]
    exact hHd.mono hsub
  have hbound : ∀ z ∈ Metric.sphere s (R / 4), ‖H z‖ ≤ 6 * M' := by
    intro z hz
    have hz3 : ‖z - s₀‖ ≤ 3 * R / 4 := by
      rw [Metric.mem_sphere] at hz
      rw [Metric.mem_closedBall] at hs
      rw [← dist_eq_norm]
      calc dist z s₀ ≤ dist z s + dist s s₀ := dist_triangle _ _ _
        _ ≤ 3 * R / 4 := by linarith
    have hzb : z - s₀ ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff]
      linarith
    have hbc := Complex.borelCaratheodory_zero hM'0 hφd hφre hR hzb hφ0
    have he : φ (z - s₀) = H z := by simp [φ]
    rw [he] at hbc
    refine hbc.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (z - s₀)]
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hcl hbound
  calc ‖deriv H s‖ ≤ 6 * M' / (R / 4) := hc
    _ = 24 * Real.log M / R + δ := by rw [hM']; field_simp; ring

/-- Dividing out the zeros in the half disc: if `f` is analytic on the closed disc of centre `s₀`
and radius `R > 0`, `f s₀ ≠ 0` and `‖f s‖ ≤ M ‖f s₀‖` there, then some `G` is analytic and
zero-free on the closed disc of radius `R / 2`, satisfies `‖G s‖ ≤ M ‖G s₀‖` there, and has
logarithmic derivative `f' / f - ∑_ρ 1 / (s - ρ)` at every point of that disc where `f ≠ 0`, the
sum running over the zeros `ρ` of `f` in that disc, with multiplicity. -/
private lemma exists_zero_free_quotient (f : ℂ → ℂ) (s₀ : ℂ) (R M : ℝ) (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall s₀ R)) (h0 : f s₀ ≠ 0)
    (hM : ∀ s ∈ Metric.closedBall s₀ R, ‖f s‖ ≤ M * ‖f s₀‖) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (Metric.closedBall s₀ (R / 2)) ∧
      (∀ s ∈ Metric.closedBall s₀ (R / 2), G s ≠ 0) ∧
      (∀ s ∈ Metric.closedBall s₀ (R / 2), ‖G s‖ ≤ M * ‖G s₀‖) ∧
      ∀ s ∈ Metric.closedBall s₀ (R / 2), f s ≠ 0 →
        deriv G s / G s = deriv f s / f s -
          ∑ᶠ ρ ∈ {ρ | ρ ∈ Metric.closedBall s₀ (R / 2) ∧ f ρ = 0},
            ((analyticOrderAt f ρ).toNat : ℂ) / (s - ρ) := by
  classical
  -- the zeros in the half disc form a finite set `Z`
  have hs₀U : s₀ ∈ Metric.closedBall s₀ R := Metric.mem_closedBall_self hR.le
  have hord_fin : ∀ ρ ∈ Metric.closedBall s₀ R, analyticOrderAt f ρ ≠ ⊤ := fun ρ hρ =>
    hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall s₀ R).isPreconnected hs₀U hρ
      (by rw [(hf s₀ hs₀U).analyticOrderAt_eq_zero.mpr h0]; exact ENat.zero_ne_top)
  have hZfin : {ρ | ρ ∈ Metric.closedBall s₀ (R / 2) ∧ f ρ = 0}.Finite :=
    zeros_closedBall_finite hR hf h0
  set Z := hZfin.toFinset with hZ
  have hZsub : ∀ ρ ∈ Z, ρ ∈ Metric.closedBall s₀ (R / 2) := fun ρ hρ =>
    ((hZfin.mem_toFinset).mp hρ).1
  have hsub := Metric.closedBall_subset_closedBall (x := s₀) (show R / 2 ≤ R by linarith)
  obtain ⟨G, hGa, hZ0, hfPG⟩ := ShiftedZetaMoments.exists_remove_zeros (Z := Z) hf
    (fun ρ hρ => ⟨hsub (hZsub ρ hρ), hord_fin ρ (hsub (hZsub ρ hρ))⟩)
  refine ⟨G, hGa.mono hsub, ?_, ?_, ?_⟩
  · intro s hs
    by_cases hfs : f s = 0
    · exact hZ0 s (hZfin.mem_toFinset.mpr ⟨hs, hfs⟩)
    · intro h
      apply hfs
      rw [hfPG s, h, mul_zero]
  · intro s hs
    have h := ShiftedZetaMoments.norm_quotient_le_of_factors (by positivity : 0 < R / 2)
      (by linarith : R / 2 < R) h0 (fun z hz => hM z (Metric.sphere_subset_closedBall hz))
      hZsub hGa hfPG (hsub hs)
    rwa [mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr h0), show R - R / 2 = R / 2 by ring,
      div_self (by positivity : R / 2 ≠ 0), one_pow, mul_one] at h
  · intro s hs hfs
    have h := ShiftedZetaMoments.logDeriv_remove_zeros hfPG (hGa s (hsub hs)).differentiableAt hfs
    simp only [logDeriv_apply, analyticOrderNatAt] at h
    rw [finsum_mem_eq_finite_toFinset_sum _ hZfin, h, add_sub_cancel_left]

/-- **Landau's local partial-fraction formula.** There is `C > 0` such that, if `f` is analytic
on the closed disc of centre `s₀` and radius `R > 0`, `f s₀ ≠ 0` and `‖f s‖ ≤ M ‖f s₀‖` on that
disc, then at every point `s` of the closed disc of radius `R / 4` with `f s ≠ 0`,
`‖f'(s) / f(s) - ∑_ρ 1 / (s - ρ)‖ ≤ C log M / R`, where `ρ` runs over the zeros of `f` in the
closed disc of radius `R / 2`, with multiplicity. -/
theorem logDeriv_sub_sum_zeros_le : ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ) (s₀ : ℂ) (R M : ℝ), 0 < R →
    AnalyticOnNhd ℂ f (Metric.closedBall s₀ R) → f s₀ ≠ 0 →
    (∀ s ∈ Metric.closedBall s₀ R, ‖f s‖ ≤ M * ‖f s₀‖) →
    ∀ s ∈ Metric.closedBall s₀ (R / 4), f s ≠ 0 →
      ‖deriv f s / f s - ∑ᶠ ρ ∈ {ρ | ρ ∈ Metric.closedBall s₀ (R / 2) ∧ f ρ = 0},
        ((analyticOrderAt f ρ).toNat : ℂ) / (s - ρ)‖ ≤ C * Real.log M / R := by
  obtain ⟨C, hC, hL⟩ := logDeriv_le_of_ne_zero
  refine ⟨2 * C, by positivity, fun f s₀ R M hR hf h0 hM s hs hfs => ?_⟩
  obtain ⟨G, hG, hG0, hGM, hGd⟩ := exists_zero_free_quotient f s₀ R M hR hf h0 hM
  have hs' : s ∈ Metric.closedBall s₀ (R / 2 / 2) := by
    rw [Metric.mem_closedBall] at hs ⊢
    linarith
  rw [← hGd s (Metric.closedBall_subset_closedBall (by linarith) hs) hfs]
  calc ‖deriv G s / G s‖ ≤ C * Real.log M / (R / 2) :=
        hL G s₀ (R / 2) M (by positivity) hG hG0 hGM s hs'
    _ = 2 * C * Real.log M / R := by field_simp

/-- **Polynomial bound for `L(s, χ)` on `re s ≥ 1 / 2`.** There is `C > 0` such that for every
nonzero modulus `r`, every nontrivial complex Dirichlet character `χ` modulo `r` and every `s`
with `re s ≥ 1 / 2`, `‖L(s, χ)‖ ≤ C r (|im s| + 2)`. -/
theorem norm_LFunction_le : ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) [NeZero r],
    ∀ χ : DirichletCharacter ℂ r, χ ≠ 1 → ∀ s : ℂ, 1 / 2 ≤ s.re →
      ‖χ.LFunction s‖ ≤ C * r * (|s.im| + 2) := by
  refine ⟨4, by norm_num, ?_⟩
  intro r _ χ hχ s hs
  have hσ : 0 < s.re := by linarith
  rw [LFunction_eq_abelContinuation χ hχ hσ]
  refine (norm_abelContinuation_le _ (norm_abelPartialSum_le χ hχ) hσ).trans ?_
  have hs' : ‖s‖ ≤ s.re + |s.im| := by
    have := Complex.norm_le_abs_re_add_abs_im s
    rwa [abs_of_pos hσ] at this
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  rw [div_le_iff₀ hσ]
  have h1 := mul_nonneg (mul_nonneg hr0 (abs_nonneg s.im)) (by linarith : 0 ≤ 2 * s.re - 1)
  have h2 := mul_nonneg hr0 hσ.le
  have h3 := mul_le_mul_of_nonneg_right hs' (by positivity : (0 : ℝ) ≤ 2 * r)
  nlinarith

/-- For every Dirichlet character `χ` modulo a positive integer and all reals `1 < u ≤ re s`,
`‖L'(s, χ) / L(s, χ)‖ ≤ ‖ζ'(u) / ζ(u)‖`. -/
private lemma norm_logDeriv_LFunction_le_riemannZeta {r : ℕ} [NeZero r]
    (χ : DirichletCharacter ℂ r) {s : ℂ} {u : ℝ} (hu : 1 < u) (hs : u ≤ s.re) :
    ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ ‖deriv riemannZeta u / riemannZeta u‖ := by
  have hs1 := hu.trans_le hs
  have hu' : 1 < (u : ℂ).re := hu
  let f (n : ℕ) := (ArithmeticFunction.vonMangoldt n : ℂ)
  let g (n : ℕ) := χ n * f n
  have hsum : Summable (LSeries.term f u) := ArithmeticFunction.LSeriesSummable_vonMangoldt hu'
  have hsum' : Summable (LSeries.term g s) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs1
  have hterm (n : ℕ) : ‖LSeries.term g s n‖ ≤ (LSeries.term f u n).re := by
    refine (LSeries.norm_term_le_of_re_le_re g (show (u : ℂ).re ≤ s.re from hs) n).trans ?_
    refine (LSeries.norm_term_le _ (g := f) (by
      unfold g
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _))).trans ?_
    rw [LSeries.norm_term_eq, LSeries.term_def]
    split
    · simp
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (by positivity)]
      simp [f, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have he : LSeries g s = -deriv χ.LFunction s / χ.LFunction s := by
    rw [χ.deriv_LFunction_eq_deriv_LSeries hs1, χ.LFunction_eq_LSeries hs1]
    exact DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs1
  have hz : LSeries f u = -deriv riemannZeta u / riemannZeta u :=
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hu'
  rw [neg_div] at he hz
  rw [← norm_neg, ← he, ← norm_neg (deriv riemannZeta _ / _), ← hz]
  refine (norm_tsum_le_tsum_norm hsum'.norm).trans (le_trans ?_ (Complex.re_le_norm _))
  rw [LSeries, Complex.re_tsum hsum]
  exact hsum'.norm.tsum_le_tsum hterm (Complex.reCLM.summable hsum)

/-- **`L' / L` on the lines `re s = 1 + d`.** There is `D > 0` such that for every positive
integer `r`, every Dirichlet character `χ` modulo `r`, every real `d` with `0 < d ≤ 1` and every
`s` with `re s = 1 + d`, `L(s, χ) ≠ 0` and `‖L'(s, χ) / L(s, χ)‖ ≤ D / d`. -/
theorem logDeriv_LFunction_le : ∃ D : ℝ, 0 < D ∧ ∀ (r : ℕ) [NeZero r]
    (χ : DirichletCharacter ℂ r) (s : ℂ) (d : ℝ), 0 < d → d ≤ 1 → s.re = 1 + d →
      χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ D / d := by
  obtain ⟨C, α, hα, hz⟩ := MetaMathlibExt.exists_norm_logDeriv_riemannZeta_le_inv_norm_add
  refine ⟨1 + 2 / α + |C|, by positivity, fun r _ χ s d hd hd1 hs => ⟨?_, ?_⟩⟩
  · refine DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr fun h => ?_)
      (by rw [hs]; linarith)
    rw [h, Complex.one_re] at hs
    linarith
  let u := min d (α / 2)
  have hu : 0 < u := by unfold u; positivity
  have hua : u < α := (min_le_right _ _).trans_lt (by linarith)
  have h := hz u 0 hu hua (by norm_num)
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real,
    Real.norm_of_nonneg hu.le] at h
  have h' := norm_logDeriv_LFunction_le_riemannZeta χ (u := 1 + u) (by linarith) (s := s)
    (by linarith [show u ≤ d from min_le_left _ _])
  rw [Complex.ofReal_add, Complex.ofReal_one] at h'
  refine (h'.trans h).trans ?_
  rw [le_div_iff₀ hd, add_mul]
  have hC : C * d ≤ |C| := (mul_le_mul_of_nonneg_right (le_abs_self C) hd.le).trans
    (mul_le_of_le_one_right (abs_nonneg C) hd1)
  unfold u
  rcases le_total d (α / 2) with hdd | hdd
  · rw [min_eq_left hdd, one_div, inv_mul_cancel₀ hd.ne']
    linarith [show 0 ≤ 2 / α by positivity]
  · rw [min_eq_right hdd, show (1 : ℝ) / (α / 2) = 2 / α by ring]
    linarith [mul_le_of_le_one_right (show 0 ≤ (2 : ℝ) / α by positivity) hd1]

end MathlibExt.NumberTheory.TotientEqSigmaInfinite
