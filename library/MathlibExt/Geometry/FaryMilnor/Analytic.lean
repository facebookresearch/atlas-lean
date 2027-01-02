/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.FaryMilnor.Perturbation

/-!
# From `C¹` isotopies to analytic isotopies

A smooth knot (an analytic, regular, `2π`-periodic curve injective on `[0, 2π)`) that is
`C¹`-isotopic to the standard circle is unknotted, with a jointly analytic isotopy: approximate
the `C¹` isotopy in `C¹` by trigonometric polynomials in `t` with polynomial coefficients in `s`,
correct the ends exactly, and keep each stage embedded by stability under small perturbations.

## Main results

* `Analytic.exists_trig_approx`: Stone–Weierstrass for trigonometric polynomials in `t` with
  polynomial coefficients in `s`, on `ℝ × [0, 1]`.
* `Analytic.exists_c1_approx_isotopy`: `C¹` approximation of a `C¹` isotopy of closed curves by a
  jointly analytic map, `2π`-periodic in `t`.
* `isUnknotted_of_c1Isotopic`: a smooth knot `C¹`-isotopic to the standard circle is unknotted.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff
open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem

namespace MathlibExt.Geometry.FaryMilnor

namespace Analytic

/-! ### Density of trigonometric polynomials with polynomial coefficients -/

private theorem fact_period_pos : Fact (0 < period) := ⟨period_pos⟩

attribute [local instance] fact_period_pos

@[fun_prop]
private theorem contDiff_ofReal {n : WithTop ℕ∞} : ContDiff ℝ n (fun x : ℝ => (x : ℂ)) :=
  Complex.ofRealCLM.contDiff

/-- The cylinder `(ℝ / 2πℤ) × [0, 1]` on which the approximation takes place. -/
private abbrev Cyl := AddCircle period × Icc (0 : ℝ) 1

/-- The complex coordinate `(x, s) ↦ s` on the cylinder. -/
private def sCoord : C(Cyl, ℂ) := ⟨fun q => ((q.2 : ℝ) : ℂ), by fun_prop⟩

/-- The functions `(x, s) ↦ e^{ikx} s^j` on the cylinder, for `(k, j) ∈ ℤ × ℕ`. -/
private def trigMono (i : ℤ × ℕ) : C(Cyl, ℂ) := (fourier i.1).comp ContinuousMap.fst * sCoord ^ i.2

/-- The value of `trigMono (k, j)` at `(x, s)` is `fourier k x * s ^ j`. -/
private theorem trigMono_apply (i : ℤ × ℕ) (q : Cyl) :
    trigMono i q = fourier i.1 q.1 * ((q.2 : ℝ) : ℂ) ^ i.2 := by
  simp [trigMono, sCoord]

/-- `trigMono` turns addition of indices into multiplication of functions. -/
private theorem trigMono_mul (i j : ℤ × ℕ) : trigMono i * trigMono j = trigMono (i + j) := by
  ext q
  simp only [ContinuousMap.mul_apply, trigMono_apply, Prod.fst_add, Prod.snd_add, fourier_add,
    pow_add]
  ring

/-- The complex span of the functions `trigMono`. -/
private def trigSpan : Submodule ℂ C(Cyl, ℂ) := Submodule.span ℂ (range trigMono)

/-- `trigSpan` is closed under multiplication. -/
private theorem mul_mem_trigSpan {f g : C(Cyl, ℂ)} (hf : f ∈ trigSpan) (hg : g ∈ trigSpan) :
    f * g ∈ trigSpan := by
  have h := Submodule.mul_mem_mul hf hg
  rw [trigSpan, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
  exact ⟨i + j, (trigMono_mul i j).symm⟩

/-- The inclusion `ℝ → ℂ` as a continuous map. -/
private def ofRealCM : C(ℝ, ℂ) := ⟨fun x => (x : ℂ), Complex.continuous_ofReal⟩

/-- The real part as a continuous map. -/
private def reCM : C(ℂ, ℝ) := ⟨Complex.re, Complex.continuous_re⟩

/-- The imaginary part as a continuous map. -/
private def imCM : C(ℂ, ℝ) := ⟨Complex.im, Complex.continuous_im⟩

/-- The real functions on the cylinder whose complexification is in `trigSpan`. -/
private def trigAlg : Subalgebra ℝ C(Cyl, ℝ) where
  carrier := {f | ofRealCM.comp f ∈ trigSpan}
  mul_mem' {f g} hf hg := by
    have : ofRealCM.comp (f * g) = ofRealCM.comp f * ofRealCM.comp g := by
      ext q; simp [ofRealCM]
    simp only [mem_ofPred_eq] at hf hg ⊢
    rw [this]; exact mul_mem_trigSpan hf hg
  add_mem' {f g} hf hg := by
    have : ofRealCM.comp (f + g) = ofRealCM.comp f + ofRealCM.comp g := by
      ext q; simp [ofRealCM]
    simp only [mem_ofPred_eq] at hf hg ⊢
    rw [this]; exact trigSpan.add_mem hf hg
  algebraMap_mem' r := by
    have : ofRealCM.comp (algebraMap ℝ C(Cyl, ℝ) r) = (r : ℂ) • trigMono (0, 0) := by
      ext q; simp [ofRealCM, trigMono_apply]
    simp only [mem_ofPred_eq]
    rw [this]
    exact trigSpan.smul_mem _ (Submodule.subset_span ⟨(0, 0), rfl⟩)

/-- The algebra `trigAlg` separates the points of the cylinder. -/
private theorem trigAlg_separatesPoints : trigAlg.SeparatesPoints := by
  have hre : (reCM.comp (trigMono (1, 0))) ∈ trigAlg := by
    have : ofRealCM.comp (reCM.comp (trigMono (1, 0))) =
        (1 / 2 : ℂ) • (trigMono (1, 0) + trigMono (-1, 0)) := by
      ext q
      simp only [ContinuousMap.comp_apply, reCM,
        ofRealCM, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
        ContinuousMap.add_apply, trigMono_apply, pow_zero, mul_one, fourier_neg, smul_eq_mul]
      rw [Complex.re_eq_add_conj]; ring
    change _ ∈ trigSpan
    rw [this]
    exact trigSpan.smul_mem _ (trigSpan.add_mem (Submodule.subset_span ⟨_, rfl⟩)
      (Submodule.subset_span ⟨_, rfl⟩))
  have him : (imCM.comp (trigMono (1, 0))) ∈ trigAlg := by
    have : ofRealCM.comp (imCM.comp (trigMono (1, 0))) =
        (1 / (2 * Complex.I)) • (trigMono (1, 0) - trigMono (-1, 0)) := by
      ext q
      simp only [ContinuousMap.comp_apply, imCM,
        ofRealCM, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
        ContinuousMap.sub_apply, trigMono_apply, pow_zero, mul_one, fourier_neg, smul_eq_mul]
      rw [Complex.im_eq_sub_conj]; ring
    change _ ∈ trigSpan
    rw [this]
    exact trigSpan.smul_mem _ (trigSpan.sub_mem (Submodule.subset_span ⟨_, rfl⟩)
      (Submodule.subset_span ⟨_, rfl⟩))
  have hs : (⟨fun q => (q.2 : ℝ), by fun_prop⟩ : C(Cyl, ℝ)) ∈ trigAlg := by
    have : ofRealCM.comp ⟨fun q => (q.2 : ℝ), by fun_prop⟩ = trigMono (0, 1) := by
      ext q; simp [ofRealCM, trigMono_apply]
    change _ ∈ trigSpan
    rw [this]
    exact Submodule.subset_span ⟨_, rfl⟩
  rintro ⟨x, s⟩ ⟨x', s'⟩ hne
  by_cases hx : x = x'
  · subst hx
    have hs' : (s : ℝ) ≠ s' := fun h => hne (by rw [Subtype.ext h])
    exact ⟨_, ⟨_, hs, rfl⟩, by simpa using hs'⟩
  · have h1 : fourier 1 x ≠ fourier 1 x' := by
      rw [fourier_one, fourier_one]
      intro h
      exact hx (AddCircle.injective_toCircle period_pos.ne' (Subtype.ext h))
    by_cases hre' : (fourier 1 x).re = (fourier 1 x').re
    · have him' : (fourier 1 x).im ≠ (fourier 1 x').im := fun h => h1 (Complex.ext hre' h)
      exact ⟨_, ⟨_, him, rfl⟩, by simpa [trigMono_apply, imCM] using him'⟩
    · exact ⟨_, ⟨_, hre, rfl⟩, by simpa [trigMono_apply, reCM] using hre'⟩

/-- The function `(t, s) ↦ e^{ikt} s^j` on `ℝ × ℝ`, for `i = (k, j) ∈ ℤ × ℕ`. -/
private def trig (i : ℤ × ℕ) (t s : ℝ) : ℂ := Complex.exp (i.1 * t * Complex.I) * (s : ℂ) ^ i.2

/-- On the image of `ℝ × [0, 1]`, `trigMono i` is given by `trig i`. -/
private theorem trigMono_coe (i : ℤ × ℕ) (t : ℝ) (s : Icc (0 : ℝ) 1) :
    trigMono i ((t : AddCircle period), s) = trig i t s := by
  rw [trigMono_apply, trig, fourier_coe_apply]
  congr 2
  have h : ((period : ℝ) : ℂ) = 2 * Real.pi := by simp [period]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [h]; field_simp

/-- **Trigonometric approximation on `ℝ × [0, 1]`.** A function `F` continuous on `ℝ × [0, 1]`
and `2π`-periodic in its first variable is uniformly approximated there by the real parts of
finite sums `∑ c_{k,j} e^{ikt} s^j`. -/
private theorem exists_trig_approx {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (univ ×ˢ Icc 0 1))
    (hper : ∀ s ∈ Icc (0 : ℝ) 1, Function.Periodic (fun t => F t s) period) {ε : ℝ}
    (hε : 0 < ε) : ∃ (S : Finset (ℤ × ℕ)) (c : ℤ × ℕ → ℂ), ∀ t, ∀ s ∈ Icc (0 : ℝ) 1,
      |(∑ i ∈ S, c i * trig i t s).re - F t s| < ε := by
  let G : Cyl → ℝ := fun q => (hper q.2.1 q.2.2).lift q.1
  have hq : Topology.IsQuotientMap (Prod.map (QuotientAddGroup.mk : ℝ → AddCircle period)
      (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)) :=
    (QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).isQuotientMap
  have hcomp : G ∘ Prod.map (QuotientAddGroup.mk : ℝ → AddCircle period) id =
      fun q : ℝ × Icc (0 : ℝ) 1 => F q.1 q.2 := by
    funext q; exact (hper q.2.1 q.2.2).lift_coe q.1
  have hcont : Continuous G := by
    rw [hq.continuous_iff, hcomp]
    exact hF.comp_continuous (f := fun q : ℝ × Icc (0 : ℝ) 1 => (q.1, (q.2 : ℝ))) (by fun_prop)
      fun q => ⟨mem_univ _, q.2.2⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    trigAlg trigAlg_separatesPoints G hcont ε hε
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (show ofRealCM.comp (g : C(Cyl, ℝ)) ∈ Submodule.span ℂ (range trigMono) from g.2)
  refine ⟨c.support, c, fun t s hs => ?_⟩
  have h1 := hg ((t : AddCircle period), ⟨s, hs⟩)
  have h2 := congrArg (fun f : C(Cyl, ℂ) => f ((t : AddCircle period), ⟨s, hs⟩)) hc
  simp only [Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
    trigMono_coe, smul_eq_mul, ofRealCM, ContinuousMap.comp_apply, ContinuousMap.coe_mk] at h2
  have h3 : G ((t : AddCircle period), ⟨s, hs⟩) = F t s := (hper s hs).lift_coe t
  rw [h2, Complex.ofReal_re, ← h3, ← Real.norm_eq_abs]
  exact h1

/-- `trig i t s` is `2π`-periodic in `t`. -/
private theorem trig_periodic (i : ℤ × ℕ) (t s : ℝ) : trig i (t + period) s = trig i t s := by
  simp only [trig]
  congr 1
  rw [show (i.1 : ℂ) * ((t + period : ℝ) : ℂ) * Complex.I =
      i.1 * t * Complex.I + i.1 * (2 * Real.pi * Complex.I) by push_cast [period]; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The `t`-derivative of `trig (k, j) t s` is `i k · trig (k, j) t s`. -/
private theorem hasDerivAt_trig (i : ℤ × ℕ) (t s : ℝ) :
    HasDerivAt (fun t => trig i t s) (i.1 * Complex.I * trig i t s) t := by
  have h1 : HasDerivAt (fun t : ℝ => (i.1 : ℂ) * (t : ℂ) * Complex.I) (i.1 * Complex.I) t := by
    simpa using (((hasDerivAt_id t).ofReal_comp).const_mul (i.1 : ℂ)).mul_const Complex.I
  have := h1.cexp.mul_const ((s : ℂ) ^ i.2)
  have e : (i.1 : ℂ) * Complex.I * trig i t s =
      Complex.exp (i.1 * t * Complex.I) * (i.1 * Complex.I) * (s : ℂ) ^ i.2 := by
    unfold trig; ring
  rw [e]; exact this

/-- `trig i` is jointly real-analytic on `ℝ × ℝ`. -/
private theorem contDiff_trig (i : ℤ × ℕ) : ContDiff ℝ ⊤ (fun q : ℝ × ℝ => trig i q.1 q.2) := by
  unfold trig; fun_prop

/-- **`C¹` approximation by analytic periodic functions.** A real function `f t s`, `C¹` and
`2π`-periodic in `t` for `s ∈ [0, 1]`, with `f` and `∂ₜf` continuous on `ℝ × [0, 1]`, is
approximated there within `ε` in value and `t`-derivative by a jointly analytic function `p`
on `ℝ × ℝ` that is `2π`-periodic in `t` and has `t`-derivative `p'`. -/
private theorem exists_c1_approx {f : ℝ → ℝ → ℝ}
    (hdiff : ∀ s ∈ Icc (0 : ℝ) 1, Differentiable ℝ (fun t => f t s))
    (hcont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Icc 0 1))
    (hdcont : ContinuousOn (fun p : ℝ × ℝ => deriv (fun t => f t p.2) p.1) (univ ×ˢ Icc 0 1))
    (hper : ∀ s ∈ Icc (0 : ℝ) 1, Function.Periodic (fun t => f t s) period) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ p p' : ℝ → ℝ → ℝ, ContDiff ℝ ⊤ (fun q : ℝ × ℝ => p q.1 q.2) ∧
      (∀ t s, HasDerivAt (fun t => p t s) (p' t s) t) ∧
      (∀ t s, p (t + period) s = p t s) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
        |p t s - f t s| < ε ∧ |p' t s - deriv (fun t => f t s) t| < ε := by
  classical
  have hP := period_pos
  set ε₁ := ε / (2 + 2 * period) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₁e : ε₁ * (2 + 2 * period) = ε := by rw [hε₁]; field_simp
  have hdper : ∀ s ∈ Icc (0 : ℝ) 1,
      Function.Periodic (fun t => deriv (fun t => f t s) t) period :=
    fun s hs => (hper s hs).deriv
  obtain ⟨S, c, hc⟩ := exists_trig_approx hdcont hdper hε₁0
  set S₀ := S.filter (fun i => i.1 ≠ 0)
  set S₁ := S.filter (fun i => ¬ i.1 ≠ 0)
  set W : ℝ → ℝ → ℂ := fun t s => ∑ i ∈ S₀, c i / (i.1 * Complex.I) * trig i t s with hWdef
  set W' : ℝ → ℝ → ℂ := fun t s => ∑ i ∈ S₀, c i * trig i t s with hW'def
  set μ : ℝ → ℂ := fun s => ∑ i ∈ S₁, c i * trig i 0 s with hμdef
  have hQ : ∀ t s, ∑ i ∈ S, c i * trig i t s = W' t s + μ s := by
    intro t s
    rw [← Finset.sum_filter_add_sum_filter_not S (fun i => i.1 ≠ 0)]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have : i.1 = 0 := by simpa using (Finset.mem_filter.mp hi).2
    simp [trig, this]
  have hW : ∀ t s, HasDerivAt (fun t => W t s) (W' t s) t := by
    intro t s
    refine HasDerivAt.fun_sum fun i hi => ?_
    have hk : (i.1 : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (Finset.mem_filter.mp hi).2) Complex.I_ne_zero
    have hk' : (i.1 : ℂ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.mp hi).2
    have := (hasDerivAt_trig i t s).const_mul (c i / (i.1 * Complex.I))
    convert this using 1
    field_simp
  have hWper : ∀ t s, W (t + period) s = W t s := by
    intro t s; simp only [hWdef, trig_periodic]
  have hw : ∀ t s, HasDerivAt (fun t => (W t s).re) (W' t s).re t := fun t s => by
    simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hW t s)
  have hwan : ContDiff ℝ ⊤ (fun q : ℝ × ℝ => (W q.1 q.2).re) :=
    Complex.reCLM.contDiff.comp (ContDiff.sum fun i _ => contDiff_const.mul (contDiff_trig i))
  have hμ : ∀ s ∈ Icc (0 : ℝ) 1, |(μ s).re| < ε₁ := by
    intro s hs
    have hf := hdiff s hs
    have e1 : W period s = W 0 s := by simpa using hWper 0 s
    have e2 : f period s = f 0 s := by simpa using hper s hs 0
    obtain ⟨t₀, -, h0⟩ := exists_hasDerivAt_eq_zero
      (f := fun t => (W t s).re - f t s) (f' := fun t => (W' t s).re - deriv (fun t => f t s) t)
      hP (fun x _ => ((hw x s).sub (hf x).hasDerivAt).continuousAt.continuousWithinAt)
      (by simp only [e1, e2]) (fun x _ => (hw x s).sub (hf x).hasDerivAt)
    have h1 := hc t₀ s hs
    rw [hQ, Complex.add_re] at h1
    have h2 : (W' t₀ s).re + (μ s).re - deriv (fun t => f t s) t₀ = (μ s).re := by
      linarith
    rwa [h2] at h1
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, |(W' t s).re - deriv (fun t => f t s) t| < 2 * ε₁ := by
    intro s hs t
    have h1 := abs_lt.mp (hc t s hs)
    rw [hQ, Complex.add_re] at h1
    have h2 := abs_lt.mp (hμ s hs)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hg : ContinuousOn (fun s => f 0 s - (W 0 s).re) (Icc 0 1) := by
    have h1 : ContinuousOn (fun s => f 0 s) (Icc 0 1) :=
      hcont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun s hs => ⟨mem_univ _, hs⟩)
    exact h1.sub (hwan.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  obtain ⟨a, ha⟩ := exists_polynomial_near_of_continuousOn 0 1 _ hg ε₁ hε₁0
  have hpoly : ContDiff ℝ ⊤ (fun x : ℝ => a.eval x) := by
    convert Polynomial.contDiff_aeval (𝕜 := ℝ) a ⊤ using 2 with x
    rw [Polynomial.coe_aeval_eq_eval]
  refine ⟨fun t s => a.eval s + (W t s).re, fun t s => (W' t s).re,
    (hpoly.comp contDiff_snd).add hwan, fun t s => (hw t s).const_add _,
    fun t s => by simp only [hWper], fun s hs t => ⟨?_, (hd s hs t).trans (by nlinarith)⟩⟩
  -- the value estimate
  set ψ : ℝ → ℝ := fun t => a.eval s + (W t s).re - f t s with hψ
  have hψd : ∀ x, HasDerivAt ψ ((W' x s).re - deriv (fun t => f t s) x) x := fun x =>
    ((hw x s).const_add _).sub ((hdiff s hs) x).hasDerivAt
  have hψper : Function.Periodic ψ period := fun x => by
    simp only [hψ, hWper]; rw [show f (x + period) s = f x s from hper s hs x]
  obtain ⟨y, hy, hyt⟩ := hψper.exists_mem_Ico₀ hP t
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ψ) (s := univ)
    (fun x _ => (hψd x).hasDerivWithinAt) (fun x _ => (hd s hs x).le) convex_univ
    (mem_univ 0) (mem_univ y)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hy.1] at hmv
  have h0 : |ψ 0| < ε₁ := by
    have := ha s hs
    simp only [hψ]
    rwa [show a.eval s + (W 0 s).re - f 0 s = a.eval s - (f 0 s - (W 0 s).re) by ring]
  change |ψ t| < ε
  rw [hyt]
  have h3 := abs_sub_abs_le_abs_sub (ψ y) (ψ 0)
  nlinarith [hy.2]

/-- **`C¹` approximation of a `C¹` isotopy.** A `C¹` isotopy of closed curves `H` is
approximated on `ℝ × [0, 1]` within `ε` in value and `t`-derivative by a jointly analytic map
`P` on `ℝ × ℝ`, `2π`-periodic in `t`, with `t`-derivative `P'`. -/
private theorem exists_c1_approx_isotopy {H : ℝ → ℝ → Space} (hH : IsC1KnotIsotopy H) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ P P' : ℝ → ℝ → Space, ContDiff ℝ ⊤ (fun q : ℝ × ℝ => P q.1 q.2) ∧
      (∀ t s, HasDerivAt (fun t => P t s) (P' t s) t) ∧
      (∀ t s, P (t + period) s = P t s) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
        ‖P t s - H t s‖ < ε ∧ ‖P' t s - deriv (fun t => H t s) t‖ < ε := by
  have hcoord : ∀ i : Fin 3, ∃ p p' : ℝ → ℝ → ℝ, ContDiff ℝ ⊤ (fun q : ℝ × ℝ => p q.1 q.2) ∧
      (∀ t s, HasDerivAt (fun t => p t s) (p' t s) t) ∧
      (∀ t s, p (t + period) s = p t s) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
        |p t s - H t s i| < ε / 3 ∧ |p' t s - deriv (fun t => H t s) t i| < ε / 3 := by
    intro i
    have hderiv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
        deriv (fun t => H t s i) t = deriv (fun t => H t s) t i := by
      intro s hs t
      have hd := ((hH.contDiff s hs).differentiable one_ne_zero t).hasDerivAt
      exact ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd).deriv
    obtain ⟨p, p', h1, h2, h3, h4⟩ := exists_c1_approx (f := fun t s => H t s i)
      (fun s hs => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).differentiable.comp
        ((hH.contDiff s hs).differentiable one_ne_zero))
      ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp_continuousOn hH.continuousOn)
      (((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp_continuousOn
        hH.continuousOn_deriv).congr fun q hq => hderiv q.2 hq.2 q.1)
      (fun s hs t => by
        change H (t + period) s i = H t s i
        rw [show H (t + period) s = H t s from hH.periodic s hs t])
      (ε := ε / 3) (by positivity)
    exact ⟨p, p', h1, h2, h3, fun s hs t => by rw [← hderiv s hs t]; exact h4 s hs t⟩
  choose p p' hp1 hp2 hp3 hp4 using hcoord
  have hdec : ∀ v : Space, ∑ i, v i • EuclideanSpace.single i (1 : ℝ) = v := fun v => by
    simpa using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  have hbound : ∀ (u : Fin 3 → ℝ) (v : Space), (∀ i, |u i - v i| < ε / 3) →
      ‖∑ i, u i • EuclideanSpace.single i (1 : ℝ) - v‖ < ε := by
    intro u v huv
    calc ‖∑ i, u i • EuclideanSpace.single i (1 : ℝ) - v‖
        = ‖∑ i, (u i - v i) • EuclideanSpace.single i (1 : ℝ)‖ := by
          simp only [sub_smul, Finset.sum_sub_distrib, hdec]
      _ ≤ ∑ i, ‖(u i - v i) • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
      _ = ∑ i, |u i - v i| := by simp [norm_smul]
      _ < ∑ _i : Fin 3, ε / 3 :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => huv i
      _ = ε := by simp; ring
  refine ⟨fun t s => ∑ i, p i t s • EuclideanSpace.single i (1 : ℝ),
    fun t s => ∑ i, p' i t s • EuclideanSpace.single i (1 : ℝ),
    ContDiff.sum fun i _ => (hp1 i).smul contDiff_const,
    fun t s => HasDerivAt.fun_sum fun i _ => (hp2 i t s).smul_const _,
    fun t s => by simp only [hp3], fun s hs t =>
      ⟨hbound _ _ fun i => (hp4 i s hs t).1, hbound _ _ fun i => (hp4 i s hs t).2⟩⟩

/-- The standard circle is real-analytic. -/
private theorem contDiff_standardCircle : ContDiff ℝ ⊤ standardCircle := by
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · simpa [standardCircle] using Real.contDiff_cos
  · simpa [standardCircle] using Real.contDiff_sin
  · simpa [standardCircle] using contDiff_const

/-- The standard circle is `2π`-periodic. -/
private theorem standardCircle_periodic : Function.Periodic standardCircle period := fun t => by
  simp [standardCircle, period]

end Analytic

open Analytic


/-- **From an isotopy of class $C^1$ to an analytic isotopy.** A smooth knot that is isotopic to
the standard circle $t \mapsto (\cos t, \sin t, 0)$ through closed curves of class $C^1$ is
unknotted: it is joined to the standard circle by a real-analytic isotopy through smooth knots. -/
theorem isUnknotted_of_c1Isotopic {r : ℝ → Space} (hr : IsSmoothKnot r)
    (h : C1Isotopic r standardCircle) : IsUnknotted r := by
  obtain ⟨H, hH, h0, h1⟩ := h
  obtain ⟨δ, hδ, hstab⟩ := hH.exists_stable
  obtain ⟨P, P', hPan, hPd, hPper, hPc⟩ := exists_c1_approx_isotopy hH (ε := δ / 2) (by positivity)
  have hcirc := contDiff_standardCircle
  have hrd : Differentiable ℝ r := hr.smooth.differentiable (by simp)
  have hcd : Differentiable ℝ standardCircle := hcirc.differentiable (by simp)
  set R : ℝ → ℝ → Space := fun t s =>
    P t s + (1 - s) • (r t - P t 0) + s • (standardCircle t - P t 1) with hR
  have hRan : ContDiff ℝ ⊤ (fun q : ℝ × ℝ => R q.1 q.2) := by
    have hP0 : ContDiff ℝ ⊤ (fun q : ℝ × ℝ => P q.1 0) :=
      hPan.comp (contDiff_fst.prodMk contDiff_const)
    have hP1 : ContDiff ℝ ⊤ (fun q : ℝ × ℝ => P q.1 1) :=
      hPan.comp (contDiff_fst.prodMk contDiff_const)
    exact (hPan.add ((contDiff_const.sub contDiff_snd).smul
      ((hr.smooth.comp contDiff_fst).sub hP0))).add
      (contDiff_snd.smul ((hcirc.comp contDiff_fst).sub hP1))
  have hRd : ∀ t s, HasDerivAt (fun t => R t s) (P' t s + (1 - s) • (deriv r t - P' t 0) +
      s • (deriv standardCircle t - P' t 1)) t := fun t s =>
    ((hPd t s).add (((hrd t).hasDerivAt.sub (hPd t 0)).const_smul (1 - s))).add
      (((hcd t).hasDerivAt.sub (hPd t 1)).const_smul s)
  have hH0 : (fun t => H t 0) = r := funext h0
  have hH1 : (fun t => H t 1) = standardCircle := funext h1
  have hRper : ∀ s, Function.Periodic (fun t => R t s) period := fun s t => by
    simp only [hR, hPper, hr.periodic t, standardCircle_periodic t]
  have hsum : ∀ (a b c : Space) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ‖a‖ < δ / 2 → ‖b‖ < δ / 2 →
      ‖c‖ < δ / 2 → ‖a - (1 - s) • b - s • c‖ < δ := by
    intro a b c s hs ha hb hc
    have hs0 : 0 ≤ 1 - s := by linarith [hs.2]
    have e1 := norm_sub_le (a - (1 - s) • b) (s • c)
    have e2 := norm_sub_le a ((1 - s) • b)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0] at e2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1] at e1
    have e3 := mul_le_mul_of_nonneg_left hb.le hs0
    have e4 := mul_le_mul_of_nonneg_left hc.le hs.1
    nlinarith
  have hclose : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, ‖R t s - H t s‖ < δ ∧
      ‖deriv (fun t => R t s) t - deriv (fun t => H t s) t‖ < δ := by
    intro s hs t
    obtain ⟨a1, a2⟩ := hPc s hs t
    obtain ⟨b1, b2⟩ := hPc 0 ⟨le_rfl, zero_le_one⟩ t
    obtain ⟨c1, c2⟩ := hPc 1 ⟨zero_le_one, le_rfl⟩ t
    rw [hH0] at b2
    rw [hH1] at c2
    rw [h0] at b1
    rw [h1] at c1
    constructor
    · have e : R t s - H t s = (P t s - H t s) - (1 - s) • (P t 0 - r t) -
          s • (P t 1 - standardCircle t) := by
        simp only [hR, smul_sub]; abel
      rw [e]; exact hsum _ _ _ s hs a1 b1 c1
    · rw [(hRd t s).deriv]
      have e : P' t s + (1 - s) • (deriv r t - P' t 0) + s • (deriv standardCircle t - P' t 1) -
          deriv (fun t => H t s) t = (P' t s - deriv (fun t => H t s) t) -
          (1 - s) • (P' t 0 - deriv r t) - s • (P' t 1 - deriv standardCircle t) := by
        simp only [smul_sub]; abel
      rw [e]; exact hsum _ _ _ s hs a2 b2 c2
  refine ⟨R, hRan, fun t => by simp [hR], fun t => by simp [hR], fun s hs => ?_⟩
  have hsm : ContDiff ℝ ⊤ (fun t => R t s) := hRan.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨hreg, hinj⟩ := hstab (fun t s => R t s)
    (fun s _ => (hRan.comp (contDiff_id.prodMk contDiff_const)).of_le le_top)
    (fun s _ => hRper s) (fun s hs t => (hclose s hs t).1) (fun s hs t => (hclose s hs t).2) s hs
  exact ⟨hsm, hRper s, hinj, hreg⟩

end MathlibExt.Geometry.FaryMilnor
