/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Convexity and averaged comparisons for the renewal Floquet eigenvalue

The convexity bound assumes a positive period, a positive number of phases, nonnegative periodic
rates, and nonempty, bounded-below sets of admissible levels. Both time-average comparisons also
require rates integrable over one period; only the arithmetic comparison requires time-independent
birth rates.

## References

- [J. Clairambault, S. Gaubert and T. Lepoutre, *Circadian rhythm and cell population growth*
  (§§3.2–3.3, Theorem 1, and Appendix A)][clairambault2010circadian]
-/

namespace WantedExt.Biology.FloquetEigenvalueConvexityWanted

@[expose] public section

open MeasureTheory

/-- Death and renewal rates; the birth indices are source phase, then target phase. -/
structure Coefficients (I : ℕ) where
  death : Fin I → ℝ → ℝ → ℝ
  birth : Fin I → Fin I → ℝ → ℝ → ℝ

/-- Nonnegative rates, periodic in time, with all age conditions restricted to `[0, ∞)`. -/
def IsPeriodicNonnegative {I : ℕ} (T : ℝ) (c : Coefficients I) : Prop :=
  (∀ i x, 0 ≤ x →
    (∀ t, 0 ≤ c.death i t x) ∧ Function.Periodic (fun t => c.death i t x) T) ∧
  (∀ j i x, 0 ≤ x →
    (∀ t, 0 ≤ c.birth j i t x) ∧ Function.Periodic (fun t => c.birth j i t x) T)

/-- `φ` is a positive periodic classical adjoint sub-eigenfunction at level `μ`: for each phase
`i`, `(t, x) ↦ φ i t x` is continuously differentiable on `ℝ × [0, ∞)` and `T`-periodic in
`t` at each age `x ≥ 0`, and for all `t` and `x ≥ 0` it is positive, differentiable in `t`,
differentiable in `x` within `[0, ∞)`, and satisfies
`-∂ₜ φ i t x - ∂ₓ φ i t x + (c.death i t x + μ) * φ i t x ≥ ∑ j, c.birth i j t x * φ j t 0`,
the age derivative taken within `[0, ∞)`. -/
def IsAdjointSubeigenfunction {I : ℕ} (T : ℝ) (c : Coefficients I) (μ : ℝ)
    (φ : Fin I → ℝ → ℝ → ℝ) : Prop :=
  (∀ i, ContDiffOn ℝ 1 (fun p : ℝ × ℝ => φ i p.1 p.2)
    (Set.univ ×ˢ Set.Ici 0)) ∧
  (∀ i x, 0 ≤ x → Function.Periodic (fun t => φ i t x) T) ∧
  ∀ i t x, 0 ≤ x →
    0 < φ i t x ∧
    DifferentiableAt ℝ (fun s => φ i s x) t ∧
    DifferentiableWithinAt ℝ (φ i t) (Set.Ici 0) x ∧
    -deriv (fun s => φ i s x) t - derivWithin (φ i t) (Set.Ici 0) x +
      (c.death i t x + μ) * φ i t x ≥
        ∑ j : Fin I, c.birth i j t x * φ j t 0

/-- The levels `μ` for which `IsAdjointSubeigenfunction T c μ φ` holds for some `φ`:
the admissible levels of the periodic Collatz–Wielandt characterization. -/
def floquetLevels {I : ℕ} (T : ℝ) (c : Coefficients I) : Set ℝ :=
  {μ | ∃ φ, IsAdjointSubeigenfunction T c μ φ}

/-- The level set has a finite real infimum, rather than an empty or unbounded-below value. -/
def FiniteFloquetValue {I : ℕ} (T : ℝ) (c : Coefficients I) : Prop :=
  (floquetLevels T c).Nonempty ∧ BddBelow (floquetLevels T c)

/-- The Floquet value: the infimum `sInf (floquetLevels T c)` of the admissible levels, with no
periodic eigenelements assumed. Lean's `sInf` is `0` when the level set is empty or unbounded
below, so this is a finite growth value only under `FiniteFloquetValue T c`. -/
noncomputable def floquetEigenvalue {I : ℕ} (T : ℝ) (c : Coefficients I) : ℝ :=
  sInf (floquetLevels T c)

/-- Stationary adjoint levels of an autonomous system, with the rates read at time zero: the
`μ` for which some `ψ`, each `ψ i` continuously differentiable on `[0, ∞)`, is positive and
differentiable within `[0, ∞)` at every `x ≥ 0` and satisfies
`-∂ₓ ψ i x + (c.death i 0 x + μ) * ψ i x ≥ ∑ j, c.birth i j 0 x * ψ j 0`,
the derivative taken within `[0, ∞)`. -/
def perronLevels {I : ℕ} (c : Coefficients I) : Set ℝ :=
  {μ | ∃ ψ : Fin I → ℝ → ℝ,
    (∀ i, ContDiffOn ℝ 1 (ψ i) (Set.Ici 0)) ∧
    ∀ i x, 0 ≤ x →
      0 < ψ i x ∧ DifferentiableWithinAt ℝ (ψ i) (Set.Ici 0) x ∧
      -derivWithin (ψ i) (Set.Ici 0) x + (c.death i 0 x + μ) * ψ i x ≥
        ∑ j : Fin I, c.birth i j 0 x * ψ j 0}

/-- The stationary level set `perronLevels c` is nonempty and bounded below, so its infimum
is a finite real number. -/
def FinitePerronValue {I : ℕ} (c : Coefficients I) : Prop :=
  (perronLevels c).Nonempty ∧ BddBelow (perronLevels c)

/-- The Perron value of an autonomous renewal system: the infimum `sInf (perronLevels c)`.
Lean's `sInf` is `0` when the level set is empty or unbounded below, so this is a finite growth
value only under `FinitePerronValue c`. -/
noncomputable def perronEigenvalue {I : ℕ} (c : Coefficients I) : ℝ :=
  sInf (perronLevels c)

/-- Arithmetic interpolation of deaths and geometric interpolation of births.
`Real.rpow` gives `0 ^ 0 = 1`, so the endpoints recover the original nonnegative rates. -/
noncomputable def interpolate {I : ℕ} (θ : ℝ) (c₁ c₂ : Coefficients I) : Coefficients I where
  death i t x := θ * c₁.death i t x + (1 - θ) * c₂.death i t x
  birth j i t x := Real.rpow (c₁.birth j i t x) θ *
    Real.rpow (c₂.birth j i t x) (1 - θ)

/-- Arithmetic time mean over one period. -/
noncomputable def arithmeticMean (T : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ t in Set.Icc 0 T, f t) / T

/-- Geometric time mean with the extended-log convention: zero when `f` vanishes on a set of
positive measure in `[0, T]`, or when the negative logarithm has divergent integral. For
nonnegative integrable rates the positive logarithm is integrable, so the remaining branch is
exactly `exp(mean log)`. -/
noncomputable def geometricMean (T : ℝ) (f : ℝ → ℝ) : ℝ := by
  classical
  exact if (∀ᵐ t ∂volume.restrict (Set.Icc 0 T), 0 < f t) ∧
      IntegrableOn (fun t => Real.log (f t)) (Set.Icc 0 T) then
    Real.exp (arithmeticMean T (fun t => Real.log (f t)))
  else 0

/-- Integrability of the coefficients over a period, separately at each nonnegative age. -/
def TimeIntegrable {I : ℕ} (T : ℝ) (c : Coefficients I) : Prop :=
  (∀ i x, 0 ≤ x → IntegrableOn (fun t => c.death i t x) (Set.Icc 0 T)) ∧
  (∀ j i x, 0 ≤ x → IntegrableOn (fun t => c.birth j i t x) (Set.Icc 0 T))

/-- Autonomous coefficients with arithmetic mean deaths and geometric mean births. -/
noncomputable def geometricTimeAverage {I : ℕ} (T : ℝ) (c : Coefficients I) :
    Coefficients I where
  death i _ x := arithmeticMean T (fun t => c.death i t x)
  birth j i _ x := geometricMean T (fun t => c.birth j i t x)

/-- Autonomous coefficients with arithmetic means for both kinds of rate. -/
noncomputable def arithmeticTimeAverage {I : ℕ} (T : ℝ) (c : Coefficients I) :
    Coefficients I where
  death i _ x := arithmeticMean T (fun t => c.death i t x)
  birth j i _ x := arithmeticMean T (fun t => c.birth j i t x)

end

open MeasureTheory Set Filter
open scoped Topology

private abbrev strip := (univ : Set ℝ) ×ˢ Ici (0 : ℝ)

private lemma timeSlice {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 1 u.uncurry strip)
    {x : ℝ} (hx : 0 ≤ x) : ContDiff ℝ 1 (fun t => u t x) :=
  contDiffOn_univ.mp <| hu.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun _ _ => ⟨trivial, hx⟩)

private lemma ageSlice {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 1 u.uncurry strip) (t : ℝ) :
    ContDiffOn ℝ 1 (u t) (Ici 0) :=
  hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx => ⟨trivial, hx⟩)

-- In logarithmic coordinates the transport terms are linear.
private structure LogAdjoint {I : ℕ} (T : ℝ) (c : Coefficients I) (μ : ℝ)
    (u : Fin I → ℝ → ℝ → ℝ) : Prop where
  smooth : ∀ i, ContDiffOn ℝ 1 (u i).uncurry strip
  periodic : ∀ i x, 0 ≤ x → Function.Periodic (fun t => u i t x) T
  bound : ∀ i t x, 0 ≤ x →
    ∑ j, c.birth i j t x * Real.exp (u j t 0 - u i t x) ≤
      -deriv (fun s => u i s x) t - derivWithin (u i t) (Ici 0) x + (c.death i t x + μ)

private lemma logAdjoint_of_level {I : ℕ} {T μ : ℝ} {c : Coefficients I}
    (h : μ ∈ floquetLevels T c) : ∃ u, LogAdjoint T c μ u := by
  obtain ⟨φ, hs, hp, hd⟩ := h
  refine ⟨fun i t x => Real.log (φ i t x), fun i => (hs i).log ?_, ?_, ?_⟩
  · exact fun p hp => (hd i p.1 p.2 hp.2).1.ne'
  · exact fun i x hx t => congrArg Real.log (hp i x hx t)
  · intro i t x hx
    obtain ⟨hpos, ht, ha, hb⟩ := hd i t x hx
    simp only [Real.exp_sub, Real.exp_log (hd _ t 0 le_rfl).1, Real.exp_log hpos,
      (ht.hasDerivAt.log hpos.ne').deriv,
      (ha.hasDerivWithinAt.log hpos.ne').derivWithin (uniqueDiffOn_Ici 0 x hx), ← mul_div_assoc,
      ← Finset.sum_div]
    apply (div_le_iff₀ hpos).mpr
    convert hb using 1
    field_simp

private lemma level_of_logAdjoint {I : ℕ} {T μ : ℝ} {c : Coefficients I}
    {u : Fin I → ℝ → ℝ → ℝ} (h : LogAdjoint T c μ u) : μ ∈ floquetLevels T c := by
  refine ⟨fun i t x => Real.exp (u i t x), fun i => (h.smooth i).exp,
    fun i x hx t => congrArg Real.exp (h.periodic i x hx t), ?_⟩
  intro i t x hx
  have ht := ((timeSlice (h.smooth i) hx).differentiable one_ne_zero t).hasDerivAt.exp
  have ha := ((ageSlice (h.smooth i) t).differentiableOn_one x hx).hasDerivWithinAt.exp
  refine ⟨Real.exp_pos _, ht.differentiableAt, ha.differentiableWithinAt, ?_⟩
  have hb := h.bound i t x hx
  simp only [Real.exp_sub, ← mul_div_assoc, ← Finset.sum_div] at hb
  rw [ht.deriv, ha.derivWithin (uniqueDiffOn_Ici 0 x hx)]
  linarith only [(div_le_iff₀ (Real.exp_pos _)).mp hb]

private lemma weighted_birth_le {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : θ ∈ Icc 0 1)
    (v w : ℝ) :
    a ^ θ * b ^ (1 - θ) * Real.exp (θ * v + (1 - θ) * w) ≤
      θ * (a * Real.exp v) + (1 - θ) * (b * Real.exp w) := by
  have h := Real.geom_mean_le_arith_mean2_weighted hθ.1 (sub_nonneg.mpr hθ.2)
    (mul_nonneg ha (Real.exp_pos v).le) (mul_nonneg hb (Real.exp_pos w).le) (by ring)
  rw [Real.mul_rpow ha (Real.exp_pos v).le, Real.mul_rpow hb (Real.exp_pos w).le,
    ← Real.exp_mul, ← Real.exp_mul] at h
  rw [Real.exp_add, mul_comm θ v, mul_comm (1 - θ) w]
  linarith only [h]

private lemma interpolate_level {I : ℕ} {T μ ν θ : ℝ} {a b : Coefficients I}
    (ha : IsPeriodicNonnegative T a) (hb : IsPeriodicNonnegative T b) (hθ : θ ∈ Icc 0 1)
    (hμ : μ ∈ floquetLevels T a) (hν : ν ∈ floquetLevels T b) :
    θ * μ + (1 - θ) * ν ∈ floquetLevels T (interpolate θ a b) := by
  obtain ⟨u, hu⟩ := logAdjoint_of_level hμ
  obtain ⟨v, hv⟩ := logAdjoint_of_level hν
  apply level_of_logAdjoint (u := fun i t x => θ * u i t x + (1 - θ) * v i t x)
  refine ⟨fun i => (contDiffOn_const.mul (hu.smooth i)).add (contDiffOn_const.mul (hv.smooth i)),
    fun i x hx t => ?_, ?_⟩
  · exact congrArg₂ (fun p q : ℝ => θ * p + (1 - θ) * q) (hu.periodic i x hx t)
      (hv.periodic i x hx t)
  intro i t x hx
  have dt (w : Fin I → ℝ → ℝ → ℝ) (hw : ContDiffOn ℝ 1 (w i).uncurry strip) :=
    ((timeSlice hw hx).differentiable one_ne_zero t).hasDerivAt
  have dx (w : Fin I → ℝ → ℝ → ℝ) (hw : ContDiffOn ℝ 1 (w i).uncurry strip) :=
    ((ageSlice hw t).differentiableOn_one x hx).hasDerivWithinAt
  have ht := (((dt u (hu.smooth i)).const_mul θ).add ((dt v (hv.smooth i)).const_mul (1 - θ))).deriv
  have hx' := (((dx u (hu.smooth i)).const_mul θ).add
    ((dx v (hv.smooth i)).const_mul (1 - θ))).derivWithin (uniqueDiffOn_Ici 0 x hx)
  simp only [Pi.add_def] at ht hx'
  rw [ht, hx']
  refine (Finset.sum_le_sum (g := fun j => θ * (a.birth i j t x * Real.exp (u j t 0 - u i t x)) +
    (1 - θ) * (b.birth i j t x * Real.exp (v j t 0 - v i t x))) (fun j _ => ?_)).trans ?_
  · change a.birth i j t x ^ θ * b.birth i j t x ^ (1 - θ) * Real.exp _ ≤ _
    rw [show θ * u j t 0 + (1 - θ) * v j t 0 - (θ * u i t x + (1 - θ) * v i t x) =
      θ * (u j t 0 - u i t x) + (1 - θ) * (v j t 0 - v i t x) by ring]
    exact weighted_birth_le ((ha.2 i j x hx).1 t) ((hb.2 i j x hx).1 t) hθ _ _
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    dsimp only [interpolate]
    linarith only [mul_le_mul_of_nonneg_left (hu.bound i t x hx) hθ.1,
      mul_le_mul_of_nonneg_left (hv.bound i t x hx) (sub_nonneg.mpr hθ.2)]

private lemma convex_value {I : ℕ} {T θ : ℝ} {a b : Coefficients I}
    (ha : IsPeriodicNonnegative T a) (hb : IsPeriodicNonnegative T b) (hθ : θ ∈ Icc 0 1)
    (fa : FiniteFloquetValue T a) (fb : FiniteFloquetValue T b)
    (fc : FiniteFloquetValue T (interpolate θ a b)) :
    floquetEigenvalue T (interpolate θ a b) ≤ θ * floquetEigenvalue T a +
      (1 - θ) * floquetEigenvalue T b := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨μ, hμ, hμlt⟩ := exists_lt_of_csInf_lt fa.1 (lt_add_of_pos_right _ hε)
  obtain ⟨ν, hν, hνlt⟩ := exists_lt_of_csInf_lt fb.1 (lt_add_of_pos_right _ hε)
  exact (csInf_le fc.2 (interpolate_level ha hb hθ hμ hν)).trans (by
    unfold floquetEigenvalue
    linarith only [mul_le_mul_of_nonneg_left hμlt.le hθ.1,
      mul_le_mul_of_nonneg_left hνlt.le (sub_nonneg.mpr hθ.2)])

-- The joint age derivative stays continuous up to the boundary of the strip.
private lemma continuousOn_ageDeriv {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 1 u.uncurry strip) :
    ContinuousOn (Function.uncurry (fun t => derivWithin (u t) (Ici 0))) strip := by
  have hd := hu.continuousOn_fderivWithin (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)) le_rfl
  apply (hd.clm_apply (g := fun _ => ((0, 1) : ℝ × ℝ)) continuousOn_const).congr
  rintro ⟨t, x⟩ hx
  exact ((hu.differentiableOn_one (t, x) hx).hasFDerivWithinAt.comp_hasDerivWithinAt x
    ((hasDerivWithinAt_const x (Ici 0) t).prodMk (hasDerivWithinAt_id x (Ici 0)))
    (fun _ hy => ⟨trivial, hy⟩)).derivWithin (uniqueDiffOn_Ici 0 x hx.2)

private lemma continuousOn_ageMean {u : ℝ → ℝ → ℝ} (hu : ContinuousOn u.uncurry strip) (T : ℝ) :
    ContinuousOn (fun x => arithmeticMean T (fun t => u t x)) (Ici 0) := by
  have he : Continuous (Function.uncurry (fun x t : ℝ => u t (max x 0))) :=
    hu.comp_continuous (f := fun p : ℝ × ℝ => (p.2, max p.1 0)) (by fun_prop)
      (fun _ => ⟨trivial, le_max_right _ _⟩)
  have hc := (continuous_parametric_integral_of_continuous (μ := volume) he
    (isCompact_Icc (a := 0) (b := T))).div_const T
  exact hc.continuousOn.congr (fun x hx => by simp [arithmeticMean, max_eq_left hx])

private lemma ageMean_hasDerivAt {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 1 u.uncurry strip)
    (T : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x => arithmeticMean T (fun t => u t x))
      (arithmeticMean T (fun t => derivWithin (u t) (Ici 0) x)) x := by
  have hs : ContDiffOn ℝ 1 (Function.uncurry (fun x t => u t x)) (Ioi 0 ×ˢ Icc 0 T) :=
    hu.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun _ hp => ⟨trivial, hp.1.le⟩)
  have hi := (hasFDerivAt_integral_of_contDiffOn (μ := volume) (Ioi_mem_nhds hx) isCompact_Icc
    isCompact_Icc.measure_ne_top (Subset.rfl) hs).hasDerivAt
  have hc := (hs.fderiv_left (n := 0) isOpen_Ioi).continuousOn
  have hcx : ContinuousOn (fun t => fderiv ℝ (u t) x) (Icc 0 T) :=
    hc.comp (f := fun t => (x, t)) (by fun_prop) (fun _ ht => ⟨hx, ht⟩)
  rw [ContinuousLinearMap.integral_apply (hcx.integrableOn_compact isCompact_Icc)] at hi
  simpa only [arithmeticMean, derivWithin_of_mem_nhds (Ici_mem_nhds hx), deriv] using hi.div_const T

-- Differentiate on the open half-line, then take the right limit at age zero.
private lemma ageMean_hasDerivWithinAt {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 1 u.uncurry strip)
    (T : ℝ) {x : ℝ} (hx : 0 ≤ x) : HasDerivWithinAt (fun x => arithmeticMean T (fun t => u t x))
      (arithmeticMean T (fun t => derivWithin (u t) (Ici 0) x)) (Ici 0) x := by
  rcases hx.eq_or_lt with rfl | h
  · apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
    · exact fun y hy => (ageMean_hasDerivAt hu T hy).differentiableAt.differentiableWithinAt
    · exact (continuousOn_ageMean hu.continuousOn T 0 le_rfl).mono Ioi_subset_Ici_self
    · exact self_mem_nhdsWithin
    · apply Filter.Tendsto.congr' _ ((continuousOn_ageMean (continuousOn_ageDeriv hu) T 0
        le_rfl).mono Ioi_subset_Ici_self)
      filter_upwards [self_mem_nhdsWithin] with y hy using (ageMean_hasDerivAt hu T hy).deriv.symm
  · exact (ageMean_hasDerivAt hu T h).hasDerivWithinAt

private lemma smooth_ageMean {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 1 u.uncurry strip) (T : ℝ) :
    ContDiffOn ℝ 1 (fun x => arithmeticMean T (fun t => u t x)) (Ici 0) := by
  apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mpr
  refine ⟨fun x hx => (ageMean_hasDerivWithinAt hu T hx).differentiableWithinAt, ?_⟩
  apply (continuousOn_ageMean (continuousOn_ageDeriv hu) T).congr
  exact fun x hx => (ageMean_hasDerivWithinAt hu T hx).derivWithin (uniqueDiffOn_Ici 0 x hx)

private lemma mean_add {T : ℝ} {f g : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 T))
    (hg : IntegrableOn g (Icc 0 T)) : arithmeticMean T (fun t => f t + g t) =
      arithmeticMean T f + arithmeticMean T g := by
  simp only [arithmeticMean, integral_add hf hg, add_div]

private lemma mean_sub {T : ℝ} {f g : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 T))
    (hg : IntegrableOn g (Icc 0 T)) : arithmeticMean T (fun t => f t - g t) =
      arithmeticMean T f - arithmeticMean T g := by
  simp only [arithmeticMean, integral_sub hf hg, sub_div]

private lemma mean_const {T : ℝ} (hT : 0 < T) (a : ℝ) : arithmeticMean T (fun _ => a) = a := by
  simp [arithmeticMean, Real.volume_real_Icc_of_le hT.le, hT.ne']

private lemma mean_timeDeriv {T : ℝ} {f : ℝ → ℝ} (hT : 0 < T) (hf : ContDiff ℝ 1 f)
    (hp : Function.Periodic f T) : arithmeticMean T (deriv f) = 0 := by
  rw [arithmeticMean, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_deriv_of_contDiffOn_Icc hf.contDiffOn hT.le]
  simp [hp.eq]

private lemma mean_exp_le {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} (hg : IntegrableOn g (Icc 0 T))
    (he : IntegrableOn (Real.exp ∘ g) (Icc 0 T)) :
    Real.exp (arithmeticMean T g) ≤ arithmeticMean T (Real.exp ∘ g) := by
  have hm : volume (Icc 0 T) ≠ 0 := by simp [Real.volume_Icc, hT]
  have hj := convexOn_exp.map_set_average_le Real.continuous_exp.continuousOn isClosed_univ hm
    isCompact_Icc.measure_ne_top (f := g) (ae_of_all _ (fun _ => trivial)) hg he
  simpa only [setAverage_eq, Real.volume_real_Icc_of_le hT.le, sub_zero, smul_eq_mul,
    arithmeticMean, div_eq_inv_mul, Function.comp_def] using hj

-- Jensen applies to log(birth) plus the difference of the two log adjoints. A zero
-- geometric birth contributes nothing, including when the logarithm is not integrable.
private lemma geometricMean_mul_exp_le {T : ℝ} (hT : 0 < T) {b v : ℝ → ℝ}
    (hb : ∀ t, 0 ≤ b t) (hi : IntegrableOn b (Icc 0 T)) (hv : Continuous v) :
    geometricMean T b * Real.exp (arithmeticMean T v) ≤ arithmeticMean T
      (fun t => b t * Real.exp (v t)) := by
  classical
  unfold geometricMean
  split_ifs with h
  · let g := fun t => Real.log (b t) + v t
    have he : (Real.exp ∘ g) =ᵐ[volume.restrict (Icc 0 T)] fun t => b t * Real.exp (v t) := by
      filter_upwards [h.1] with t ht using by simp [g, Real.exp_add, Real.exp_log ht]
    have hv' := hv.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := 0) (b := T))
    have hi' := hi.mul_continuousOn (Real.continuous_exp.comp hv).continuousOn isCompact_Icc
    have hj := mean_exp_le hT (h.2.add hv') (hi'.congr he.symm)
    rw [← Real.exp_add, ← mean_add h.2 hv']
    exact hj.trans_eq (congrArg (· / T) (integral_congr_ae he))
  · rw [zero_mul]
    exact div_nonneg (integral_nonneg (fun t => mul_nonneg (hb t) (Real.exp_pos _).le)) hT.le

private lemma geometricMean_const {T b : ℝ} (hT : 0 < T) (hb : 0 ≤ b) :
    geometricMean T (fun _ => b) = b := by
  classical
  have hm : volume (Icc 0 T) ≠ 0 := by simp [Real.volume_Icc, hT]
  have hn : NeZero (volume.restrict (Icc 0 T)) := ⟨mt Measure.restrict_eq_zero.mp hm⟩
  rcases hb.eq_or_lt with rfl | hb
  · have hz : ¬ ∀ᵐ _ ∂volume.restrict (Icc 0 T), (0 : ℝ) < 0 :=
      fun h => lt_irrefl _ h.exists.choose_spec
    simp only [geometricMean, hz, false_and, ite_false]
  · have hi : IntegrableOn (fun _ : ℝ => Real.log b) (Icc 0 T) :=
      integrableOn_const isCompact_Icc.measure_ne_top
    simp [geometricMean, hb, hi, mean_const hT, Real.exp_log hb]

private lemma averaged_log_bound {I : ℕ} {T μ : ℝ} {c : Coefficients I}
    {u : Fin I → ℝ → ℝ → ℝ} (hT : 0 < T) (hr : IsPeriodicNonnegative T c)
    (hi : TimeIntegrable T c) (hu : LogAdjoint T c μ u) (i : Fin I) {x : ℝ} (hx : 0 ≤ x) :
    ∑ j, geometricMean T (fun t => c.birth i j t x) * Real.exp
      (arithmeticMean T (fun t => u j t 0) - arithmeticMean T (fun t => u i t x)) ≤
      -arithmeticMean T (fun t => derivWithin (u i t) (Ici 0) x) +
        (arithmeticMean T (fun t => c.death i t x) + μ) := by
  let s := Icc 0 T
  let f (j : Fin I) (t : ℝ) := c.birth i j t x * Real.exp (u j t 0 - u i t x)
  have ht := timeSlice (hu.smooth i) hx
  have hc (j : Fin I) : Continuous (fun t => u j t 0 - u i t x) :=
    (timeSlice (hu.smooth j) le_rfl).continuous.sub ht.continuous
  have hf (j : Fin I) : IntegrableOn (f j) s := (hi.2 i j x hx).mul_continuousOn
    (Real.continuous_exp.comp (hc j)).continuousOn isCompact_Icc
  have hsum : IntegrableOn (fun t => ∑ j, f j t) s := integrable_finsetSum _ (fun j _ => hf j)
  have hdt : IntegrableOn (deriv (fun t => u i t x)) s :=
    ht.continuous_deriv_one.continuousOn.integrableOn_compact isCompact_Icc
  have hdx : IntegrableOn (fun t => derivWithin (u i t) (Ici 0) x) s :=
    (continuousOn_univ.mp ((continuousOn_ageDeriv (hu.smooth i)).uncurry_right x hx)).continuousOn
      |>.integrableOn_compact isCompact_Icc
  have hμ : IntegrableOn (fun _ : ℝ => μ) s := integrableOn_const isCompact_Icc.measure_ne_top
  have hb : arithmeticMean T (fun t => (∑ j, f j t) + deriv (fun z => u i z x) t +
      derivWithin (u i t) (Ici 0) x) ≤ arithmeticMean T (fun t => c.death i t x + μ) := by
    apply div_le_div_of_nonneg_right _ hT.le
    apply integral_mono ((hsum.add hdt).add hdx) ((hi.1 i x hx).add hμ)
    intro t
    dsimp only [Pi.add_apply, f]
    linarith only [hu.bound i t x hx]
  have hsd : IntegrableOn (fun t => (∑ j, f j t) + deriv (fun z => u i z x) t) s := hsum.add hdt
  rw [mean_add hsd hdx, mean_add hsum hdt, mean_add (hi.1 i x hx) hμ,
    mean_const hT, mean_timeDeriv hT ht (hu.periodic i x hx)] at hb
  have hav : arithmeticMean T (fun t => ∑ j, f j t) = ∑ j, arithmeticMean T (f j) := by
    unfold arithmeticMean
    rw [← Finset.sum_div]
    exact congrArg (· / T) (integral_finsetSum Finset.univ (fun j _ => hf j))
  rw [hav] at hb
  refine (Finset.sum_le_sum (g := fun j => arithmeticMean T (f j)) (fun j _ => ?_)).trans
    (by linarith only [hb])
  rw [← mean_sub ((timeSlice (hu.smooth j) le_rfl).continuous.continuousOn.integrableOn_compact
    isCompact_Icc) (ht.continuous.continuousOn.integrableOn_compact isCompact_Icc)]
  exact geometricMean_mul_exp_le hT (hr.2 i j x hx).1 (hi.2 i j x hx) (hc j)

private lemma geometric_level {I : ℕ} {T μ : ℝ} {c : Coefficients I} (hT : 0 < T)
    (hr : IsPeriodicNonnegative T c) (hi : TimeIntegrable T c) (hμ : μ ∈ floquetLevels T c) :
    μ ∈ perronLevels (geometricTimeAverage T c) := by
  obtain ⟨u, hu⟩ := logAdjoint_of_level hμ
  let v (i : Fin I) (x : ℝ) := arithmeticMean T (fun t => u i t x)
  refine ⟨fun i x => Real.exp (v i x), fun i => (smooth_ageMean (hu.smooth i) T).exp, ?_⟩
  intro i x hx
  have hd := (ageMean_hasDerivWithinAt (hu.smooth i) T hx).exp
  refine ⟨Real.exp_pos _, hd.differentiableWithinAt, ?_⟩
  have hb := averaged_log_bound hT hr hi hu i hx
  change ∑ j, _ * Real.exp (v j 0 - v i x) ≤ _ at hb
  simp only [Real.exp_sub, ← mul_div_assoc, ← Finset.sum_div] at hb
  change (∑ j, geometricMean T (fun t => c.birth i j t x) * Real.exp (v j 0)) ≤
    -derivWithin (fun y => Real.exp (v i y)) (Ici 0) x +
      (arithmeticMean T (fun t => c.death i t x) + μ) * Real.exp (v i x)
  rw [hd.derivWithin (uniqueDiffOn_Ici 0 x hx)]
  dsimp only [v] at *
  linarith only [(div_le_iff₀ (Real.exp_pos _)).mp hb]

private lemma arithmetic_level_of_geometric {I : ℕ} {T : ℝ} {c : Coefficients I} (hT : 0 < T)
    (hr : IsPeriodicNonnegative T c)
    (hb : ∀ (j i : Fin I) (t x : ℝ), 0 ≤ x → c.birth j i t x = c.birth j i 0 x) :
    perronLevels (geometricTimeAverage T c) ⊆ perronLevels (arithmeticTimeAverage T c) := by
  have h (i j : Fin I) (x : ℝ) (hx : 0 ≤ x) : (arithmeticTimeAverage T c).birth i j 0 x =
      (geometricTimeAverage T c).birth i j 0 x := by
    change arithmeticMean T _ = geometricMean T _
    have he : (fun t => c.birth i j t x) = (fun _ => c.birth i j 0 x) :=
      funext (fun t => hb i j t x hx)
    rw [he, mean_const hT, geometricMean_const hT ((hr.2 i j x hx).1 0)]
  rintro μ ⟨ψ, hs, hd⟩
  refine ⟨ψ, hs, fun i x hx => ?_⟩
  simp only [h i _ x hx]
  exact hd i x hx

set_option linter.unusedVariables false in
/-- The renewal Floquet eigenvalue is convex in death rates and geometrically convex in birth
rates: for `θ ∈ [0, 1]`, the rates `θ d₁ + (1 - θ) d₂` and `B₁ ^ θ * B₂ ^ (1 - θ)` have
growth value at most `θ λ₁ + (1 - θ) λ₂`. The model has finitely many nonempty phases and
nonnegative ages, with nonnegative time-periodic coefficients in
`∂ₜ nᵢ + ∂ₓ nᵢ + dᵢ nᵢ = 0`,
`nᵢ(t, 0) = ∑ⱼ ∫₀^∞ Bⱼ→ᵢ(t, x) nⱼ(t, x) dx`.

The second clause gives `λg ≤ λF` for arithmetic time-averaged deaths and geometric
time-averaged births. The third gives `λP ≤ λF` for the arithmetic time-averaged system
when births are time-independent: periodic modulation of deaths cannot lower growth at
fixed mean. These averaged comparisons explicitly require time-integrable coefficients.
Zero births are allowed: interpolation uses `0 ^ 0 = 1`, and the geometric time mean
is zero if births vanish on a set of positive measure or their logarithm has integral `-∞`.

The differential inequalities are interpreted classically, with continuously differentiable
adjoints on the nonnegative-age domain.
Floquet values use the source's relaxed definition of the Floquet eigenvalue,
inspired by the Collatz–Wielandt characterization (Appendix A, (7), written there for a single
renewal equation): the infimum of the levels admitting a positive periodic dual
sub-eigenfunction, without assuming existence of eigenelements. Autonomous Perron values are
defined here in the same way, with time-independent adjoints. All
level sets used in a comparison are assumed nonempty and bounded below, so their real infima
represent finite growth values.

Source: Jean Clairambault, Stéphane Gaubert and Thomas Lepoutre,
"Circadian rhythm and cell population growth", arXiv:1006.3459 (2010),
Section 3.2, Theorem 1 in Section 3.3, and Appendix A, "Proof of the convexity result",
https://doi.org/10.48550/arXiv.1006.3459. -/
public theorem floquet_eigenvalue_convex_and_averaged
    (I : ℕ) (hI : 0 < I) (T : ℝ) (hT : 0 < T) :
    (∀ (c₁ c₂ : Coefficients I)
      (hRates₁ : IsPeriodicNonnegative T c₁) (hRates₂ : IsPeriodicNonnegative T c₂)
      (hFinite₁ : FiniteFloquetValue T c₁) (hFinite₂ : FiniteFloquetValue T c₂)
      (θ : ℝ) (hθ : θ ∈ Set.Icc 0 1)
      (hFiniteθ : FiniteFloquetValue T (interpolate θ c₁ c₂)),
      floquetEigenvalue T (interpolate θ c₁ c₂) ≤
        θ * floquetEigenvalue T c₁ + (1 - θ) * floquetEigenvalue T c₂) ∧
    (∀ (c : Coefficients I) (hRates : IsPeriodicNonnegative T c)
      (hIntegrable : TimeIntegrable T c) (hFinite : FiniteFloquetValue T c)
      (hFiniteG : FinitePerronValue (geometricTimeAverage T c)),
      perronEigenvalue (geometricTimeAverage T c) ≤ floquetEigenvalue T c) ∧
    (∀ (c : Coefficients I) (hRates : IsPeriodicNonnegative T c)
      (hIntegrable : TimeIntegrable T c) (hFinite : FiniteFloquetValue T c)
      (hBirth : ∀ (j i : Fin I) (t x : ℝ), 0 ≤ x → c.birth j i t x = c.birth j i 0 x)
      (hFiniteP : FinitePerronValue (arithmeticTimeAverage T c)),
      perronEigenvalue (arithmeticTimeAverage T c) ≤ floquetEigenvalue T c) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hI.ne'
  refine ⟨fun _ _ ha hb fa fb _ hθ fc => convex_value ha hb hθ fa fb fc, ?_, ?_⟩
  · intro c hr hi hf hg
    exact le_csInf hf.1 (fun μ hμ => csInf_le hg.2 (geometric_level hT hr hi hμ))
  · intro c hr hi hf hb hp
    apply le_csInf hf.1
    intro μ hμ
    exact csInf_le hp.2 (arithmetic_level_of_geometric hT hr hb (geometric_level hT hr hi hμ))

end WantedExt.Biology.FloquetEigenvalueConvexityWanted
