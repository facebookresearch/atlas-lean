/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Kernel.MarkedUpdate
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import MathlibExt.Analysis.ODE.ScalarLinearPositivity
import MathlibExt.Analysis.ODE.ThresholdBarrier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Seasonal savanna growth, fires and drift

The deterministic phase is the fixed-season vegetation dynamics. A fire acts by multiplication
on the two biomasses, not on the age of the season. The boundary of the woody interval and that
of the grass interval differ. All equation numbers below refer to arXiv:2211.05859v1.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace SeasonalSavanna

/-- The woody biomass belongs to `(0,1)` and the grass biomass to `(0,1]`.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, (2.8), §4. -/
abbrev Biomass := Ioo (0 : ℝ) 1 × Ioc (0 : ℝ) 1

/-- A fire mark is a pair of loss fractions, both in the open interval `(0,1)`.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, (2.6)–(2.8). -/
abbrev Loss := Ioo (0 : ℝ) 1 × Ioo (0 : ℝ) 1

/-- The no-herbivore vector field in one season with woody and grass rates `rw,rg` is
`(rw*w*(1-w), rg*g*(1-g-w))`, extended polynomially to the whole plane.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, (2.3). -/
def vegetationField (rw rg : ℝ) (w g : ℝ) : ℝ × ℝ :=
  (rw * w * (1 - w), rg * g * (1 - g - w))

/-- For real growth rates with `rg ≥ 0`, let `w,g` solve the two vegetation equations at all
`t ≥ 0` in a fixed season. If `0 < w(0) < 1` and `0 < g(0) ≤ 1`, these same strict and non-strict
bounds hold at every nonnegative time in that flow.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, (2.3), §4;
forward invariance derived here. -/
theorem vegetationFlow_mem {rw rg : ℝ} (hrg : 0 ≤ rg) {w g : ℝ → ℝ}
    (hw : ∀ t, 0 ≤ t → HasDerivAt w (vegetationField rw rg (w t) (g t)).1 t)
    (hg : ∀ t, 0 ≤ t → HasDerivAt g (vegetationField rw rg (w t) (g t)).2 t)
    (hw₀ : w 0 ∈ Ioo 0 1) (hg₀ : g 0 ∈ Ioc 0 1) {t : ℝ} (ht : 0 ≤ t) :
    w t ∈ Ioo 0 1 ∧ g t ∈ Ioc 0 1 := by
  have wc : ContinuousOn w (Ici 0) := fun s hs => (hw s hs).continuousAt.continuousWithinAt
  have gc : ContinuousOn g (Ici 0) := fun s hs => (hg s hs).continuousAt.continuousWithinAt
  have wp : ∀ s, 0 ≤ s → 0 < w s := fun s hs =>
    MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_hasDerivAt_eq_mul
      (g := fun u => rw * (1 - w u)) (fun u hu => (hw u hu).congr_deriv (by
        dsimp [vegetationField]; ring))
      (fun u hu _ => continuousWithinAt_const.mul (continuousWithinAt_const.sub (wc u hu))) hw₀.1 hs
  have wlt : 0 < 1 - w t :=
    MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_hasDerivAt_eq_mul
      (d := fun u => 1 - w u) (g := fun u => -rw * w u)
      (fun u hu => ((hw u hu).const_sub 1).congr_deriv (by dsimp [vegetationField]; ring))
      (fun u hu _ => continuousWithinAt_const.mul (wc u hu)) (sub_pos.mpr hw₀.2) ht
  have gp : 0 < g t :=
    MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_hasDerivAt_eq_mul
      (g := fun u => rg * (1 - g u - w u)) (fun u hu => (hg u hu).congr_deriv (by
        dsimp [vegetationField]; ring)) (fun u hu _ => continuousWithinAt_const.mul
          ((continuousWithinAt_const.sub (gc u hu)).sub (wc u hu))) hg₀.1 ht
  refine ⟨⟨wp t ht, sub_pos.mp wlt⟩, gp, ?_⟩
  apply MathlibExt.Analysis.ODE.ThresholdBarrier.le_of_deriv_le_mul_sub_Ici hg hg₀.2 (L := 0) _ t ht
  intro s hs hgt _
  change rg * g s * (1 - g s - w s) ≤ 0 * (g s - 1)
  rw [zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hrg (by linarith)) (by linarith [wp s hs])

/-- A mark `(m,n) ∈ (0,1)²` sends `(w,g) ∈ (0,1) × (0,1]` to `((1-m)w,(1-n)g)`
in the same state space, including when the initial grass biomass equals one.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, (2.8). -/
def burn (x : Biomass) (θ : Loss) : Biomass :=
  (⟨(1 - θ.1.val) * x.1.val, mul_pos (sub_pos.mpr θ.1.property.2) x.1.property.1,
    (mul_lt_of_lt_one_left x.1.property.1 (sub_lt_self _ θ.1.property.1)).trans x.1.property.2⟩,
   ⟨(1 - θ.2.val) * x.2.val, mul_pos (sub_pos.mpr θ.2.property.2) x.2.property.1,
    (mul_lt_of_lt_one_left x.2.property.1 (sub_lt_self _ θ.2.property.1)).le.trans x.2.property.2⟩)

/-- The biomass reset is jointly continuous on the admissible biomass and mark spaces.

Sources: derived here from Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*,
(2.8). -/
theorem continuous_burn : Continuous fun p : Biomass × Loss => burn p.1 p.2 := by
  unfold burn
  fun_prop

/-- At fixed season and age, an s-finite mark kernel `ν` gives the post-fire kernel by pushing
`ν x` forward along `θ ↦ burn x θ` at each pre-fire biomass `x`. When `ν` is a Markov kernel,
this is a probability kernel. For a non-s-finite `ν` the underlying kernel product is zero.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, (2.5)–(2.8). -/
noncomputable def fireKernel (ν : Kernel Biomass Loss) : Kernel Biomass Biomass :=
  Kernel.markedUpdate ν (fun p => burn p.1 p.2) continuous_burn.measurable

/-- A probability law of marks, depending measurably on biomass, gives a post-fire law of mass one.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, (2.6)–(2.7). -/
instance (ν : Kernel Biomass Loss) [IsMarkovKernel ν] : IsMarkovKernel (fireKernel ν) := by
  unfold fireKernel
  infer_instance

/-- If the mark law `ν` is a probability measure independent of biomass, the expectation
of each bounded continuous real observable after a fire depends continuously on the biomass.

Sources: derived here by dominated convergence for (2.6) and (2.8) in Klimasara and
Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*. -/
theorem continuous_fireExpectation (ν : Measure Loss) [IsProbabilityMeasure ν]
    {f : Biomass → ℝ} (hf : Continuous f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    Continuous fun x => ∫ y, f y ∂fireKernel (Kernel.const Biomass ν) x :=
  Kernel.continuous_integral_markedUpdate_const ν continuous_burn.measurable
    (ae_of_all _ fun _ => continuous_burn.comp (continuous_id.prodMk continuous_const)) hf hb

/-- The two-biomass Lyapunov expression with real exponents `a,b`, season length `L` and age `z`
is `w⁻ᵃ + g⁻ᵇ - log(1-w) + z√(L-z)` on `(0,1) × (0,1]`. The model uses `0 < a,b ≤ 1` and
`0 ≤ z ≤ L`; the formula uses the total real square root off that range.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, proof of Thm. 5.3. -/
noncomputable def lyapunov (a b L z : ℝ) (x : Biomass) : ℝ :=
  x.1.val ^ (-a) + x.2.val ^ (-b) - Real.log (1 - x.1.val) + z * √(L - z)

/-- Resetting the age from the old season length `L` to zero in the next season of length `L'`
leaves the Lyapunov expression unchanged, for all biomasses and real exponents and lengths.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, proof of Thm. 5.3. -/
theorem lyapunov_switch (a b L L' : ℝ) (x : Biomass) :
    lyapunov a b L L x = lyapunov a b L' 0 x := by simp [lyapunov]

/-- For real exponents, length and age, a fire with mark `(m,n) ∈ (0,1)²` at biomass `(w,g)`
changes the Lyapunov expression by the two power increments and the difference of logarithms.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, proof of Thm. 5.3. -/
theorem lyapunov_burn_sub (a b L z : ℝ) (x : Biomass) (θ : Loss) :
    lyapunov a b L z (burn x θ) - lyapunov a b L z x =
      x.1.val ^ (-a) * ((1 - θ.1.val) ^ (-a) - 1) +
      x.2.val ^ (-b) * ((1 - θ.2.val) ^ (-b) - 1) +
      Real.log (1 - x.1.val) - Real.log (1 - (1 - θ.1.val) * x.1.val) := by
  simp only [lyapunov, burn, Real.mul_rpow (sub_nonneg.mpr θ.1.property.2.le) x.1.property.1.le,
    Real.mul_rpow (sub_nonneg.mpr θ.2.property.2.le) x.2.property.1.le]
  ring

/-- For constant losses `mw,mg` and ignition rate `rate * g`, the left side of the grass drift
inequality is the following function of `w,g`, exponent `a` and grass growth rate `rg`.
The expression is extended using Lean's total real logarithm, division and powers; the model
uses `0 < w,mw,mg < 1`, `0 < g ≤ 1`, positive rates, and `0 < a ≤ 1`.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, (4.10), Cor. 4.2. -/
noncomputable def grassDrift (rate rg mw mg a w g : ℝ) : ℝ :=
  rate * g * (1 / (1 - mg) ^ a - 1 + g ^ a * Real.log ((1 - w) / (1 - (1 - mw) * w))) -
    a * rg * (1 - w)

/-- With any positive exponent `a` and fixed real rates and loss fractions, the grass drift for
constant losses cannot be bounded above by a single strictly negative constant for every woody
biomass `0 < w < 1` and all sufficiently small positive grass biomasses. Even the neighborhood
of zero is allowed to depend on `w`.

Sources: derived here from the expression in Klimasara and Tyran-Kamińska, *A Model of Seasonal
Savanna Dynamics*, arXiv:2211.05859v1, (4.10) and the proof of Cor. 4.2. -/
theorem no_uniform_grassDrift (rate rg mw mg : ℝ) {a : ℝ} (ha : 0 < a) :
    ¬ ∃ ε > (0 : ℝ), ∀ w ∈ Ioo (0 : ℝ) 1,
      ∀ᶠ g in 𝓝[>] (0 : ℝ), grassDrift rate rg mw mg a w g ≤ -ε := by
  rintro ⟨ε, hε, h⟩
  have inner (w : ℝ) : Continuous (grassDrift rate rg mw mg a w) := by
    unfold grassDrift
    fun_prop (disch := positivity)
  have hw (w : ℝ) (hm : w ∈ Ioo (0 : ℝ) 1) : -(a * rg * (1 - w)) ≤ -ε := by
    have lim := ((inner w).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [grassDrift] using le_of_tendsto lim (h w hm)
  have cont : Continuous (fun w : ℝ => -(a * rg * (1 - w))) := by fun_prop
  have hle := le_of_tendsto ((cont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ))))
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)) hw)
  have : (0 : ℝ) ≤ -ε := by simpa using hle
  linarith

/-- In a season with equal plant growth rates `r`, any positive grass solution has
`(w/g)' = r*w`. This holds at every point of differentiability satisfying both growth equations.

Sources: derived here from Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*,
(2.3). -/
theorem hasDerivAt_woodyGrassRatio {r t : ℝ} {w g : ℝ → ℝ}
    (hw : HasDerivAt w (vegetationField r r (w t) (g t)).1 t)
    (hg : HasDerivAt g (vegetationField r r (w t) (g t)).2 t) (hgt : 0 < g t) :
    HasDerivAt (fun s => w s / g s) (r * w t) t := by
  apply (hw.fun_div hg hgt.ne').congr_deriv
  dsimp [vegetationField]
  field_simp
  ring

/-- Equal loss fractions preserve the woody-to-grass ratio exactly at a fire, for every
admissible biomass and loss fraction strictly between zero and one.

Sources: derived here from Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*,
(2.8). -/
theorem burn_same_ratio (x : Biomass) (m : Ioo (0 : ℝ) 1) :
    (burn x (m, m)).1.val / (burn x (m, m)).2.val = x.1.val / x.2.val := by
  exact mul_div_mul_left _ _ (sub_pos.mpr m.property.2).ne'

/-- With constant woody loss fractions in `(0,1)` and positive woody log growth
`rwᵢ + rateᵢ log(1-mᵢ) > 0` in each of the two seasons, there is one common exponent
`0 < a ≤ 1` with `rateᵢ ((1-mᵢ)⁻ᵃ - 1) - a rwᵢ < 0` in both seasons.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, arXiv:2211.05859v1,
first inequality in the proof of Corollary 4.2. -/
theorem exists_woodDrift_exponent (rw rate : Bool → ℝ) (m : Bool → Ioo (0 : ℝ) 1)
    (h : ∀ i, 0 < rw i + rate i * Real.log (1 - (m i).val)) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∀ i, rate i * ((1 - (m i).val) ^ (-a) - 1) - a * rw i < 0 := by
  have hev (i : Bool) : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      rate i * ((1 - (m i).val) ^ (-a) - 1) - a * rw i < 0 := by
    let c := 1 - (m i).val
    have hc : 0 < c := sub_pos.mpr (m i).property.2
    let F := fun a : ℝ => rate i * (c ^ (-a) - 1) - a * rw i
    have hd : HasDerivAt F (-(rw i + rate i * Real.log c)) 0 := by
      have hd' := (((((hasDerivAt_id (0 : ℝ)).neg.const_rpow hc).sub_const 1).const_mul
        (rate i)).sub ((hasDerivAt_id (0 : ℝ)).mul_const (rw i)))
      apply hd'.congr_deriv
      change rate i * (Real.log c * (-1) * c ^ (-(0 : ℝ))) - 1 * rw i = _
      rw [neg_zero, Real.rpow_zero]
      ring
    have hneg : -(rw i + rate i * Real.log c) < 0 := neg_lt_zero.mpr (h i)
    filter_upwards [hd.tendsto_slope_zero_right.eventually (Iio_mem_nhds hneg),
      self_mem_nhdsWithin] with a hs ha
    have hscaled : a⁻¹ * F a < 0 := by simpa [F, smul_eq_mul] using hs
    exact lt_of_not_ge fun hn => hscaled.not_ge (mul_nonneg (inv_nonneg.mpr (le_of_lt ha)) hn)
  have hI : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨a, hab, h₀, h₁⟩ := (Filter.Eventually.and hI ((hev false).and (hev true))).exists
  exact ⟨a, ⟨hab.1, hab.2.le⟩, fun i => by cases i <;> assumption⟩

end SeasonalSavanna
