/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Regular solution of a homogeneous intercalation host

After subtracting a reference term linear in the site filling `x`, the free energy per site
is the mean-field interaction energy `Ω * x * (1 - x)` minus temperature times the binary
mixing entropy per site, `k_B * Real.binEntropy x`. Equivalently, this is the binary
mole-fraction entropy with one site in place of one mole and `k_B` in place of `R`.
Its derivative is the relative chemical potential. In the ideal gas (`Ω = 0`) the activity
is the ratio of occupied to vacant sites, not the occupied fraction alone.

The physical model has `k_B > 0`, `T > 0`, and arbitrary real `Ω`. Free energy extends to
`0 ≤ x ≤ 1` with `0 log 0 = 0`; chemical potential is physical only for `0 < x < 1`.
Both formulas are total in Lean. Endpoint or exterior values of the chemical-potential
formula are not thermodynamic potentials. The sign results use just `0 < k_B * T`.

In Bazant's Lecture 11, Eq. (3) as printed omits the factor of `2` before `artanh(2x - 1)`.
Eq. (2) and the dimensionless model give `log(x/(1-x)) = 2 artanh(2x - 1)` on `(0,1)`,
as used in `chemPot_eq_artanh`.

## References

* M. Z. Bazant, *Theory of Chemical Kinetics and Charge Transfer Based on Nonequilibrium
  Thermodynamics*, [Acc. Chem. Res. **46** (2013), 1144–1160](https://doi.org/10.1021/ar300145c)
  ([preprint](https://arxiv.org/abs/1208.1587v5)). Eqs. (59)–(60) give the regular-solution
  free energy and chemical potential; the article also gives the critical temperature
  `T_c = Ω / (2 k_B)`.
* M. Z. Bazant, *10.626 Electrochemical Energy Systems*, MIT OpenCourseWare (2014),
  Lecture 8, §1, Eqs. (8)–(9); see also Lecture 11, §§1.2 and 1.4, for the regular-solution
  formulas and the critical temperature, respectively.
-/

@[expose] public section

namespace Domains.Chemistry.Thermodynamics.RegularSolutionIntercalation

open Set Filter
open scoped Topology

/-- Free energy per site of a homogeneous intercalation host, relative to a linear reference:
`Ω x(1-x) + k_B T [x log x + (1-x) log(1-x)]`. The physical parameters are `k_B > 0`, `T > 0`,
`Ω ∈ ℝ` and `0 ≤ x ≤ 1`, including pure phases by `0 log 0 = 0`. Outside the physical interval,
the formula uses Lean's total logarithm: `Real.log x = Real.log |x|` and `Real.log 0 = 0`.
Setting `Ω = 0` gives the ideal lattice gas. -/
noncomputable def freeEnergy (Ω k_B T x : ℝ) : ℝ :=
  Ω * x * (1 - x) + k_B * T * (x * Real.log x + (1 - x) * Real.log (1 - x))

/-- The formula `Ω(1-2x) + k_B T log(x/(1-x))` for the relative chemical potential.
On `0 < x < 1`, `hasDerivAt_freeEnergy` identifies it as the derivative of `freeEnergy`.
Outside that interval the formula still uses `Real.log x = Real.log |x|` and `Real.log 0 = 0`.
In particular, `chemPot Ω k_B T 0 = Ω` and `chemPot Ω k_B T 1 = -Ω` are totalized values,
not physical crowding limits. -/
noncomputable def chemPot (Ω k_B T x : ℝ) : ℝ :=
  Ω * (1 - 2 * x) + k_B * T * Real.log (x / (1 - x))

/-- For all real arguments, `g` equals `Ω x(1-x) - k_B T binEntropy(x)`. In the physical
regime `k_B > 0`, `T > 0` and `0 ≤ x ≤ 1`, `k_B * Real.binEntropy x` is the binary mixing
entropy per site, so `g` is the interaction energy minus temperature times that entropy. -/
theorem freeEnergy_eq_sub_binEntropy (Ω k_B T x : ℝ) :
    freeEnergy Ω k_B T x = Ω * x * (1 - x) - k_B * T * Real.binEntropy x := by
  rw [freeEnergy, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog_def]
  ring

/-- The empty host has zero reference free energy for all real parameters. -/
@[simp] theorem freeEnergy_zero (Ω k_B T : ℝ) : freeEnergy Ω k_B T 0 = 0 := by
  simp [freeEnergy]

/-- The full host has zero reference free energy for all real parameters. -/
@[simp] theorem freeEnergy_one (Ω k_B T : ℝ) : freeEnergy Ω k_B T 1 = 0 := by
  simp [freeEnergy]

/-- Particle–hole exchange leaves `g` invariant. The identity holds for every real filling
and all real parameters; the physical symmetry exchanges fillings in `[0,1]`. -/
theorem freeEnergy_one_sub (Ω k_B T x : ℝ) :
    freeEnergy Ω k_B T (1 - x) = freeEnergy Ω k_B T x := by
  simp only [freeEnergy_eq_sub_binEntropy, Real.binEntropy_one_sub, sub_sub_cancel]
  ring

/-- At half filling the free energy is `Ω/4 - k_B T log 2` for all real parameters. -/
theorem freeEnergy_half (Ω k_B T : ℝ) :
    freeEnergy Ω k_B T (1 / 2) = Ω / 4 - k_B * T * Real.log 2 := by
  rw [freeEnergy_eq_sub_binEntropy, one_div, Real.binEntropy_two_inv]
  ring

/-- Particle–hole exchange reverses the sign of the totalized chemical-potential formula for
every real filling `x` and all real parameters. -/
theorem chemPot_one_sub (Ω k_B T x : ℝ) :
    chemPot Ω k_B T (1 - x) = -chemPot Ω k_B T x := by
  simp only [chemPot, sub_sub_cancel]
  rw [← inv_div x (1 - x), Real.log_inv]
  ring

/-- The relative chemical potential vanishes at half filling for all real parameters. -/
theorem chemPot_half (Ω k_B T : ℝ) : chemPot Ω k_B T (1 / 2) = 0 := by
  norm_num [chemPot]

/-- At every interior filling and for arbitrary real parameters, the potential equals
`Ω(1-2x) + 2 k_B T artanh(2x-1)`. The argument of `artanh` lies in `(-1,1)`. -/
theorem chemPot_eq_artanh (Ω k_B T : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    chemPot Ω k_B T x = Ω * (1 - 2 * x) + 2 * k_B * T * Real.artanh (2 * x - 1) := by
  have hy : 2 * x - 1 ∈ Icc (-1) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hr : (1 + (2 * x - 1)) / (1 - (2 * x - 1)) = x / (1 - x) := by
    rw [show 1 + (2 * x - 1) = 2 * x by ring, show 1 - (2 * x - 1) = 2 * (1 - x) by ring]
    exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)
  rw [chemPot, Real.artanh_eq_half_log hy, hr]
  ring

/-- With no interaction the formula reduces to `k_B T log(x/(1-x))` for every real argument;
this is the ideal lattice-gas chemical potential only at physical interior fillings. -/
@[simp] theorem chemPot_ideal (k_B T x : ℝ) :
    chemPot 0 k_B T x = k_B * T * Real.log (x / (1 - x)) := by
  simp [chemPot]

/-- At interior filling and positive thermal energy, the ideal activity `exp(μ/(k_B T))`
is the particle-to-vacancy ratio `x/(1-x)`. -/
theorem ideal_activity {k_B T x : ℝ} (hT : 0 < k_B * T) (hx : x ∈ Ioo 0 1) :
    Real.exp (chemPot 0 k_B T x / (k_B * T)) = x / (1 - x) := by
  rw [chemPot_ideal, mul_div_cancel_left₀ _ hT.ne', Real.exp_log (div_pos hx.1 (sub_pos.mpr hx.2))]

/-- At positive thermal energy and `0 < x < 1`, the ideal activity coefficient relative to
filling, `exp(μ/(k_B T))/x`, equals the reciprocal vacancy fraction. -/
theorem ideal_activityCoeff {k_B T x : ℝ} (hT : 0 < k_B * T) (hx : x ∈ Ioo 0 1) :
    Real.exp (chemPot 0 k_B T x / (k_B * T)) / x = 1 / (1 - x) := by
  rw [ideal_activity hT hx]
  field_simp [hx.1.ne']

/-- For positive thermal energy, the ideal activity coefficient diverges to positive infinity
as the host approaches full occupancy from below. No endpoint value is asserted. -/
theorem tendsto_ideal_activityCoeff {k_B T : ℝ} (hT : 0 < k_B * T) :
    Tendsto (fun x ↦ Real.exp (chemPot 0 k_B T x / (k_B * T)) / x)
      (𝓝[<] 1) atTop := by
  have hv : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds) :
          Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝 (1 - (1 : ℝ))))
    · filter_upwards [self_mem_nhdsWithin] with x hx using mem_Ioi.mpr (sub_pos.mpr (mem_Iio.mp hx))
  apply (tendsto_inv_nhdsGT_zero.comp hv).congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
  simpa only [Function.comp_apply, one_div] using (ideal_activityCoeff hT hx).symm

/-- At each interior filling `x` and for arbitrary real parameters, the derivative of the
per-site free energy is the relative chemical potential. -/
theorem hasDerivAt_freeEnergy (Ω k_B T : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (freeEnergy Ω k_B T) (chemPot Ω k_B T x) x := by
  have hi := hasDerivAt_id' x
  have hm := ((hi.const_mul Ω).fun_mul (hi.const_sub 1)).fun_sub
    ((Real.hasDerivAt_binEntropy hx.1.ne' hx.2.ne).const_mul (k_B * T))
  refine (hm.congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall (freeEnergy_eq_sub_binEntropy Ω k_B T))
  rw [chemPot, Real.log_div hx.1.ne' (sub_pos.mpr hx.2).ne']
  ring

/-- At every interior filling, for arbitrary real parameters, the chemical-potential slope
is `-2 Ω + k_B T/(x(1-x))`. The denominator is positive throughout this interval. -/
theorem hasDerivAt_chemPot (Ω k_B T : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (chemPot Ω k_B T) (-2 * Ω + k_B * T / (x * (1 - x))) x := by
  have hi := hasDerivAt_id' x
  have hv := (sub_pos.mpr hx.2).ne'
  have hr := ((hi.fun_div (hi.const_sub 1) hv).log (div_ne_zero hx.1.ne' hv)).const_mul (k_B * T)
  apply ((((hi.const_mul 2).const_sub 1).const_mul Ω).fun_add hr).congr_deriv
  field_simp [hx.1.ne', hv]
  ring

/-- For arbitrary real parameters and `0 < x < 1`, the actual second derivative of `g`
equals the chemical-potential slope `-2 Ω + k_B T/(x(1-x))`. -/
theorem deriv_deriv_freeEnergy (Ω k_B T : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    deriv (deriv (freeEnergy Ω k_B T)) x = -2 * Ω + k_B * T / (x * (1 - x)) := by
  have he : EqOn (deriv (freeEnergy Ω k_B T)) (chemPot Ω k_B T)
      (Ioo 0 1) := fun _ hy ↦ (hasDerivAt_freeEnergy Ω k_B T hy).deriv
  exact (he.deriv isOpen_Ioo hx).trans (hasDerivAt_chemPot Ω k_B T hx).deriv

/-- For any real parameters, the chemical-potential slope at half filling is `4 k_B T - 2 Ω`. -/
theorem deriv_chemPot_half (Ω k_B T : ℝ) :
    deriv (chemPot Ω k_B T) (1 / 2) = 4 * k_B * T - 2 * Ω := by
  rw [(hasDerivAt_chemPot Ω k_B T (x := 1 / 2) (by constructor <;> norm_num)).deriv]
  ring

private lemma filling_product_lt {x : ℝ} (hx : x ≠ 1 / 2) : x * (1 - x) < 1 / 4 := by
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hx)]

/-- At positive thermal energy, `4 k_B T - 2 Ω` is a lower bound for the slope at every
interior filling; `deriv_chemPot_half` gives its value at half filling. No sign restriction on
`Ω` is needed. -/
theorem deriv_chemPot_half_le (Ω : ℝ) {k_B T x : ℝ} (hT : 0 < k_B * T) (hx : x ∈ Ioo 0 1) :
    4 * k_B * T - 2 * Ω ≤ deriv (chemPot Ω k_B T) x := by
  rw [(hasDerivAt_chemPot Ω k_B T hx).deriv]
  have h := div_le_div_of_nonneg_left (b := 1 / 4) hT.le (mul_pos hx.1 (sub_pos.mpr hx.2))
    (by linarith only [four_mul_le_sq_add x (1 - x)])
  linarith

/-- At positive thermal energy and any interior filling other than `1/2`, the slope is strictly
greater than its half-filling value `4 k_B T - 2 Ω`, for arbitrary real `Ω`. -/
theorem deriv_chemPot_half_lt (Ω : ℝ) {k_B T x : ℝ} (hT : 0 < k_B * T) (hx : x ∈ Ioo 0 1)
    (hne : x ≠ 1 / 2) : 4 * k_B * T - 2 * Ω < deriv (chemPot Ω k_B T) x := by
  rw [(hasDerivAt_chemPot Ω k_B T hx).deriv]
  have h := div_lt_div_of_pos_left hT (mul_pos hx.1 (sub_pos.mpr hx.2)) (filling_product_lt hne)
  linarith

/-- For positive thermal energy and `Ω ≤ 2 k_B T`, the slope is nonnegative on `(0,1)`. -/
theorem deriv_chemPot_nonneg {Ω k_B T x : ℝ} (hT : 0 < k_B * T) (hΩ : Ω ≤ 2 * k_B * T)
    (hx : x ∈ Ioo 0 1) : 0 ≤ deriv (chemPot Ω k_B T) x := by
  linarith [deriv_chemPot_half_le Ω hT hx]

/-- For positive thermal energy and `Ω < 2 k_B T`, the slope is positive at every interior
filling, including `1/2`. -/
theorem deriv_chemPot_pos {Ω k_B T x : ℝ} (hT : 0 < k_B * T) (hΩ : Ω < 2 * k_B * T)
    (hx : x ∈ Ioo 0 1) : 0 < deriv (chemPot Ω k_B T) x := by
  linarith [deriv_chemPot_half_le Ω hT hx]

/-- At positive thermal energy and `Ω ≤ 2 k_B T`, the slope is strictly positive at every
interior filling other than `1/2`, even at the threshold interaction. -/
theorem deriv_chemPot_pos_of_ne_half {Ω k_B T x : ℝ} (hT : 0 < k_B * T) (hΩ : Ω ≤ 2 * k_B * T)
    (hx : x ∈ Ioo 0 1) (hne : x ≠ 1 / 2) : 0 < deriv (chemPot Ω k_B T) x := by
  linarith [deriv_chemPot_half_lt Ω hT hx hne]

/-- For positive thermal energy and `Ω ≤ 2 k_B T`, the chemical potential is strictly
increasing on `(0,1)`. At equality its zero slope at half filling does not spoil strictness. -/
theorem strictMonoOn_chemPot {Ω k_B T : ℝ} (hT : 0 < k_B * T) (hΩ : Ω ≤ 2 * k_B * T) :
    StrictMonoOn (chemPot Ω k_B T) (Ioo 0 1) := by
  -- On a closed subinterval on either side, every interior point has strictly positive slope.
  have step {a b : ℝ} (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) (hab : a < b)
      (side : b ≤ 1 / 2 ∨ 1 / 2 ≤ a) :
      chemPot Ω k_B T a < chemPot Ω k_B T b := by
    have hI : Icc a b ⊆ Ioo 0 1 := Icc_subset_Ioo ha.1 hb.2
    have hm : StrictMonoOn (chemPot Ω k_B T) (Icc a b) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc a b)
        (fun x hx ↦ (hasDerivAt_chemPot Ω k_B T (hI hx)).continuousAt.continuousWithinAt)
      rw [interior_Icc]
      intro x hx
      exact deriv_chemPot_pos_of_ne_half hT hΩ (hI (Ioo_subset_Icc_self hx))
        (side.elim (fun h ↦ (hx.2.trans_le h).ne) (fun h ↦ (h.trans_lt hx.1).ne'))
    exact hm (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  intro a ha b hb hab
  by_cases h : b ≤ 1 / 2 ∨ 1 / 2 ≤ a
  · exact step ha hb hab h
  push Not at h
  have hc : 1 / 2 ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  exact (step ha hc h.2 (Or.inl le_rfl)).trans (step hc hb h.1 (Or.inr le_rfl))

/-- For all real parameters, the per-site free energy is continuous on all of `ℝ`. -/
private theorem continuous_freeEnergy (Ω k_B T : ℝ) : Continuous (freeEnergy Ω k_B T) := by
  have h : Continuous fun x ↦ Ω * x * (1 - x) - k_B * T * Real.binEntropy x := by fun_prop
  exact h.congr fun x ↦ (freeEnergy_eq_sub_binEntropy Ω k_B T x).symm

/-- For positive thermal energy and `Ω ≤ 2 k_B T`, the per-site free energy is strictly convex
on the full physical filling interval `[0,1]`, including at the threshold interaction. -/
theorem strictConvexOn_freeEnergy_Icc {Ω k_B T : ℝ} (hT : 0 < k_B * T) (hΩ : Ω ≤ 2 * k_B * T) :
    StrictConvexOn ℝ (Icc 0 1) (freeEnergy Ω k_B T) := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 1)
  · exact (continuous_freeEnergy Ω k_B T).continuousOn
  · rw [interior_Icc]
    exact (strictMonoOn_chemPot hT hΩ).congr fun _ hx ↦
      (hasDerivAt_freeEnergy Ω k_B T hx).deriv.symm

/-- Above the interaction threshold, the slope at half filling is negative. Algebraically
`2 k_B T < Ω` suffices; physical use also has positive thermal energy. -/
theorem deriv_chemPot_half_neg {Ω k_B T : ℝ} (hΩ : 2 * k_B * T < Ω) :
    deriv (chemPot Ω k_B T) (1 / 2) < 0 := by
  rw [deriv_chemPot_half]
  linarith

/-- For real parameters with `Ω > 2 k_B T`, `g''` is negative throughout some neighborhood of
half filling. For `k_B > 0`, `T > 0` and interior fillings `0 < x < 1` in that neighborhood,
this negative curvature describes a local spinodal instability of the homogeneous host. -/
theorem curvature_neg_near_half {Ω k_B T : ℝ} (hΩ : 2 * k_B * T < Ω) :
    ∀ᶠ x : ℝ in 𝓝 (1 / 2), deriv (deriv (freeEnergy Ω k_B T)) x < 0 := by
  have hc : ContinuousAt (fun x : ℝ ↦ -2 * Ω + k_B * T / (x * (1 - x))) (1 / 2) := by
    fun_prop (disch := norm_num)
  have hm : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have hn := deriv_chemPot_half_neg hΩ
  rw [(hasDerivAt_chemPot Ω k_B T hm).deriv] at hn
  filter_upwards [isOpen_Ioo.mem_nhds hm, hc.eventually_lt continuousAt_const hn] with x hx hneg
  rwa [deriv_deriv_freeEnergy Ω k_B T hx]

/-- If `Ω > 2 k_B T`, the free energy is not convex on any open subinterval of `(0,1)`
containing `1/2`, including `(0,1)` itself. This is a local loss of convexity, not merely
a negative slope at one unspecified composition. No separate sign assumptions are needed. -/
theorem not_convexOn_freeEnergy_of_supercritical {Ω k_B T a b : ℝ} (hΩ : 2 * k_B * T < Ω)
    (hab : Ioo a b ⊆ Ioo (0 : ℝ) 1) (hm : (1 / 2 : ℝ) ∈ Ioo a b) :
    ¬ ConvexOn ℝ (Ioo a b) (freeEnergy Ω k_B T) := by
  intro hconv
  have hd := hconv.monotoneOn_deriv fun x hx ↦
    (hasDerivAt_freeEnergy Ω k_B T (hab hx)).differentiableAt
  have hmono : MonotoneOn (chemPot Ω k_B T) (Ioo a b) :=
    hd.congr fun x hx ↦ (hasDerivAt_freeEnergy Ω k_B T (hab hx)).deriv
  have hn := hmono.derivWithin_nonneg (x := 1 / 2)
  rw [derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hm)] at hn
  exact (deriv_chemPot_half_neg hΩ).not_ge hn

/-- For positive `k_B`, the threshold `Ω ≤ 2 k_B T` is equivalent to `T ≥ Ω/(2 k_B)`.
For attractive interactions (`Ω > 0`), the right-hand side compares the temperature to the
positive critical temperature. The algebraic equivalence holds for every real `Ω` and `T`. -/
theorem threshold_iff_criticalTemperature_le {Ω k_B T : ℝ} (hk : 0 < k_B) :
    Ω ≤ 2 * k_B * T ↔ Ω / (2 * k_B) ≤ T := by
  rw [div_le_iff₀ (by positivity : 0 < 2 * k_B), mul_comm T]

/-- **Regular-solution model of an intercalation host.** For `k_B > 0`, `T > 0` and real `Ω`,
the per-site free energy `freeEnergy Ω k_B T x = Ω x(1-x) + k_B T [x log x + (1-x) log(1-x)]`
is the interaction energy `Ω x(1-x)` minus `T` times the binary mixing entropy per site
`k_B * Real.binEntropy x`. With `0 log 0 = 0` it is continuous on `[0, 1]` with value `0` at
both ends. On `(0, 1)` its derivative is the relative chemical potential
`chemPot Ω k_B T x = Ω(1-2x) + k_B T log(x/(1-x))`, which equals
`Ω(1-2x) + 2 k_B T artanh(2x-1)`. For `Ω = 0`, on `(0, 1)` the activity `exp(μ/(k_B T))` is
`x/(1-x)` and the activity coefficient relative to `x` is `1/(1-x)`, which tends to `+∞` as
`x → 1⁻`.

Source: *10.626 Electrochemical Energy Systems*, MIT OpenCourseWare (2014), lecture notes:
Lecture 11 by MIT Student (and M. Z. Bazant), Eqs. (1)–(2), and Lecture 8, notes by MIT Student
rewritten by M. Z. Bazant, §1, Eqs. (8)–(9); M. Z. Bazant, *Theory of Chemical
Kinetics and Charge Transfer Based on Nonequilibrium Thermodynamics*, Acc. Chem. Res. 46
(2013), 1144–1160, arXiv:1208.1587v5, Eqs. (59)–(60), https://doi.org/10.1021/ar300145c. -/
theorem regularSolution_intercalation (Ω k_B T : ℝ) (hk : 0 < k_B) (hT : 0 < T) :
    (∀ x, freeEnergy Ω k_B T x = Ω * x * (1 - x) - k_B * T * Real.binEntropy x) ∧
    ContinuousOn (freeEnergy Ω k_B T) (Icc 0 1) ∧
    freeEnergy Ω k_B T 0 = 0 ∧ freeEnergy Ω k_B T 1 = 0 ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (freeEnergy Ω k_B T) (chemPot Ω k_B T x) x ∧
      chemPot Ω k_B T x = Ω * (1 - 2 * x) + 2 * k_B * T * Real.artanh (2 * x - 1)) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, Real.exp (chemPot 0 k_B T x / (k_B * T)) = x / (1 - x) ∧
      Real.exp (chemPot 0 k_B T x / (k_B * T)) / x = 1 / (1 - x)) ∧
    Tendsto (fun x ↦ Real.exp (chemPot 0 k_B T x / (k_B * T)) / x) (𝓝[<] 1) atTop := by
  have hkT : 0 < k_B * T := mul_pos hk hT
  exact ⟨freeEnergy_eq_sub_binEntropy Ω k_B T, (continuous_freeEnergy Ω k_B T).continuousOn,
    freeEnergy_zero Ω k_B T, freeEnergy_one Ω k_B T,
    fun _ hx => ⟨hasDerivAt_freeEnergy Ω k_B T hx, chemPot_eq_artanh Ω k_B T hx⟩,
    fun _ hx => ⟨ideal_activity hkT hx, ideal_activityCoeff hkT hx⟩,
    tendsto_ideal_activityCoeff hkT⟩

end Domains.Chemistry.Thermodynamics.RegularSolutionIntercalation
