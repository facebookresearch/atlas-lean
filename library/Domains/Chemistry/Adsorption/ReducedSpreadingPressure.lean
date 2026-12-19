/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Reduced spreading pressure

At fixed temperature, let `q f` be a pure component's equilibrium loading at fugacity `f`.
Physically, `p ≥ 0`, the loading is nonnegative on `(0, p]`, and `q f / f` is integrable there.
Integrating this ratio gives the surface potential `π A / (R T)`, in units of loading; pressure
can replace fugacity for an ideal gas. This is the quantity equalized across components in ideal
adsorbed solution theory. The Lean definition is a total oriented interval integral on all real
inputs, not a physical interpretation of negative fugacities or nonintegrable ratios.

A finite Henry limit suffices for integrability when the ratio is locally integrable away from
zero. The converse fails: for `q f = √f`, the ratio tends to `+∞` as `f → 0⁺`, yet its integral
is `2 * √p` for `p ≥ 0`. A finite integral therefore does not establish that an empirical fit
has the low-fugacity Henry behavior recommended for ideal adsorbed solution theory (IAST).

Source: C. M. Simon, B. Smit and M. Haranczyk,
[pyIAST documentation](https://pyiast.readthedocs.io/en/latest/),
`ModelIsotherm.spreading_pressure`, “Competitive Langmuir adsorption”, and the FAQ on Henry's law.
-/

@[expose] public section

namespace Domains.Chemistry.Adsorption.ReducedSpreadingPressure

open Set Filter MeasureTheory
open scoped Topology

/-- For a pure-component equilibrium loading `q` at fixed temperature and fugacity `p ≥ 0`,
assume `q f ≥ 0` and `q f / f` is integrable on `(0, p]`. The reduced spreading pressure is the
integral of this ratio. The value of `q` at zero does not enter the physical integral. The
oriented interval integral below is total for all real `p` and all functions `q`; outside the
stated domain its value need not represent a surface potential. -/
noncomputable def reducedSpreadingPressure (q : ℝ → ℝ) (p : ℝ) : ℝ :=
  ∫ f in (0 : ℝ)..p, q f / f

/-- At zero fugacity the reduced spreading pressure is zero. The interval is empty, so this
physical boundary value holds for every real-valued function `q`, without a sign or limit law. -/
@[simp] theorem reducedSpreadingPressure_zero (q : ℝ → ℝ) : reducedSpreadingPressure q 0 = 0 :=
  intervalIntegral.integral_same

/-- At `p ≥ 0`, suppose the ratio of loading to fugacity is locally integrable on `(0, p]`
(including from the left at `p`) and tends to a finite Henry coefficient `K` as `f → 0⁺`.
Then it is integrable on `0..p`. This convergence result also holds for signed loadings;
nonnegativity is needed for the physical interpretation, not for integrability. -/
theorem intervalIntegrable_of_henryLimit {q : ℝ → ℝ} {p K : ℝ} (hp : 0 ≤ p)
    (hloc : LocallyIntegrableOn (fun f ↦ q f / f) (Ioc 0 p))
    (hK : Tendsto (fun f ↦ q f / f) (𝓝[>] 0) (𝓝 K)) :
    IntervalIntegrable (fun f ↦ q f / f) volume 0 p := by
  rcases hp.eq_or_lt with rfl | hp
  · exact IntervalIntegrable.refl
  have hm : StronglyMeasurableAtFilter (fun f ↦ q f / f) (𝓝[>] 0) volume :=
    ⟨Ioc 0 p, Ioc_mem_nhdsGT hp, hloc.aestronglyMeasurable⟩
  obtain ⟨s, hs, hsi⟩ := hK.integrableAtFilter hm (volume.finiteAt_nhdsWithin 0 (Ioi 0))
  obtain ⟨u, hu, hus⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hs
  by_cases hpu : p ≤ u
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le).2
      (hsi.mono_set ((Ioc_subset_Ioc_right hpu).trans hus))
  have hnear := (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le).2 (hsi.mono_set hus)
  apply hnear.trans
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_not_ge hpu)).2
  exact (hloc.integrableOn_compact_subset
    (fun x (hx : x ∈ Icc u p) ↦ ⟨hu.trans_le hx.1, hx.2⟩) isCompact_Icc).mono_set
      Ioc_subset_Icc_self

/-- At `p ≥ 0`, continuity of the ratio on `(0, p]` and a finite right limit `K` at zero
suffice for integrability on `0..p`, even for signed, nonphysical isotherms. Continuity of
the totalized quotient at zero is not assumed: its assigned value there may differ from `K`. -/
theorem intervalIntegrable_of_continuousOn_of_henryLimit {q : ℝ → ℝ} {p K : ℝ} (hp : 0 ≤ p)
    (hc : ContinuousOn (fun f ↦ q f / f) (Ioc 0 p))
    (hK : Tendsto (fun f ↦ q f / f) (𝓝[>] 0) (𝓝 K)) :
    IntervalIntegrable (fun f ↦ q f / f) volume 0 p :=
  intervalIntegrable_of_henryLimit hp (hc.locallyIntegrableOn measurableSet_Ioc) hK

/-- For a nonnegative endpoint `p`, assume the loading is nonnegative on `(0, p]` and its ratio
with fugacity is integrable on `0..p`. Then the surface potential is nondecreasing on `[0, p]`.
No monotonicity at negative fugacities or on nonintegrable ranges is asserted. -/
theorem reducedSpreadingPressure_monotoneOn {q : ℝ → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hq : ∀ f ∈ Ioc 0 p, 0 ≤ q f) (hi : IntervalIntegrable (fun f ↦ q f / f) volume 0 p) :
    MonotoneOn (reducedSpreadingPressure q) (Icc 0 p) := by
  intro a ha b hb hab
  have hib := hi.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ⟨le_rfl, hp⟩) (Icc_subset_uIcc hb))
  apply intervalIntegral.integral_mono_interval le_rfl ha.1 hab ?_ hib
  exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun f hf ↦
    div_nonneg (hq f ⟨hf.1, hf.2.trans hb.2⟩) hf.1.le)

/-- At physical fugacity `p ≥ 0`, nonnegative loading on `(0, p]` and integrability of the
ratio on `0..p` give a nonnegative surface potential. No sign is claimed for the all-real
extension outside these hypotheses. -/
theorem reducedSpreadingPressure_nonneg {q : ℝ → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hq : ∀ f ∈ Ioc 0 p, 0 ≤ q f) (hi : IntervalIntegrable (fun f ↦ q f / f) volume 0 p) :
    0 ≤ reducedSpreadingPressure q p := by
  simpa only [reducedSpreadingPressure_zero] using
    reducedSpreadingPressure_monotoneOn hp hq hi (left_mem_Icc.mpr hp) (right_mem_Icc.mpr hp) hp

/-- For `p ≥ 0` and a loading-to-fugacity ratio integrable on `0..p`, the potential is strictly
increasing on `[0, p]` exactly when the ratio has positive integral over every nontrivial
subinterval there. The criterion also holds for signed loadings, without interpreting them as
physical equilibrium isotherms. -/
theorem reducedSpreadingPressure_strictMonoOn_iff {q : ℝ → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hi : IntervalIntegrable (fun f ↦ q f / f) volume 0 p) :
    StrictMonoOn (reducedSpreadingPressure q) (Icc 0 p) ↔
      ∀ a ∈ Icc 0 p, ∀ b ∈ Icc 0 p, a < b → 0 < ∫ f in a..b, q f / f := by
  have step {a b : ℝ} (ha : a ∈ Icc 0 p) (hb : b ∈ Icc 0 p) :
      reducedSpreadingPressure q a + (∫ f in a..b, q f / f) = reducedSpreadingPressure q b :=
    intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ⟨le_rfl, hp⟩) (Icc_subset_uIcc ha)))
      (hi.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ha) (Icc_subset_uIcc hb)))
  constructor
  · intro h a ha b hb hab
    simpa only [← step ha hb, lt_add_iff_pos_right] using h ha hb hab
  · intro h a ha b hb hab
    rw [← step ha hb, lt_add_iff_pos_right]
    exact h a ha b hb hab

/-- On `[0, p]` with `p ≥ 0`, integrability of the ratio on `0..p` and strictly positive
loading on `(0, p]` make the surface potential strictly increasing. In particular this applies
to continuous positive loadings with integrable ratio; continuity is not required, and the
conclusion concerns no negative fugacities. -/
theorem reducedSpreadingPressure_strictMonoOn_of_pos {q : ℝ → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hq : ∀ f ∈ Ioc 0 p, 0 < q f) (hi : IntervalIntegrable (fun f ↦ q f / f) volume 0 p) :
    StrictMonoOn (reducedSpreadingPressure q) (Icc 0 p) := by
  apply (reducedSpreadingPressure_strictMonoOn_iff hp hi).2
  intro a ha b hb hab
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    (hi.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ha) (Icc_subset_uIcc hb))) _ hab
  intro f hf
  have hf₀ := ha.1.trans_lt hf.1
  exact div_pos (hq f ⟨hf₀, hf.2.le.trans hb.2⟩) hf₀

/-- At positive fugacity `p`, suppose the ratio is integrable on `0..p` and on a two-sided
neighborhood of `p`, and `q` is continuous at `p`. The derivative of the potential is `q p / p`
(the Gibbs adsorption differential). The identity needs no sign restriction on the loading,
although a physical isotherm is nonnegative. It makes no endpoint assertion at zero. -/
theorem hasDerivAt_reducedSpreadingPressure {q : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hi : IntervalIntegrable (fun f ↦ q f / f) volume 0 p)
    (hloc : IntegrableAtFilter (fun f ↦ q f / f) (𝓝 p)) (hc : ContinuousAt q p) :
    HasDerivAt (reducedSpreadingPressure q) (q p / p) p := by
  obtain ⟨s, hs, hsi⟩ := hloc
  exact intervalIntegral.integral_hasDerivAt_right hi ⟨s, hs, hsi.aestronglyMeasurable⟩
    (hc.div continuousAt_id hp.ne')

/-- The linear Henry isotherm with coefficient `K` has surface potential `K * p` for physical
`K ≥ 0` and `p ≥ 0`. Since the ratio equals `K` off the null singleton `{0}`, the oriented
integral identity extends to every real `K` and `p`, including reversed integration limits. -/
theorem reducedSpreadingPressure_henry (K p : ℝ) :
    reducedSpreadingPressure (fun f ↦ K * f) p = K * p := by
  calc
    _ = ∫ _ in (0 : ℝ)..p, K := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [volume.ae_ne (0 : ℝ)] with f hf _
      exact mul_div_cancel_right₀ K hf
    _ = _ := by simp [mul_comm]

/-- At `p ≥ 0` with affinity `b > 0`, a Langmuir loading of capacity `m` has potential
`m * log (1 + b * p)`. The identity allows any real `m`; positive capacity gives the physical
isotherm. No evaluation at negative fugacity or across a pole is asserted. -/
theorem reducedSpreadingPressure_langmuir (m : ℝ) {b p : ℝ} (hb : 0 < b) (hp : 0 ≤ p) :
    reducedSpreadingPressure (fun f ↦ m * b * f / (1 + b * f)) p =
      m * Real.log (1 + b * p) := by
  have hden (f : ℝ) (hf : 0 ≤ f) : 0 < 1 + b * f := by positivity
  have hc : ContinuousOn (fun f ↦ m * b / (1 + b * f)) (Icc 0 p) :=
    continuousOn_const.div (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun f hf ↦ (hden f hf.1).ne'
  calc
    _ = ∫ f in (0 : ℝ)..p, m * b / (1 + b * f) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hp
      intro f hf
      dsimp
      rw [div_right_comm, mul_div_cancel_right₀ _ hf.1.ne']
    _ = m * Real.log (1 + b * p) - m * Real.log (1 + b * 0) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun f ↦ m * Real.log (1 + b * f))
      · intro f hf
        rw [uIcc_of_le hp] at hf
        simpa [mul_div_assoc] using
          (((((hasDerivAt_id' f).const_mul b).const_add 1).log (hden f hf.1).ne').const_mul m)
      · exact hc.intervalIntegrable_of_Icc hp
    _ = _ := by simp

/-- For `p ≥ 0` and `n > 0`, the Freundlich ratio is integrable on `0..p` for every real
coefficient `K`: its power exponent `1/n - 1` exceeds `-1`. The empirical model takes `K > 0`;
that sign convention does not imply a finite Henry limit. No negative fugacities are used. -/
theorem intervalIntegrable_freundlich (K : ℝ) {n p : ℝ} (hn : 0 < n) (hp : 0 ≤ p) :
    IntervalIntegrable (fun f : ℝ ↦ K * f ^ (1 / n) / f) volume 0 p := by
  have h : -1 < 1 / n - 1 := by linarith [one_div_pos.mpr hn]
  refine IntervalIntegrable.congr (f := fun f : ℝ ↦ K * f ^ (1 / n - 1)) ?_
    ((intervalIntegral.intervalIntegrable_rpow' h).const_mul K)
  rw [uIoc_of_le hp]
  intro f hf
  simp [Real.rpow_sub_one hf.1.ne', mul_div_assoc]

/-- At fugacity `p ≥ 0` and exponent parameter `n > 0`, integrating the Freundlich loading gives
`n * K * p ^ (1 / n)`. The usual empirical convention is `K > 0`, but the identity holds for
all real `K`. It evaluates the integral without assuming Henry's law at low fugacity. -/
theorem reducedSpreadingPressure_freundlich (K : ℝ) {n p : ℝ} (hn : 0 < n) (hp : 0 ≤ p) :
    reducedSpreadingPressure (fun f ↦ K * f ^ (1 / n)) p = n * K * p ^ (1 / n) := by
  have hr := one_div_pos.mpr hn
  have eval := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun f : ℝ ↦ n * K * f ^ (1 / n)) hp
    (continuous_const.mul (Real.continuous_rpow_const hr.le)).continuousOn
    (f' := fun f : ℝ ↦ K * f ^ (1 / n) / f) (fun f hf ↦ ?_)
    (intervalIntegrable_freundlich K hn hp)
  · simpa only [reducedSpreadingPressure, Real.zero_rpow hr.ne', mul_zero, sub_zero] using eval
  · convert (Real.hasDerivAt_rpow_const (p := 1 / n) (Or.inl hf.1.ne')).const_mul (n * K) using 1
    rw [Real.rpow_sub_one hf.1.ne']
    field_simp [hn.ne']

/-- For `q f = √f` and `p ≥ 0`, the integral is `2 * √p` even though `√f / f` diverges to `+∞`
as `f → 0⁺`. Thus integrability does not imply a finite Henry limit. This counterexample makes
no claim about negative fugacities or the square-root model's suitability for IAST. -/
theorem reducedSpreadingPressure_sqrt {p : ℝ} (hp : 0 ≤ p) :
    reducedSpreadingPressure Real.sqrt p = 2 * Real.sqrt p := by
  simpa only [← Real.sqrt_eq_rpow, one_mul, mul_one] using
    reducedSpreadingPressure_freundlich 1 (n := 2) (by norm_num) hp

/-- For square-root loading, the ratio `√f / f` tends to positive infinity as `f → 0⁺`, not
to a finite Henry coefficient. This concerns only positive fugacities and is independent of the
value assigned to division at zero. -/
theorem sqrt_ratio_tendsto_atTop : Tendsto (fun f : ℝ ↦ Real.sqrt f / f) (𝓝[>] 0) atTop := by
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, eventually_mem_nhdsWithin.mono (fun _ hf ↦ Real.sqrt_pos_of_pos hf)⟩
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa only [Real.sqrt_div_self, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hs

end Domains.Chemistry.Adsorption.ReducedSpreadingPressure
