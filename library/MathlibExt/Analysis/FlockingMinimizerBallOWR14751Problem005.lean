/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.InnerProductSpace.ConvexProjection

/-!
# Ball comparison for the flocking energy

For each positive attraction exponent and all sufficiently large masses, every minimizer of
the flocking energy on Euclidean three-space is almost everywhere the indicator of a ball.

The proof rescales to unit ball volume. A truncated quadratic interaction controls the
weighted distance to a ball, while polarization compares the remaining monotone interaction.
A shell estimate bounds the inverse-distance term by the same weighted distance.

## Attribution
Source: R. L. Frank (with E. H. Lieb), in Many-Body Quantum Systems and Effective Theories,
Oberwolfach Reports 13 (2016), no. 3 (Report 43/2016), p. 2506, DOI 10.4171/OWR/2016/43.
UnsolvedMath record UM-30003221 (`OWR-14751-005`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Analysis.FlockingMinimizerBallOWR14751Problem005Wanted

open MeasureTheory
open scoped ENNReal

/-- The energy `E_α[ρ] = ½ ∬ ρ(x) (|x - y|⁻¹ + |x - y|^α) ρ(y) dx dy ∈ [0, ∞]` of a density `ρ ≥ 0`
on `ℝ³`, as a lower Lebesgue integral (the diagonal `x = y` is a null set). For a signed `ρ` the
definition integrates the positive part of the integrand (`ENNReal.ofReal`), not the signed
integrand. -/
noncomputable def energy (α : ℝ) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ≥0∞ :=
  2⁻¹ * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ρ x * (‖x - y‖⁻¹ + ‖x - y‖ ^ α) * ρ y)

/-- An admissible density of mass `m`: measurable, `0 ≤ ρ ≤ 1` everywhere and `∫ ρ = m`, the mass
compared as `ENNReal.ofReal m`. For `m < 0` the condition reads `∫ ρ = 0`, so the admissible
densities are the measurable `ρ` with values in `[0, 1]` that vanish almost everywhere. -/
def IsAdmissible (m : ℝ) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  Measurable ρ ∧ (∀ x, 0 ≤ ρ x ∧ ρ x ≤ 1) ∧ ∫⁻ x, ENNReal.ofReal (ρ x) = ENNReal.ofReal m

/-- `ρ` minimizes `E_α` among the admissible densities of mass `m`. For `m < 0` (as for `m = 0`) the
admissible densities vanish almost everywhere and have energy `0`, so the minimizers are exactly the
admissible densities. -/
def IsMinimizer (α m : ℝ) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  IsAdmissible m ρ ∧ ∀ σ, IsAdmissible m σ → energy α ρ ≤ energy α σ

/-- The question of Frank and Lieb (Oberwolfach Report 43/2016, p. 2506): for every `α > 0` there is
`m_c(α) < ∞` such that for every mass `m > m_c(α)` every minimizer of `E_α` among densities
`0 ≤ ρ ≤ 1` on `ℝ³` with `∫ ρ = m` is (almost everywhere) the characteristic function of a ball. -/
def largeMassMinimizersAreBalls : Prop :=
  ∀ α : ℝ, 0 < α → ∃ M : ℝ, ∀ m : ℝ, M < m → ∀ ρ, IsMinimizer α m ρ →
    ∃ (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ), ρ =ᵐ[volume] (Metric.ball c r).indicator 1

local notation "E" => EuclideanSpace ℝ (Fin 3)
open Metric Set
open scoped RealInnerProductSpace

private noncomputable def V : ℝ := volume.real (ball (0 : E) 1)

private theorem vpos : 0 < V :=
  ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne

private structure Density (f : E → ℝ) : Prop where
  meas : Measurable f
  pos : ∀ x, 0 ≤ f x
  cap : ∀ x, f x ≤ 1
  int : Integrable f
  mass : ∫ x, f x = V

private noncomputable def B (c : E) : E → ℝ := (ball c 1).indicator 1

private theorem bd (c : E) : Density (B c) where
  meas := measurable_one.indicator isOpen_ball.measurableSet
  pos x := indicator_nonneg (fun _ _ => zero_le_one) x
  cap x := by simp [B, indicator]; split <;> simp
  int := (integrable_indicator_iff isOpen_ball.measurableSet).2
    (integrableOn_const (measure_ball_lt_top.ne))
  mass := by
    rw [B, integral_indicator_one isOpen_ball.measurableSet, V, measureReal_def,
      measureReal_def, Measure.addHaar_ball_center]

private noncomputable def s (x : E) : ℝ :=
  (ball (0 : E) 1).indicator (fun y => (‖y‖⁻¹) ^ 2) x

private theorem si : Integrable s := by
  apply (integrable_indicator_iff isOpen_ball.measurableSet).2
  apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by simp)
  · norm_num
  · filter_upwards with z
    simp [Real.rpow_neg (norm_nonneg _), inv_pow]
  · exact (measurable_id.norm.inv.pow_const 2).aestronglyMeasurable

private noncomputable def S (d : ℝ) := 1 + (d⁻¹) ^ 2

private theorem sp (d : ℝ) : 1 ≤ S d := le_add_of_nonneg_right (sq_nonneg _)

private theorem sinv (d : ℝ) : d⁻¹ ≤ S d := by
  unfold S
  nlinarith [sq_nonneg (d⁻¹ - 1)]

private noncomputable def C := 2 * V + ∫ x, s x

private theorem cp : 0 < C := by
  have : 0 ≤ ∫ x, s x := integral_nonneg fun _ => indicator_nonneg (fun _ _ => sq_nonneg _) _
  unfold C
  have := vpos
  positivity

variable {f g : E → ℝ}

private theorem Density.weight (hf : Density f) (x : E) :
    Integrable (fun y => f y * S (dist x y)) ∧ ∫ y, f y * S (dist x y) ≤ C := by
  have hi := (hf.int.const_mul 2).add (si.comp_sub_right x)
  have hm : Measurable (fun y => f y * S (dist x y)) := by
    unfold S
    have := hf.meas
    fun_prop
  have hb : ∀ y, ‖f y * S (dist x y)‖ ≤ 2 * f y + s (y - x) := by
    intro y
    have h := hf.pos y
    rw [Real.norm_of_nonneg (mul_nonneg h (zero_le_one.trans (sp _))), dist_comm,
      dist_eq_norm, s, S]
    by_cases hy : y - x ∈ ball (0 : E) 1
    · rw [indicator_of_mem hy]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hf.cap y)) (sq_nonneg ‖y - x‖⁻¹)]
    · rw [indicator_of_notMem hy]
      have hy' : 1 ≤ ‖y - x‖ := by simpa [mem_ball_zero_iff] using hy
      nlinarith [mul_le_mul_of_nonneg_left
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hy') (n := 2)) h]
  refine ⟨hi.mono' hm.aestronglyMeasurable (.of_forall hb), ?_⟩
  refine (Real.le_norm_self _).trans ((norm_integral_le_of_norm_le hi (.of_forall hb)).trans ?_)
  change ∫ y, 2 * f y + s (y - x) ≤ C
  rw [integral_add (hf.int.const_mul 2) (si.comp_sub_right x), integral_const_mul, hf.mass,
    integral_sub_right_eq_self]
  exact le_rfl

-- The weight S controls both the inverse distance and its derivative away from zero.
-- The bound on its potential lets us use real integrals U and J and interchange variables.
private structure Good (k : ℝ → ℝ) : Prop where
  meas : Measurable k
  bd : ∃ a : ℝ, 0 ≤ a ∧ ∀ d, 0 ≤ d → |k d| ≤ a * S d

private noncomputable def U (k : ℝ → ℝ) (f : E → ℝ) (x : E) :=
  ∫ y, f y * k (dist x y)

private noncomputable def J (k : ℝ → ℝ) (f g : E → ℝ) :=
  ∫ x, f x * U k g x

variable {k l : ℝ → ℝ}

private theorem Good.row (h : Good k) (hf : Density f) (x : E) :
    Integrable (fun y => f y * k (dist x y)) := by
  obtain ⟨a, _, ha⟩ := h.bd
  have := hf.meas
  have := h.meas
  apply ((hf.weight x).1.const_mul a).mono' (by fun_prop)
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.pos y), mul_left_comm a]
  exact mul_le_mul_of_nonneg_left (ha _ dist_nonneg) (hf.pos y)

private theorem Good.prod (h : Good k) (hf : Density f) (hg : Density g) :
    Integrable (fun p : E × E => f p.1 * (g p.2 * k (dist p.1 p.2)))
      (volume.prod volume) := by
  have := hf.meas
  have := hg.meas
  have := h.meas
  have hm : Measurable (fun p : E × E => f p.1 * (g p.2 * k (dist p.1 p.2))) := by fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  refine ⟨.of_forall fun x => (h.row hg x).const_mul (f x), ?_⟩
  obtain ⟨a, ha, hb⟩ := h.bd
  apply (hf.int.mul_const (a * C)).mono' hm.aestronglyMeasurable.norm.integral_prod_right'
  filter_upwards with x
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp_rw [norm_mul (f x), Real.norm_of_nonneg (hf.pos x), integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (hf.pos x)
  refine (integral_mono ((h.row hg x).norm) ((hg.weight x).1.const_mul a) ?_).trans ?_
  · intro y
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.pos y)]
    rw [mul_left_comm a]
    exact mul_le_mul_of_nonneg_left (hb _ dist_nonneg) (hg.pos y)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hg.weight x).2 ha

private theorem Good.outer (h : Good k) (hf : Density f) (hg : Density g) :
    Integrable (fun x => f x * U k g x) := by
  simpa only [integral_const_mul, U] using (h.prod hf hg).integral_prod_left

private theorem Good.swap (h : Good k) (hf : Density f) (hg : Density g) :
    J k f g = J k g f := by
  have hh := integral_integral_swap (f := fun x y => f x * (g y * k (dist x y))) (h.prod hf hg)
  simp_rw [integral_const_mul] at hh
  refine hh.trans ?_
  apply integral_congr_ae
  filter_upwards with y
  rw [U, ← integral_const_mul]
  simp_rw [dist_comm y, mul_left_comm (g y)]

private theorem gb {a : ℝ} (hm : Measurable k) (ha : 0 ≤ a)
    (hb : ∀ d, 0 ≤ d → |k d| ≤ a) : Good k :=
  ⟨hm, a, ha, fun d hd => (hb d hd).trans (le_mul_of_one_le_right ha (sp _))⟩

private theorem gi : Good (fun d => d⁻¹) :=
  ⟨measurable_inv, 1, zero_le_one, fun d hd => by
    rw [one_mul, abs_of_nonneg (inv_nonneg.mpr hd)]
    exact sinv _⟩

private theorem off (x : E) : ∀ᵐ y : E, x ≠ y := by
  rw [ae_iff]
  simp

private theorem ib (hf : Density f) (x : E) :
    U (fun d => d⁻¹) f x ≤ C :=
  (integral_mono (gi.row hf x) (hf.weight x).1 fun y =>
    mul_le_mul_of_nonneg_left (sinv _) (hf.pos y)).trans (hf.weight x).2

private theorem lip {a : ℝ} (h : Good k) (hf : Density f) (ha : 0 ≤ a)
    (hl : ∀ r t : ℝ, 0 < r → 0 < t →
      k r - k t ≤ a * |r - t| * (S r + S t)) (x z : E) :
    U k f x - U k f z ≤ a * dist x z * (2 * C) := by
  rw [U, U, ← integral_sub (h.row hf x) (h.row hf z)]
  have h1 := hf.weight x
  have h2 := hf.weight z
  refine (integral_mono_ae ((h.row hf x).sub (h.row hf z))
    ((h1.1.add h2.1).const_mul (a * dist x z)) ?_).trans ?_
  · filter_upwards [off x, off z] with y hxy hzy
    simp only [Pi.sub_apply, Pi.add_apply, ← mul_sub, ← mul_add]
    rw [mul_left_comm (a * dist x z)]
    apply mul_le_mul_of_nonneg_left _ (hf.pos _)
    exact (hl _ _ (dist_pos.mpr hxy) (dist_pos.mpr hzy)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_dist_sub_le x z y) ha)
        (add_nonneg (zero_le_one.trans (sp _)) (zero_le_one.trans (sp _))))
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add h1.1 h2.1, two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add h1.2 h2.2) (by positivity)

private theorem ilip (r t : ℝ) (hr : 0 < r) (ht : 0 < t) :
    r⁻¹ - t⁻¹ ≤ 1 * |r - t| * (S r + S t) := by
  rw [one_mul]
  calc
    _ = (t - r) * (r⁻¹ * t⁻¹) := by field_simp
    _ ≤ _ := by
      apply mul_le_mul ((le_abs_self _).trans_eq (abs_sub_comm t r)) _ (by positivity)
        (abs_nonneg _)
      unfold S
      nlinarith [sq_nonneg (r⁻¹ - t⁻¹)]

private noncomputable def br (c : E) (r : ℝ) : E → ℝ := (ball c r).indicator 1

private theorem scaleRow (c x : E) {r : ℝ} (hr : 0 < r) :
    Integrable (fun y => br c r y * (dist x y)⁻¹) ∧
    U (fun d => d⁻¹) (br c r) x =
      r ^ 2 * U (fun d => d⁻¹) (B 0) (r⁻¹ • (x - c)) := by
  let F (y : E) := br c r y * (dist x y)⁻¹
  have he : (fun y => F (r • y + c)) =
      fun y => r⁻¹ * (B 0 y * (dist (r⁻¹ • (x - c)) y)⁻¹) := by
    funext y
    have hd : dist x (r • y + c) = r * dist (r⁻¹ • (x - c)) y := by
      rw [dist_eq_norm, dist_eq_norm, ← Real.norm_of_nonneg hr.le, ← norm_smul,
        Real.norm_of_nonneg hr.le,
        smul_sub, smul_inv_smul₀ hr.ne', add_comm (r • y), ← sub_sub]
    have hb : br c r (r • y + c) = B 0 y := by
      simp [br, B, indicator, dist_eq_norm, norm_smul, abs_of_pos hr,
        mul_lt_iff_lt_one_right hr]
    unfold F
    rw [hd, hb, mul_inv]
    ring
  have hi : Integrable (fun y => F (r • y + c)) := he.symm ▸
    (gi.row (bd 0) (r⁻¹ • (x - c))).const_mul r⁻¹
  have hh := Measure.integral_comp_smul_of_nonneg volume (fun y => F (y + c)) r (hR := hr.le)
  rw [he, integral_const_mul, integral_add_right_eq_self, finrank_euclideanSpace_fin,
    smul_eq_mul] at hh
  constructor
  · have ht := (integrable_comp_smul_iff volume (fun y => F (y + c)) hr.ne').mp hi
    simpa [F] using ht.comp_sub_right c
  · change ∫ y, F y = _
    unfold U
    field_simp at hh
    simpa only [one_div, div_eq_mul_inv, one_mul] using hh.symm

-- Weight the discrepancy from the unit ball by the distance to its boundary, capped at one.
-- On a narrow shell, subtract the potentials of two dilates of the same ball.
private noncomputable def D (c x : E) := min 1 |dist x c - 1|

private theorem dp (c x : E) : 0 ≤ D c x := le_min zero_le_one (abs_nonneg _)

private theorem dpos (c : E) : ∀ᵐ x, 0 < D c x := by
  have h : ∀ᵐ x, x ∉ sphere c 1 := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_mem_eq]
    exact volume.addHaar_sphere c 1
  filter_upwards [h] with x hx
  exact lt_min zero_lt_one (abs_pos.mpr (sub_ne_zero.mpr hx))

private theorem shell (c x : E) {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 4)
    (hx : dist x c ≤ 2) :
    U (fun d => d⁻¹) (br c (1 + 2*t)) x - U (fun d => d⁻¹) (br c (1 - 2*t)) x ≤
      24 * C * t := by
  let r := 1 + 2*t
  let q := 1 - 2*t
  have hr : 0 < r := by unfold r; linarith
  have hq : 0 < q := by unfold q; linarith
  have hqr : q < r := by unfold q r; linarith
  rw [(scaleRow c x hr).2, (scaleRow c x hq).2]
  let z := r⁻¹ • (x - c)
  let w := q⁻¹ • (x - c)
  have hw : q^2 * dist z w ≤ 8*t := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr (inv_lt_inv₀ hr hq |>.mpr hqr))]
    rw [dist_eq_norm] at hx
    have he : q^2 * (-(r⁻¹ - q⁻¹) * ‖x - c‖) = 4*t * (q * ‖x - c‖) / r := by
      field_simp
      unfold r q
      ring
    rw [he, div_le_iff₀ hr]
    nlinarith [mul_le_mul_of_nonneg_left hx hq.le, mul_pos (sub_pos.mpr hqr) ht,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hq.le) ht.le]
  have he : r ^ 2 - q ^ 2 = 8*t := by unfold r q; ring
  have hb := mul_le_mul_of_nonneg_left (ib (bd 0) z) (show 0 ≤ r^2 - q^2 by nlinarith)
  have hh := mul_le_mul_of_nonneg_left (lip gi (bd 0) zero_le_one ilip z w) (sq_nonneg q)
  change r ^ 2 * U _ _ z - q ^ 2 * U _ _ w ≤ _
  rw [he] at hb
  nlinarith only [hb, hh, mul_le_mul_of_nonneg_right hw cp.le,
    congrArg (· * U (fun d => d⁻¹) (B 0) z) he]

private noncomputable def F (f : E → ℝ) (c x : E) := |f x - B c x|

private theorem fc (hf : Density f) (c x : E) : F f c x ≤ 1 :=
  abs_le.mpr ⟨by linarith [hf.pos x, (bd c).cap x], by linarith [hf.cap x, (bd c).pos x]⟩

private theorem fsum (hf : Density f) (c x : E) : F f c x ≤ f x + B c x :=
  abs_le.mpr ⟨by linarith [hf.pos x], by linarith [(bd c).pos x]⟩

-- Order each pair by boundary distance. For fixed x the inner integral is then over a
-- shell of width controlled by D c x, which gives the factor needed in L.
private noncomputable def T (f : E → ℝ) (c x y : E) :=
  if D c y ≤ D c x then F f c y * (dist x y)⁻¹ else 0

private theorem tbound (hf : Density f) (c x : E) (hx : 0 < D c x) :
    ∫ y, T f c x y ≤ 24 * C * D c x := by
  have hn : ∀ y, 0 ≤ T f c x y := by
    intro y
    unfold T F
    split <;> positivity
  by_cases h : D c x < 1 / 4
  · let t := D c x
    have h' : |dist x c - 1| = t := (min_eq_right (by
      by_contra! hh
      simp [D, min_eq_left hh.le] at h
      linarith)).symm
    have h1 := (scaleRow c x (show 0 < 1 + 2*t by change 0 < 1 + 2*D c x; linarith)).1
    have h2 := (scaleRow c x (show 0 < 1 - 2*t by change 0 < 1 - 2*D c x; linarith)).1
    refine (integral_mono_of_nonneg (.of_forall hn) (h1.sub h2) (.of_forall fun y => ?_)).trans ?_
    · simp only [Pi.sub_apply, ← sub_mul, T]
      split
      next hy =>
        have hy' : |dist y c - 1| ≤ t := (min_le_iff.mp hy).resolve_left (by linarith)
        obtain ⟨h3, h4⟩ := abs_le.mp hy'
        have h5 : y ∈ ball c (1 + 2*t) := mem_ball.mpr (by unfold t at *; linarith)
        have h6 : y ∉ ball c (1 - 2*t) := mt mem_ball.mp (by unfold t at *; linarith)
        rw [br, br, indicator_of_mem h5, indicator_of_notMem h6, sub_zero]
        exact mul_le_mul_of_nonneg_right (fc hf c y) (by positivity)
      next =>
        refine mul_nonneg (sub_nonneg.mpr ?_) (by positivity)
        unfold br
        by_cases hy : y ∈ ball c (1 - 2*t)
        · have hy' : y ∈ ball c (1 + 2*t) :=
            ball_subset_ball (by unfold t; linarith) hy
          rw [indicator_of_mem hy, indicator_of_mem hy']
        · rw [indicator_of_notMem hy]
          exact indicator_nonneg (fun _ _ => zero_le_one) y
    · simp only [Pi.sub_apply, integral_sub h1 h2]
      exact shell c x hx h (by unfold t at h'; linarith [le_abs_self (dist x c - 1)])
  · refine (integral_mono_of_nonneg (.of_forall hn)
      ((gi.row hf x).add (gi.row (bd c) x)) (.of_forall fun y => ?_)).trans ?_
    · simp only [Pi.add_apply, ← add_mul, T]
      split
      · exact mul_le_mul_of_nonneg_right (fsum hf c y) (by positivity)
      · exact mul_nonneg (add_nonneg (hf.pos y) ((bd c).pos y)) (by positivity)
    · simp only [Pi.add_apply, integral_add (gi.row hf x) (gi.row (bd c) x)]
      exact (add_le_add (ib hf x) (ib (bd c) x)).trans (by nlinarith [cp])

private noncomputable def L (f : E → ℝ) (c : E) := ∫ x, F f c x * D c x

private theorem li (hf : Density f) (c : E) : Integrable (fun x => F f c x * D c x) := by
  refine (hf.int.sub (bd c).int).abs.mul_bdd (c := 1) ?_ (.of_forall fun x => ?_)
  · unfold D
    fun_prop
  · rw [Real.norm_of_nonneg (dp c x)]
    exact min_le_left _ _

private noncomputable def H (f : E → ℝ) (c : E) (p : E × E) :=
  F f c p.1 * T f c p.1 p.2

private theorem hi (hf : Density f) (c : E) :
    Integrable (H f c) (volume.prod volume) ∧
      ∫ p, H f c p ∂volume.prod volume ≤ 24 * C * L f c := by
  have hm : Measurable (H f c) := by
    have := hf.meas
    have := (bd c).meas
    unfold H F T D
    apply Measurable.mul (by fun_prop)
    apply Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) _ measurable_const
    unfold F
    fun_prop
  have hn : ∀ p, 0 ≤ H f c p := by
    intro p
    unfold H T F
    split <;> positivity
  have h1 := ((gi.prod hf hf).add (gi.prod hf (bd c))).add
    ((gi.prod (bd c) hf).add (gi.prod (bd c) (bd c)))
  have h2 : Integrable (H f c) (volume.prod volume) := by
    apply h1.mono' hm.aestronglyMeasurable
    filter_upwards with p
    rw [Real.norm_of_nonneg (hn p)]
    simp only [H, T, Pi.add_apply, ← mul_add, ← add_mul]
    split
    · exact mul_le_mul (fsum hf c p.1)
        (mul_le_mul_of_nonneg_right (fsum hf c p.2) (by positivity))
        (mul_nonneg (abs_nonneg _) (by positivity))
        (add_nonneg (hf.pos _) ((bd c).pos _))
    · rw [mul_zero]
      exact mul_nonneg (add_nonneg (hf.pos _) ((bd c).pos _))
        (mul_nonneg (add_nonneg (hf.pos _) ((bd c).pos _)) (by positivity))
  refine ⟨h2, ?_⟩
  rw [integral_prod _ h2, L, ← integral_const_mul]
  apply integral_mono_ae h2.integral_prod_left ((li hf c).const_mul _)
  filter_upwards [dpos c] with x hx
  simp only [H, integral_const_mul]
  rw [mul_left_comm (24 * C)]
  exact mul_le_mul_of_nonneg_left (tbound hf c x hx) (abs_nonneg _)

private noncomputable def P (k : ℝ → ℝ) (f g : E → ℝ) (p : E × E) :=
  f p.1 * (g p.2 * k (dist p.1 p.2))

private theorem pe (h : Good k) (hf : Density f) (hg : Density g) :
    ∫ p, P k f g p ∂volume.prod volume = J k f g := by
  rw [integral_prod (P k f g) (h.prod hf hg)]
  simp only [P, J, U, integral_const_mul]

private theorem quad (h : Good k) (hf : Density f) (c : E) {a : ℝ} (ha : 0 ≤ a)
    (hb : ∀ d, 0 < d → |k d| ≤ a * d⁻¹) :
    2 * J k f (B c) - J k f f - J k (B c) (B c) ≤ 48 * a * C * L f c := by
  have h1 := h.prod hf (bd c)
  have h2 := h.prod (bd c) hf
  have h3 := h.prod hf hf
  have h4 := h.prod (bd c) (bd c)
  have hh := hi hf c
  have hs := hh.1.swap
  have ht : ∫ p, P k f (B c) p + P k (B c) f p - P k f f p - P k (B c) (B c) p
      ∂volume.prod volume ≤ ∫ p, a * (H f c p + H f c p.swap) ∂volume.prod volume := by
    apply integral_mono_ae (((h1.add h2).sub h3).sub h4) ((hh.1.add hs).const_mul a)
    have hne : ∀ᵐ p : E × E ∂volume.prod volume, p.1 ≠ p.2 := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
      exact .of_forall off
    filter_upwards [hne] with ⟨x,y⟩ hxy
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, H, Prod.swap_prod_mk]
    calc
      _ = -((f x - B c x) * (f y - B c y) * k (dist x y)) := by ring
      _ ≤ _ := neg_le_abs _
      _ ≤ F f c x * F f c y * (a * (dist x y)⁻¹) := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hb _ (dist_pos.mpr hxy)) (by positivity)
      _ ≤ _ := by
        simp only [T, dist_comm y x]
        have hfx : 0 ≤ F f c x := abs_nonneg _
        have hfy : 0 ≤ F f c y := abs_nonneg _
        have hh' : 0 ≤ a * F f c x * F f c y * (dist x y)⁻¹ := by positivity
        split_ifs <;> linarith
  have hp : ∀ u v, Density u → Density v → Integrable (P k u v) (volume.prod volume) :=
    fun _ _ => h.prod
  have i := hp f (B c) hf (bd c)
  have j := hp (B c) f (bd c) hf
  have m := hp f f hf hf
  have ij : Integrable (fun p => P k f (B c) p + P k (B c) f p)
      (volume.prod volume) := i.add j
  have ijm : Integrable (fun p => P k f (B c) p + P k (B c) f p - P k f f p)
      (volume.prod volume) := ij.sub m
  have is : Integrable (fun p => H f c p.swap) (volume.prod volume) := hs
  rw [integral_sub ijm (hp _ _ (bd c) (bd c)), integral_sub ij m,
    integral_add i j, pe h hf (bd c), pe h (bd c) hf, pe h hf hf, pe h (bd c) (bd c),
    h.swap (bd c) hf, integral_const_mul, integral_add hh.1 is] at ht
  rw [integral_prod_swap (H f c)] at ht
  linarith [mul_le_mul_of_nonneg_left hh.2 ha]

private theorem radial (k : ℝ → ℝ) (c : E) {x z : E} (he : dist x c = dist z c) :
    U k (B c) x = U k (B c) z := by
  rw [dist_eq_norm, dist_eq_norm] at he
  let e := (ℝ ∙ ((x - c) - (z - c)))ᗮ.reflection
  have he' : e (x - c) = z - c := Submodule.reflection_sub he
  let G (w : E) (y : E) := B c (y + c) * k (dist w (y + c))
  have hg (w : E) : U k (B c) w = ∫ y, G w y :=
    (integral_add_right_eq_self (fun y => B c y * k (dist w y)) c).symm
  rw [hg, hg, ← e.measurePreserving.integral_comp
    e.toMeasurableEquiv.measurableEmbedding (G z)]
  apply integral_congr_ae
  filter_upwards with y
  have hd : dist x (y + c) = dist z (e y + c) := by
    simpa [he', dist_eq_norm, sub_sub, add_comm] using (e.dist_map (x - c) y).symm
  unfold G
  rw [hd]
  simp [B, indicator, dist_eq_norm]

private theorem dir (c x : E) : ∃ y : E, dist y c = 1 ∧ dist x y = |dist x c - 1| := by
  by_cases hx : x = c
  · subst x
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨‖v‖⁻¹ • v + c, ?_, ?_⟩
    · simp [dist_eq_norm, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    · rw [dist_comm]
      simp [dist_eq_norm, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  refine ⟨‖x - c‖⁻¹ • (x - c) + c, ?_, ?_⟩
  · simp [dist_eq_norm, norm_smul, inv_mul_cancel₀ hn]
  · rw [dist_eq_norm, dist_eq_norm, add_comm _ c, ← sub_sub, ← one_smul ℝ (x - c)]
    simp only [one_smul]
    rw [show x - c - ‖x - c‖⁻¹ • (x - c) = (1 - ‖x - c‖⁻¹) • (x - c) by
      rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
    conv_lhs => rhs; rw [← abs_norm (x - c)]
    rw [← abs_mul, sub_mul, one_mul, inv_mul_cancel₀ hn]

-- Expand around the ball. The quadratic term is controlled by the shell estimate.
-- In the linear term, equal masses let us subtract the potential on the unit sphere.
private theorem err (h : Good k) (hf : Density f) (c : E) {a : ℝ} (ha : 0 ≤ a)
    (hb : ∀ d, 0 < d → |k d| ≤ a * d⁻¹)
    (hl : ∀ r t : ℝ, 0 < r → 0 < t → k r - k t ≤ a * |r - t| * (S r + S t)) :
    J k (B c) (B c) - J k f f ≤ 52 * a * C * L f c := by
  obtain ⟨z,hz,_⟩ := dir c c
  let b := U k (B c) z
  have hb' (x : E) : |U k (B c) x| ≤ a * C := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((gi.row (bd c) x).const_mul a) ?_).trans ?_
    · filter_upwards [off x] with y hxy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((bd c).pos y), mul_left_comm a]
      exact mul_le_mul_of_nonneg_left (hb _ (dist_pos.mpr hxy)) ((bd c).pos y)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (ib (bd c) x) ha
  have hu (x : E) : |U k (B c) x - b| ≤ 2 * a * C * D c x := by
    unfold D
    rcases le_total 1 |dist x c - 1| with hx|hx
    · rw [min_eq_left hx, mul_one]
      exact (abs_sub _ _).trans (by unfold b; linarith [hb' x, hb' z])
    obtain ⟨y,hy,hd⟩ := dir c x
    unfold b
    rw [min_eq_right hx, ← radial k c (hy.trans hz.symm), ← hd]
    have hyx := lip h (bd c) ha hl y x
    rw [dist_comm y x] at hyx
    exact abs_le.mpr ⟨by linarith, by linarith [lip h (bd c) ha hl x y]⟩
  have i := h.outer (bd c) (bd c)
  have j := h.outer hf (bd c)
  have m := ((bd c).int.sub hf.int).mul_const b
  have hq : J k (B c) (B c) - J k f (B c) ≤ 2 * a * C * L f c := by
    have hz' : ∫ x, (B c x - f x) * b = 0 := by
      rw [integral_mul_const, integral_sub (bd c).int hf.int, hf.mass, (bd c).mass]
      ring
    rw [J, J, ← integral_sub i j, ← sub_zero (∫ x, _), ← hz', L, ← integral_const_mul]
    rw [← integral_sub (f := fun x => B c x * U k (B c) x - f x * U k (B c) x)
      (g := fun x => (B c x - f x) * b) (i.sub j) m]
    apply integral_mono ((i.sub j).sub m) ((li hf c).const_mul _)
    intro x
    simp only [Pi.sub_apply, ← sub_mul, ← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm (B c x), mul_left_comm (2 * a * C)]
    exact mul_le_mul_of_nonneg_left (hu x) (abs_nonneg _)
  linarith [quad h hf c ha hb]

open MathlibExt.Analysis.InnerProductSpace.ConvexProjection

-- Project onto a ball of radius ten before taking the barycenter. Its diameter matches
-- the cutoff in Q, so the projected variance gives a lower bound without moment assumptions.
private noncomputable def Q (d : ℝ) := min (d^2) 400

private theorem qg : Good Q :=
  gb (a := 400) (by unfold Q; fun_prop) (by norm_num) fun d _ => by
    rw [abs_of_nonneg (show 0 ≤ Q d by unfold Q; positivity)]
    exact min_le_right _ _

private theorem variance (hf : Density f) (p : E → E) (hp : Measurable p)
    (hb : ∀ x, ‖p x‖ ≤ 20) :
    (∫ x, f x * ∫ y, f y * dist (p x) (p y) ^ 2) =
      2 * V * (∫ x, f x * ‖p x‖ ^ 2) - 2 * ‖∫ x, f x • p x‖ ^ 2 := by
  have hf' := hf.meas
  have hi : Integrable (fun x => f x • p x) := by
    apply (hf.int.mul_const 20).mono' (by fun_prop)
    filter_upwards with x
    rw [norm_smul, Real.norm_of_nonneg (hf.pos _)]
    exact mul_le_mul_of_nonneg_left (hb _) (hf.pos _)
  have hj : Integrable (fun x => f x * ‖p x‖ ^ 2) := by
    refine hf.int.mul_bdd (c := 400) (by fun_prop) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [hb x, norm_nonneg (p x)]
  let z := ∫ x, f x • p x
  have hk (v : E) : Integrable (fun x => ⟪v, f x • p x⟫) :=
    (innerSL ℝ v).integrable_comp hi
  have he (v : E) : ∫ x, ⟪v, f x • p x⟫ = ⟪v, z⟫ :=
    (innerSL ℝ v).integral_comp_comm hi
  let A := ∫ x, f x * ‖p x‖ ^ 2
  have hr (x : E) : f x * (∫ y, f y * dist (p x) (p y) ^ 2) =
      f x * ‖p x‖ ^ 2 * V - 2 * ⟪z, f x • p x⟫ + f x * A := by
    have ht : Integrable (fun y => f y * ‖p x‖ ^ 2 - 2 * ⟪p x, f y • p y⟫) :=
      (hf.int.mul_const _).sub ((hk _).const_mul _)
    have ht' (y : E) : f y * dist (p x) (p y) ^ 2 =
        f y * ‖p x‖ ^ 2 - 2 * ⟪p x, f y • p y⟫ + f y * ‖p y‖ ^ 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, real_inner_smul_right]
      ring
    simp_rw [ht']
    rw [integral_add ht hj, integral_sub (hf.int.mul_const _) ((hk _).const_mul _),
      integral_mul_const, hf.mass, integral_const_mul, he, real_inner_smul_right,
      real_inner_comm (p x)]
    unfold A
    ring
  have ht : Integrable (fun x => f x * ‖p x‖ ^ 2 * V - 2 * ⟪z, f x • p x⟫) :=
    (hj.mul_const _).sub ((hk _).const_mul _)
  simp_rw [hr]
  rw [integral_add ht (hf.int.mul_const A),
    integral_sub (hj.mul_const _) ((hk _).const_mul _), integral_mul_const,
    integral_const_mul, he, real_inner_self_eq_norm_sq, integral_mul_const, hf.mass]
  unfold A z
  ring

private theorem rigidity (hf : Density f) (c : E) (hl : L f c ≤ 0) : f =ᵐ[volume] B c := by
  have hh : 0 ≤ᵐ[volume] fun x => F f c x * D c x :=
    .of_forall fun x => mul_nonneg (abs_nonneg _) (dp _ _)
  have he := (integral_eq_zero_iff_of_nonneg_ae hh (li hf c)).mp
    (le_antisymm hl (integral_nonneg_of_ae hh))
  filter_upwards [he, dpos c] with x hx hx'
  exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hx'.ne'))

private theorem vbound (hf : Density f) (p : E → E) (hp : Measurable p)
    (hb : ∀ x, ‖p x‖ ≤ 20) (hd : ∀ x y, dist (p x) (p y) ^ 2 ≤ Q (dist x y)) :
    2 * V * (∫ x, f x * ‖p x‖ ^ 2) - 2 * ‖∫ x, f x • p x‖ ^ 2 ≤ J Q f f := by
  rw [← variance hf p hp hb]
  refine integral_mono_of_nonneg ?_ (qg.outer hf hf) ?_
  · exact .of_forall fun x => mul_nonneg (hf.pos x)
      (integral_nonneg fun y => mul_nonneg (hf.pos y) (sq_nonneg _))
  filter_upwards with x
  apply mul_le_mul_of_nonneg_left _ (hf.pos x)
  exact integral_mono_of_nonneg (.of_forall fun y => mul_nonneg (hf.pos y) (sq_nonneg _))
    (qg.row hf x) (.of_forall fun y => mul_le_mul_of_nonneg_left (hd x y) (hf.pos y))

private theorem bUpper (c : E) (p : E → E) (hp : Measurable p) (hb : ∀ x, ‖p x‖ ≤ 20)
    (he : ∀ x, dist x c < 1 → p x = x - c) :
    J Q (B c) (B c) ≤ 2 * V * (∫ x, B c x * ‖p x‖ ^ 2) := by
  refine le_trans (b := 2 * V * (∫ x, B c x * ‖p x‖ ^ 2) - 2 * ‖∫ x, B c x • p x‖ ^ 2)
    ?_ (sub_le_self _ (by positivity))
  rw [← variance (bd c) p hp hb]
  refine le_of_eq (integral_congr_ae (.of_forall fun x => ?_))
  by_cases hx : dist x c < 1
  · apply congrArg (B c x * ·)
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : dist y c < 1
    · have ht := dist_triangle_right x y c
      rw [he _ hx, he _ hy, dist_sub_right, Q, min_eq_left]
      nlinarith [dist_nonneg (x := x) (y := y)]
    · rw [B, indicator_of_notMem (mt mem_ball.mp hy), zero_mul, zero_mul]
  · simp only [B, indicator_of_notMem (mt mem_ball.mp hx), zero_mul]

private theorem moment (hf : Density f) (c : E) (p : E → E) (hp : Measurable p)
    (hb : ∀ x, ‖p x‖ ≤ 20) (he : ∀ x, dist x c < 2 → p x = x - c)
    (ho : ∀ x, 2 ≤ dist x c → 2 ≤ ‖p x‖) :
    L f c + (∫ x, B c x * ‖p x‖ ^ 2) ≤ ∫ x, f x * ‖p x‖ ^ 2 := by
  have hi {g} (hg : Density g) : Integrable (fun x => g x * ‖p x‖ ^ 2) := by
    refine hg.int.mul_bdd (c := 400) (by fun_prop) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [hb x, norm_nonneg (p x)]
  have h : L f c ≤ (∫ x, f x * ‖p x‖ ^ 2) - (∫ x, B c x * ‖p x‖ ^ 2) -
      ((∫ x, f x) - ∫ x, B c x) := by
    rw [← integral_sub (hi hf) (hi (bd c)), ← integral_sub hf.int (bd c).int,
      ← integral_sub (f := fun x => f x * ‖p x‖ ^ 2 - B c x * ‖p x‖ ^ 2)
        (g := fun x => f x - B c x) ((hi hf).sub (hi (bd c))) (hf.int.sub (bd c).int)]
    apply integral_mono (li hf c) (((hi hf).sub (hi (bd c))).sub (hf.int.sub (bd c).int))
    intro x
    simp only [Pi.sub_apply, F, D]
    by_cases hx : dist x c < 1
    · have hle : f x ≤ B c x := by rw [B, indicator_of_mem (mem_ball.mpr hx)]; exact hf.cap x
      rw [abs_of_nonpos (sub_nonpos.mpr hle), he x (by linarith), ← dist_eq_norm]
      have hh : min 1 |dist x c - 1| ≤ 1 - dist x c ^ 2 := by
        refine (min_le_right _ _).trans ?_
        rw [abs_of_neg (sub_neg.mpr hx)]
        nlinarith [dist_nonneg (x := x) (y := c)]
      nlinarith [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hle)]
    · have hle : B c x ≤ f x := by
        rw [B, indicator_of_notMem (mt mem_ball.mp hx)]
        exact hf.pos x
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      have hh : min 1 |dist x c - 1| ≤ ‖p x‖ ^ 2 - 1 := by
        rcases lt_or_ge (dist x c) 2 with h2|h2
        · rw [he x h2, ← dist_eq_norm, abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hx))]
          exact (min_le_right _ _).trans (by nlinarith)
        · exact (min_le_left _ _).trans (by nlinarith [ho x h2])
      nlinarith [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hle)]
  rw [hf.mass, (bd c).mass] at h
  linarith

private theorem project (a : E) :
    ∃ p : E → E, p a = a ∧ Measurable p ∧ (∀ x, dist (p x) a ≤ 10) ∧
      (∀ x, p x = x ∨ dist (p x) a = 10) ∧
      (∀ x y, dist (p x) (p y) ^ 2 ≤ Q (dist x y)) := by
  let K := closedBall a 10
  have hn : K.Nonempty := ⟨a, mem_closedBall_self (by norm_num)⟩
  have hcl : IsComplete K := isClosed_closedBall.isComplete
  have hv : Convex ℝ K := convex_closedBall _ _
  let p := convexProjection K
  have hl := lipschitzWith_convexProjection hn hcl hv
  have hm (x : E) : dist (p x) a ≤ 10 := convexProjection_mem hn hcl hv x
  refine ⟨p, convexProjection_eq_self_of_mem hn hcl hv (mem_closedBall_self (by norm_num)),
    hl.continuous.measurable, hm, ?_, ?_⟩
  · intro x
    by_cases hx : p x = x
    · exact Or.inl hx
    right
    refine le_antisymm (hm _) (le_of_not_gt fun hh => ?_)
    let t := (10 - dist (p x) a) / ‖x - p x‖
    have hd := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hx))
    have ht : 0 < t := div_pos (by linarith) hd
    have hw : p x + t • (x - p x) ∈ K := by
      apply mem_closedBall.mpr
      refine (dist_triangle _ (p x) _).trans ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      unfold t
      rw [div_mul_cancel₀ _ hd.ne']
      linarith
    have h := convexProjection_variational hn hcl hv x _ hw
    change ⟪x - p x, p x + t • (x - p x) - p x⟫ ≤ 0 at h
    rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
    exact (not_lt_of_ge h) (by positivity)
  · intro x y
    have h : dist (p x) (p y) ≤ dist x y := by simpa using hl.dist_le_mul x y
    have ht : dist (p x) (p y) ≤ 20 := by linarith [dist_triangle_right (p x) (p y) a, hm x, hm y]
    have hh := dist_nonneg (x := p x) (y := p y)
    exact le_min (by nlinarith) (by nlinarith)

private theorem projectCenter (hf : Density f) (a : E) (ha : U Q f a ≤ 5 * V) :
    ∃ c : E, 2 * V * L f c + J Q (B c) (B c) ≤ J Q f f := by
  obtain ⟨p,hpa,hp,hb,he,hd⟩ := project a
  have hm := hf.meas
  let u (x : E) := f x • (p x - a)
  have hi : Integrable u := by
    apply (hf.int.mul_const 10).mono' (by unfold u; fun_prop)
    filter_upwards with x
    rw [show u x = _ from rfl, norm_smul, Real.norm_of_nonneg (hf.pos _), ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hb _) (hf.pos _)
  let z := V⁻¹ • ∫ x, u x
  have hv := vpos
  have hz : ‖z‖ ≤ 6 := by
    rw [show z = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv),
      inv_mul_le_iff₀ hv]
    refine (norm_integral_le_of_norm_le (hf.int.add (qg.row hf a)) ?_).trans ?_
    · filter_upwards with x
      unfold u
      rw [norm_smul, Real.norm_of_nonneg (hf.pos _), ← dist_eq_norm]
      have hh := hd a x
      rw [hpa, dist_comm] at hh
      have ht : dist (p x) a ≤ 1 + Q (dist a x) := by nlinarith [sq_nonneg (dist (p x) a - 1)]
      simpa [mul_add] using mul_le_mul_of_nonneg_left ht (hf.pos x)
    · simp only [Pi.add_apply, integral_add hf.int (qg.row hf a), hf.mass]
      unfold U at ha
      linarith
  let c := z + a
  have hc : dist c a ≤ 6 := by simpa [c, dist_eq_norm] using hz
  let w (x : E) := p x - c
  have hw : Measurable w := hp.sub measurable_const
  have hw' (x : E) : ‖w x‖ ≤ 20 := by
    change ‖p x - c‖ ≤ _
    rw [← dist_eq_norm]
    linarith [dist_triangle_right (p x) c a, hb x]
  have hw1 (x : E) (hx : dist x c < 2) : w x = x - c := by
    rcases he x with h|h
    · rw [show w x = p x - c from rfl, h]
    have h' : p x = x := by
      have hx' := hd x a
      rw [hpa, h] at hx'
      have hl := hx'.trans (min_le_left _ _)
      nlinarith [dist_triangle x c a, dist_nonneg (x := x) (y := a)]
    rw [show w x = p x - c from rfl, h']
  have hw2 (x : E) (hx : 2 ≤ dist x c) : 2 ≤ ‖w x‖ := by
    change 2 ≤ ‖p x - c‖
    rw [← dist_eq_norm]
    rcases he x with h|h
    · rwa [h]
    linarith [dist_triangle (p x) c a]
  have hw0 : ∫ x, f x • w x = 0 := by
    have h (x : E) : f x • w x = u x - f x • z := by
      simp [w, u, c, ← smul_sub, sub_sub, add_comm]
    simp_rw [h]
    rw [integral_sub hi (hf.int.smul_const z), integral_smul_const, hf.mass]
    exact sub_eq_zero.mpr (smul_inv_smul₀ hv.ne' _).symm
  have h1 := vbound hf w hw hw' fun x y => by
    simpa only [w, dist_sub_right] using hd x y
  rw [hw0, norm_zero] at h1
  have h2 := bUpper c w hw hw' fun x hx => hw1 x (by linarith)
  exact ⟨c, by linarith [mul_le_mul_of_nonneg_left (moment hf c w hw hw' hw1 hw2) hv.le]⟩

private theorem center (hf : Density f) :
    ∃ c : E, V / 2 * L f c + J Q (B c) (B c) ≤ J Q f f := by
  have hv := vpos
  by_cases h : ∃ a, U Q f a ≤ 5 * V
  · obtain ⟨a,ha⟩ := h
    obtain ⟨c,hc⟩ := projectCenter hf a ha
    have hl : 0 ≤ L f c := integral_nonneg fun x => mul_nonneg (abs_nonneg _) (dp c x)
    exact ⟨c, by nlinarith⟩
  push Not at h
  let c := (0 : E)
  have hu : 5 * V * V ≤ J Q f f := by
    have hh := integral_mono (hf.int.const_mul (5*V)) (qg.outer hf hf)
      (fun x => by simpa only [mul_comm (5 * V)] using
        mul_le_mul_of_nonneg_left (h x).le (hf.pos x))
    rwa [integral_const_mul, hf.mass] at hh
  have hl : L f c ≤ 2 * V := by
    refine (integral_mono (li hf c) (hf.int.add (bd c).int) ?_).trans ?_
    · intro x
      exact (mul_le_of_le_one_right (abs_nonneg _) (min_le_left _ _)).trans (fsum hf c x)
    · simp only [Pi.add_apply, integral_add hf.int (bd c).int, hf.mass, (bd c).mass, two_mul]
      exact le_rfl
  have hb : J Q (B c) (B c) ≤ V * (4 * V) := by
    rw [← (bd c).mass, ← integral_mul_const]
    refine integral_mono (qg.outer (bd c) (bd c)) ((bd c).int.mul_const _) fun x => ?_
    by_cases hx : x ∈ ball c 1
    · apply mul_le_mul_of_nonneg_left _ ((bd c).pos _)
      rw [← integral_const_mul]
      refine integral_mono (qg.row (bd c) x) ((bd c).int.const_mul _) fun y => ?_
      by_cases hy : y ∈ ball c 1
      · rw [mul_comm 4]
        apply mul_le_mul_of_nonneg_left _ ((bd c).pos _)
        exact (min_le_left _ _).trans (by
          nlinarith [dist_triangle_right x y c, mem_ball.mp hx, mem_ball.mp hy,
            dist_nonneg (x := x) (y := y)])
      · simp [B, indicator_of_notMem hy]
    · simp [B, indicator_of_notMem hx]
  exact ⟨c, by linarith [mul_le_mul_of_nonneg_left hl hv.le]⟩

-- Reflect across the bisector of b and a, putting the larger density value on the side
-- containing c. The formula for the change in squared distance quantifies this sorting.
private structure Mirror (c b a : E) where
  r : E → E
  fix : r b = a
  inv : ∀ x, r (r x) = x
  iso : ∀ x y, dist (r x) (r y) = dist x y
  mp : MeasurePreserving r volume volume
  tie : ∀ x, dist x c = dist (r x) c → r x = x
  side : ∀ x y, dist x c ≤ dist (r x) c → dist y c ≤ dist (r y) c →
    dist x y ≤ dist (r x) y
  gap : ∀ x, (dist (r x) c ^ 2 - dist x c ^ 2) * dist a b ^ 2 =
    (dist x a ^ 2 - dist x b ^ 2) * (dist a c ^ 2 - dist b c ^ 2)

private noncomputable def mirror (c b a : E) (h : dist b c < dist a c) : Mirror c b a := by
  let v := a - b
  let e := (ℝ ∙ v)ᗮ.reflection
  let r (x : E) := e (x - b) + a
  have hv : v ≠ 0 := sub_ne_zero.mpr (by intro ha; rw [ha] at h; exact lt_irrefl _ h)
  have hp := norm_pos_iff.mpr hv
  have he : e v = -v := by
    unfold e
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    simp [hp.ne', two_smul]
  have hi (x : E) : r (r x) = x := by
    have h1 : r x - b = e (x - b) + v := by unfold r v; abel
    change e (r x - b) + a = _
    rw [h1, map_add, he]
    have hh : e (e (x - b)) = x - b := Submodule.reflection_reflection _ _
    rw [hh]
    unfold v
    abel
  have hd (x y : E) : dist (r x) (r y) = dist x y := by
    simp [r, dist_add_right]
  let t (x : E) := 1 - 2 * (⟪v, x - b⟫ / ‖v‖ ^ 2)
  have ht (x : E) : r x - x = t x • v := by
    unfold r e t
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
      sub_smul, one_smul, mul_smul]
    simp [two_smul, v]
    abel
  have hh (x y : E) :
      dist (r x) y ^ 2 - dist x y ^ 2 = t x * t y * ‖v‖ ^ 2 := by
    have hy : dist x (r y) = dist (r x) y := by rw [← hd x (r y), hi]
    have hu : ⟪r x - x, r y - y⟫ = t x * t y * ‖v‖ ^ 2 := by
      rw [ht, ht, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    rw [inner_sub_left, inner_sub_right, inner_sub_right] at hu
    have hy' := congrArg (· ^ 2) hy
    have hd' := congrArg (· ^ 2) (hd x y)
    simp only [dist_eq_norm, norm_sub_sq_real] at hy' hd' ⊢
    linarith
  have hf : r b = a := by simp [r]
  have tb : t b = 1 := by simp [t]
  have hc := hh b c
  rw [hf, tb, one_mul] at hc
  have hc' : 0 < t c := pos_of_mul_pos_left (by
    rw [← hc]; nlinarith [dist_nonneg (x := b) (y := c)]) (sq_nonneg ‖v‖)
  have hs (x : E) (hx : dist x c ≤ dist (r x) c) : 0 ≤ t x := by
    have hh' := hh x c
    rw [mul_assoc] at hh'
    exact nonneg_of_mul_nonneg_left (by rw [← hh']; nlinarith [dist_nonneg (x := x) (y := c)])
      (by positivity : 0 < t c * ‖v‖ ^ 2)
  refine ⟨r,hf,hi,hd, (measurePreserving_add_right volume a).comp
    (e.measurePreserving.comp (measurePreserving_sub_right volume b)), ?_, ?_, ?_⟩
  · intro x hx
    have hz := hh x c
    rw [hx, sub_self, eq_comm, mul_assoc] at hz
    have h0 := (mul_eq_zero.mp hz).resolve_right (by positivity)
    exact sub_eq_zero.mp (by rw [ht, h0, zero_smul])
  · intro x y hx hy
    have h' := hh x y
    have := hs x hx
    have := hs y hy
    nlinarith [show 0 ≤ t x * t y * ‖v‖ ^ 2 by positivity,
      dist_nonneg (x := r x) (y := y)]
  · intro x
    have h1 := hh b x
    rw [hf, tb, dist_comm a x, dist_comm b x] at h1
    rw [hh, h1, hc, dist_eq_norm a b]
    change _ * ‖v‖ ^ 2 = _
    ring

namespace Mirror

variable {c b a : E}

private noncomputable def pol (R : Mirror c b a) (f : E → ℝ) (x : E) :=
  if dist x c ≤ dist (R.r x) c then max (f x) (f (R.r x)) else min (f x) (f (R.r x))

private theorem polsum (R : Mirror c b a) (x : E) :
    R.pol f x + R.pol f (R.r x) = f x + f (R.r x) := by
  unfold pol
  rw [R.inv]
  rcases lt_trichotomy (dist x c) (dist (R.r x) c) with h|h|h
  · rw [ite_eq_left h.le, ite_eq_right h.not_ge, min_comm, max_add_min]
  · simp [R.tie x h]
  · rw [ite_eq_right h.not_ge, ite_eq_left h.le, max_comm, min_add_max]

private theorem comp (R : Mirror c b a) {u : E → ℝ} (hu : Integrable u) :
    ∫ x, u (R.r x) = ∫ x, u x := by
  have h : AEStronglyMeasurable u (Measure.map R.r volume) := by
    rw [R.mp.map_eq]
    exact hu.aestronglyMeasurable
  rw [← integral_map R.mp.measurable.aemeasurable h, R.mp.map_eq]

private theorem dens (R : Mirror c b a) (hf : Density f) : Density (R.pol f) := by
  have hm := R.mp.measurable
  have hf' := hf.meas
  have h : Measurable (R.pol f) := by
    unfold pol
    apply Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) <;> fun_prop
  have hp (x : E) : 0 ≤ R.pol f x := by
    unfold pol
    split
    · exact le_sup_of_le_left (hf.pos x)
    · exact le_min (hf.pos _) (hf.pos _)
  have hi : Integrable (R.pol f) := by
    apply (hf.int.add (R.mp.integrable_comp_of_integrable hf.int)).mono' h.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (hp x)]
    exact (le_add_of_nonneg_right (hp (R.r x))).trans_eq (R.polsum x)
  refine ⟨h,hp,fun x => ?_,hi,?_⟩
  · unfold pol
    split
    · exact max_le (hf.cap _) (hf.cap _)
    · exact (min_le_left _ _).trans (hf.cap _)
  · have h1 : ∀ {u : E → ℝ}, Integrable u →
        ∫ x, u x + u (R.r x) = (∫ x, u x) + ∫ x, u x := by
      intro u hu
      rw [integral_add hu (g := fun x => u (R.r x)) (R.mp.integrable_comp_of_integrable hu),
        R.comp hu]
    have hh := h1 hi
    simp_rw [R.polsum, h1 hf.int, hf.mass] at hh
    linarith

private theorem twice (R : Mirror c b a) {u : E → ℝ} (hu : Integrable u) :
    Integrable (fun x => u x + u (R.r x)) ∧
    ∫ x, u x + u (R.r x) = 2 * ∫ x, u x := by
  have hi : Integrable (fun x => u (R.r x)) := R.mp.integrable_comp_of_integrable hu
  exact ⟨hu.add hi, by rw [integral_add hu hi, R.comp hu, two_mul]⟩

private theorem compare (R : Mirror c b a) {u v : E → ℝ} (hu : Integrable u) (hv : Integrable v)
    (h : ∀ x, dist x c ≤ dist (R.r x) c → u x + u (R.r x) ≤ v x + v (R.r x)) :
    ∫ x, u x ≤ ∫ x, v x := by
  have hh := integral_mono (R.twice hu).1 (R.twice hv).1 (fun x => by
    rcases le_total (dist x c) (dist (R.r x) c) with hx|hx
    · exact h x hx
    · simpa only [R.inv, add_comm] using h (R.r x) (by rwa [R.inv]))
  rw [(R.twice hu).2, (R.twice hv).2] at hh
  linarith

private theorem sort4 (x y z w m n : ℝ) (h : n ≤ m) :
    (x * (z * m) + y * (z * n)) + (x * (w * n) + y * (w * m)) ≤
    (max x y * (max z w * m) + min x y * (max z w * n)) +
    (max x y * (min z w * n) + min x y * (min z w * m)) := by
  rcases le_total x y with hx|hx <;> rcases le_total z w with hz|hz
  · rw [max_eq_right hx, min_eq_left hx, max_eq_right hz, min_eq_left hz]
    exact le_of_eq (by ring)
  · rw [max_eq_right hx, min_eq_left hx, max_eq_left hz, min_eq_right hz]
    linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hz))
      (sub_nonneg.mpr h)]
  · rw [max_eq_left hx, min_eq_right hx, max_eq_right hz, min_eq_left hz]
    linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hz))
      (sub_nonneg.mpr h)]
  · rw [max_eq_left hx, min_eq_right hx, max_eq_left hz, min_eq_right hz]

private theorem sort (R : Mirror c b a) (f : E → ℝ) (x : E)
    (hx : dist x c ≤ dist (R.r x) c) :
    R.pol f x = max (f x) (f (R.r x)) ∧ R.pol f (R.r x) = min (f x) (f (R.r x)) := by
  have h : R.pol f x = max (f x) (f (R.r x)) := ite_eq_left hx
  exact ⟨h, by linarith [R.polsum (f := f) x, max_add_min (f x) (f (R.r x))]⟩

private theorem improve (R : Mirror c b a) (hk : Good k) (hm : AntitoneOn k (Ici 0))
    (hf : Density f) : J k f f ≤ J k (R.pol f) (R.pol f) := by
  have hg := R.dens hf
  apply R.compare (hk.outer hf hf) (hk.outer hg hg)
  intro x hx
  let A (u : E → ℝ) (y : E) :=
    u x * (u y * k (dist x y)) + u (R.r x) * (u y * k (dist (R.r x) y))
  have ha {u} (hu : Density u) : Integrable (A u) :=
    ((hk.row hu x).const_mul (u x)).add ((hk.row hu (R.r x)).const_mul (u (R.r x)))
  have he {u} (hu : Density u) : ∫ y, A u y =
      u x * U k u x + u (R.r x) * U k u (R.r x) := by
    unfold A U
    rw [integral_add ((hk.row hu x).const_mul _) ((hk.row hu (R.r x)).const_mul _),
      integral_const_mul, integral_const_mul]
  rw [← he hf, ← he hg]
  apply R.compare (ha hf) (ha hg)
  intro y hy
  have hd : dist x (R.r y) = dist (R.r x) y := by rw [← R.iso x (R.r y), R.inv]
  simp only [A, hd, R.iso, (R.sort f x hx).1, (R.sort f x hx).2, (R.sort f y hy).1,
    (R.sort f y hy).2]
  exact sort4 _ _ _ _ _ _ (hm dist_nonneg dist_nonneg (R.side x y hx hy))

end Mirror

private noncomputable def W (d : ℝ) := max (500 - d^2) 0

private theorem wg : Good W :=
  gb (a := 500) (by unfold W; fun_prop) (by norm_num) fun d _ => by
    unfold W
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by nlinarith) (by norm_num)

private theorem wm : AntitoneOn W (Ici 0) := by
  intro x hx y _ hxy
  exact max_le_max (sub_le_sub_left (pow_le_pow_left₀ hx hxy 2) _) le_rfl

private structure Falling (k : ℝ → ℝ) : Prop extends Good k where
  anti : AntitoneOn k (Ici 0)
  stop : ∀ d, 20 ≤ d → k d = 0
  uc : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ r t, 0 ≤ r → 0 ≤ t → |r - t| ≤ δ → k r - k t ≤ ε

private theorem Falling.nn (hk : Falling k) (r : ℝ) (hr : 0 ≤ r) : 0 ≤ k r := by
  rcases le_total r 20 with h|h
  · rw [← hk.stop 20 le_rfl]
    exact hk.anti hr (by norm_num) h
  · exact (hk.stop r h).ge

private theorem gapBound {c b a : E} (R : Mirror c b a) {δ : ℝ}
    (hp : 0 < δ) (hs : δ ≤ 1) (hb : dist b c ≤ 1 - δ) (ha : 1 ≤ dist a c)
    (x : E) (hd : dist x b ≤ 20) (ht : δ ≤ dist x a - dist x b) :
    δ ^ 3 / 2 ≤ W (dist x c) - W (dist (R.r x) c) := by
  have hn := dist_nonneg (x := b) (y := c)
  have h0 := dist_nonneg (x := x) (y := b)
  have hx : dist x c ≤ 21 := by linarith [dist_triangle x b c]
  have hh : δ * (dist a c + dist b c) ≤ 2 * (dist a c - dist b c) := by
    nlinarith
  have h1 : δ * dist a b ^ 2 ≤ 2 * (dist a c ^ 2 - dist b c ^ 2) := by
    have hh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ dist a c + dist b c by linarith)
    have hh2 := pow_le_pow_left₀ dist_nonneg (dist_triangle_right a b c) 2
    linarith [mul_le_mul_of_nonneg_left hh2 hp.le]
  have h2 : δ ^ 2 ≤ dist x a ^ 2 - dist x b ^ 2 := by nlinarith
  have h3 := mul_le_mul h1 h2 (sq_nonneg _) (by nlinarith)
  have h4 : 0 < dist a b ^ 2 := by
    have : 0 < dist a b := by linarith [dist_triangle a b c]
    positivity
  have h5 : δ ^ 3 / 2 ≤ dist (R.r x) c ^ 2 - dist x c ^ 2 := by
    apply le_of_mul_le_mul_right _ h4
    linarith [R.gap x]
  unfold W
  have h6 : δ ^ 3 ≤ 1 := pow_le_one₀ hp.le hs
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  exact max_le (by linarith [le_max_left (500 - dist x c ^ 2) 0])
    (by nlinarith [le_max_left (500 - dist x c ^ 2) 0, dist_nonneg (x := x) (y := c)])

private theorem fieldBound (hf : Density f) (c : E) : U W f c ≤ V * 500 := by
  rw [← hf.mass, ← integral_mul_const]
  apply integral_mono (wg.row hf c) (hf.int.mul_const _)
  intro y
  exact mul_le_mul_of_nonneg_left (max_le (by nlinarith) (by norm_num)) (hf.pos y)

-- Among densities with interaction at least that of f, nearly maximize the auxiliary
-- potential at c. Every polarization stays in this class, so its gain is uniformly small.
private theorem near (hk : Falling k) (hf : Density f) (c : E) {η : ℝ} (hη : 0 < η) :
    ∃ g, Density g ∧ J k f f ≤ J k g g ∧ ∀ b a (R : Mirror c b a),
      U W (R.pol g) c - U W g c ≤ η := by
  let A := {t | ∃ g, Density g ∧ J k f f ≤ J k g g ∧ t = U W g c}
  have hn : A.Nonempty := ⟨_, f, hf, le_rfl, rfl⟩
  have hb : BddAbove A := by
    refine ⟨V * 500, ?_⟩
    rintro _ ⟨g,hg,_,rfl⟩
    exact fieldBound hg c
  obtain ⟨_, ⟨g,hg,hj,rfl⟩,ht⟩ := exists_lt_of_lt_csSup hn (sub_lt_self (sSup A) hη)
  refine ⟨g,hg,hj,fun b a R => ?_⟩
  have hm : U W (R.pol g) c ∈ A :=
    ⟨_, R.dens hg, hj.trans (R.improve hk.toGood hk.anti hg), rfl⟩
  linarith [le_csSup hb hm]

private theorem gain (hk : Falling k) {c b a : E} (R : Mirror c b a) {δ ε A : ℝ}
    (hp : 0 < δ) (hs : δ ≤ 1) (hb : dist b c ≤ 1 - δ) (ha : 1 ≤ dist a c)
    (he : 0 < ε) (hu : ∀ r t, 0 ≤ r → 0 ≤ t → |r - t| ≤ δ → k r - k t ≤ ε)
    (hA : 0 < A) (hA' : k 0 ≤ A * (δ ^ 3 / 2)) (x : E)
    (hx : dist x c ≤ dist (R.r x) c) :
    0 ≤ k (dist b x) - k (dist a x) ∧
    k (dist b x) - k (dist a x) ≤ ε + A * (W (dist c x) - W (dist c (R.r x))) := by
  have hbx : dist b x ≤ dist a x := by
    rw [← R.fix]
    exact R.side b x (by rw [R.fix]; linarith) hx
  refine ⟨sub_nonneg.mpr (hk.anti dist_nonneg dist_nonneg hbx), ?_⟩
  rw [dist_comm c, dist_comm c]
  have hw := mul_nonneg hA.le (sub_nonneg.mpr (wm dist_nonneg dist_nonneg hx))
  by_cases hd : 20 ≤ dist b x
  · rw [hk.stop _ hd, hk.stop _ (hd.trans hbx)]
    linarith
  rcases le_total (dist a x - dist b x) δ with ht|ht
  · have hh := hu _ _ dist_nonneg dist_nonneg (show |dist b x - dist a x| ≤ δ by
      rw [abs_of_nonpos (sub_nonpos.mpr hbx)]; linarith)
    exact hh.trans (le_add_of_nonneg_right hw)
  rw [dist_comm b x] at hd ht ⊢
  rw [dist_comm a x] at ht ⊢
  have hg := gapBound R hp hs hb ha x (le_of_not_ge hd) ht
  linarith [mul_le_mul_of_nonneg_left hg hA.le, hk.nn (dist x a) dist_nonneg,
    show k (dist x b) ≤ k 0 from hk.anti le_rfl dist_nonneg dist_nonneg]

private theorem potential (hk : Falling k) (hf : Density f) {c b a : E} (R : Mirror c b a)
    {ε A : ℝ} (he : 0 < ε)
    (hh : ∀ x, dist x c ≤ dist (R.r x) c →
      0 ≤ k (dist b x) - k (dist a x) ∧
      k (dist b x) - k (dist a x) ≤ ε + A * (W (dist c x) - W (dist c (R.r x)))) :
    U k f a - U k f b ≤ V * ε + A * (U W (R.pol f) c - U W f c) := by
  let u (x : E) := f x * k (dist a x) - f x * k (dist b x)
  let v (x : E) := f x * ε + A * (R.pol f x * W (dist c x) - f x * W (dist c x))
  have i := hk.toGood.row hf a
  have j := hk.toGood.row hf b
  have m := wg.row (R.dens hf) c
  have n := wg.row hf c
  have q : Integrable (fun x => R.pol f x * W (dist c x) - f x * W (dist c x)) := m.sub n
  have h : ∫ x, u x ≤ ∫ x, v x := by
    apply R.compare (u := u) (v := v) (i.sub j) ((hf.int.mul_const ε).add (q.const_mul A))
    intro x hx
    obtain ⟨h1,h2⟩ := hh x hx
    have hd : dist a (R.r x) = dist b x :=
      (congrArg (fun z => dist z (R.r x)) R.fix.symm).trans (R.iso b x)
    have hd' : dist b (R.r x) = dist a x := by rw [← R.iso, R.inv, R.fix]
    simp only [u, v, hd, hd', (R.sort f x hx).1, (R.sort f x hx).2]
    rcases le_total (f x) (f (R.r x)) with h|h
    · rw [max_eq_right h, min_eq_left h]
      linarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h), mul_nonneg (hf.pos x) he.le]
    · rw [max_eq_left h, min_eq_right h]
      linarith [mul_nonneg (sub_nonneg.mpr h) h1, mul_nonneg (hf.pos x) he.le,
        mul_nonneg (hf.pos (R.r x)) he.le]
  unfold u v at h
  rwa [integral_sub i j, integral_add (hf.int.mul_const ε) (q.const_mul A),
    integral_mul_const, hf.mass, integral_const_mul, integral_sub m n] at h

private theorem bathtub (hk : Falling k) (hf : Density f) (hg : Density g) (c : E)
    (τ : ℝ) (hτ : 0 ≤ τ)
    (h : ∀ b a, dist b c < 1 → 1 ≤ dist a c → U k g a ≤ U k g b + τ) :
    J k f g ≤ J k (B c) g + V * τ := by
  let A := {t | ∃ a, 1 ≤ dist a c ∧ t = U k g a}
  obtain ⟨z,hz,_⟩ := dir c c
  have hn : A.Nonempty := ⟨_,z,hz.ge,rfl⟩
  have hb (b) (hbc : dist b c < 1) : U k g b + τ ∈ upperBounds A := by
    rintro _ ⟨a,ha,rfl⟩
    exact h b a hbc ha
  let m := sSup A
  have hi := hk.toGood.outer hf hg
  have hj := hk.toGood.outer (bd c) hg
  have hm := hf.int.mul_const m
  have hn' := (bd c).int.mul_const (τ - m)
  have hp : ∫ x, f x * U k g x - f x * m ≤
      ∫ x, B c x * U k g x + B c x * (τ - m) := by
    apply integral_mono (hi.sub hm) (hj.add hn')
    intro x
    simp only [Pi.sub_apply, Pi.add_apply]
    by_cases hx : dist x c < 1
    · rw [B, indicator_of_mem (mem_ball.mpr hx), Pi.one_apply]
      have hx' : m ≤ U k g x + τ := csSup_le hn (hb x hx)
      nlinarith [mul_nonneg (hf.pos x) hτ,
        mul_nonneg (sub_nonneg.mpr (hf.cap x)) (sub_nonneg.mpr hx')]
    · rw [B, indicator_of_notMem (mt mem_ball.mp hx)]
      have hx' : U k g x ≤ m := le_csSup ⟨_,hb c (by simp)⟩ ⟨x,le_of_not_gt hx,rfl⟩
      nlinarith [mul_le_mul_of_nonneg_left hx' (hf.pos x)]
  rw [integral_sub hi hm, integral_add hj hn', integral_mul_const, integral_mul_const,
    hf.mass, (bd c).mass] at hp
  unfold J
  linarith

-- A small gain forces the potential inside the ball to dominate that outside up to a
-- uniform error. Move the interior point inward first to obtain a fixed reflection gap.
private theorem almost (hk : Falling k) (c : E) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ g, Density g →
      (∀ b a (R : Mirror c b a), U W (R.pol g) c - U W g c ≤ η) →
      ∀ b a, dist b c < 1 → 1 ≤ dist a c →
        U k g a ≤ U k g b + 3 * V * ε := by
  obtain ⟨δ,hp,hs,hu⟩ := hk.uc ε he
  let A := (k 0 + 1) / (δ ^ 3 / 2)
  have h0 := hk.nn 0 le_rfl
  have hA : 0 < A := by unfold A; positivity
  have hA' : k 0 ≤ A * (δ ^ 3 / 2) := by
    unfold A
    rw [div_mul_cancel₀ _ (by positivity)]
    linarith
  have hv := vpos
  refine ⟨V * ε / A, by positivity, ?_⟩
  intro g hg hh b a hb ha
  let z := (1 - δ) • (b - c) + c
  have hz : dist z c ≤ 1 - δ := by
    simp only [z, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hs)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hs) (by rw [← dist_eq_norm]; exact hb.le)
  have hd : dist z b ≤ δ := by
    rw [dist_eq_norm, show z - b = (-δ) • (b - c) by
      unfold z; rw [sub_smul, one_smul, neg_smul]; abel,
      norm_smul, norm_neg, Real.norm_of_nonneg hp.le, ← dist_eq_norm]
    exact mul_le_of_le_one_right hp.le hb.le
  let R := mirror c z a (by linarith)
  have h1 := potential hk hg R he (gain hk R hp hs hz ha he hu hA hA')
  have h2 := mul_le_mul_of_nonneg_left (hh z a R) hA.le
  rw [mul_div_cancel₀ _ hA.ne'] at h2
  have h3 : U k g z - U k g b ≤ V * ε := by
    rw [U,U, ← integral_sub (hk.toGood.row hg z) (hk.toGood.row hg b),
      ← hg.mass, ← integral_mul_const]
    apply integral_mono ((hk.toGood.row hg z).sub (hk.toGood.row hg b)) (hg.int.mul_const _)
    intro x
    simp only [Pi.sub_apply, ← mul_sub]
    exact mul_le_mul_of_nonneg_left
      (hu _ _ dist_nonneg dist_nonneg ((abs_dist_sub_le z b x).trans hd)) (hg.pos x)
  linarith

private theorem rearrange (hk : Falling k) (hf : Density f) (c : E) :
    J k f f ≤ J k (B c) (B c) := by
  have hv := vpos
  apply le_of_forall_pos_le_add
  intro t ht
  let ε := t / (6 * V ^ 2)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨η,hη,hh⟩ := almost hk c he
  obtain ⟨g,hg,hj,hn⟩ := near hk hf c hη
  have h1 := bathtub hk hg hg c (3 * V * ε) (by positivity) (hh g hg hn)
  have hp (b a : E) (R : Mirror c b a) : R.pol (B c) = B c := by
    funext x
    simp only [Mirror.pol, B, indicator, mem_ball, Pi.one_apply]
    split_ifs <;> first | norm_num; done | linarith
  have h2 := bathtub hk hg (bd c) c (3 * V * ε) (by positivity)
    (hh _ (bd c) (fun b a R => by rw [hp b a R, sub_self]; exact hη.le))
  rw [hk.toGood.swap hg (bd c)] at h2
  have hx : 6 * V ^ 2 * ε = t := mul_div_cancel₀ _ (by positivity)
  linarith

-- Flatten Q at distances below δ. On the remaining compact interval the derivative of
-- the attraction has a positive minimum. The cost of flattening tends to zero with δ.
private noncomputable def bump (δ d : ℝ) := max (δ ^ 2 - d ^ 2) 0

private theorem bumpGood (δ : ℝ) : Good (bump δ) :=
  gb (a := δ ^ 2) (by unfold bump; fun_prop) (sq_nonneg _) fun d _ => by
    rw [abs_of_nonneg (show 0 ≤ bump δ d from le_max_right _ _)]
    exact max_le (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)

private theorem bumpErr (hf : Density f) (c : E) {δ : ℝ} (hp : 0 < δ) (hs : δ ≤ 1) :
    J (bump δ) (B c) (B c) - J (bump δ) f f ≤ 52 * (2 * δ) * C * L f c := by
  apply err (bumpGood δ) hf c (by positivity)
  · intro d hd
    unfold bump
    rw [abs_of_nonneg (le_max_right _ _)]
    rcases le_total d δ with h|h
    · have hi := one_le_inv₀ hd |>.mpr (h.trans hs)
      exact max_le (by nlinarith) (by positivity)
    · exact max_le (by nlinarith [show 0 ≤ 2 * δ * d⁻¹ by positivity]) (by positivity)
  intro r t hr ht
  have h1 : 2 * δ * |r - t| ≤ 2 * δ * |r - t| * (S r + S t) :=
    le_mul_of_one_le_right (by positivity) (by linarith [sp r, sp t])
  apply le_trans _ h1
  unfold bump
  rw [sub_le_iff_le_add]
  apply max_le _ (by positivity)
  rcases le_total δ r with h|h
  · exact le_trans (by nlinarith : δ ^ 2 - r ^ 2 ≤ 0) (by positivity)
  rcases le_total δ t with h'|h'
  · nlinarith [neg_le_abs (r - t), le_max_right (δ ^ 2 - t ^ 2) 0,
      mul_le_mul_of_nonneg_left (neg_le_abs (r - t)) hp.le]
  · nlinarith [le_max_left (δ ^ 2 - t ^ 2) 0,
      mul_le_mul_of_nonneg_left (neg_le_abs (r - t)) (show 0 ≤ t + r by linarith),
      mul_le_mul_of_nonneg_right (show t + r ≤ 2 * δ by linarith) (abs_nonneg (r - t))]

private theorem slope {α δ : ℝ} (hα : 0 < α) (hp : 0 < δ) (hs : δ ≤ 1) :
    ∃ β : ℝ, 0 < β ∧ MonotoneOn (fun d : ℝ => d ^ α - β * max (d ^ 2) (δ ^ 2))
      (Icc 0 20) := by
  have hc : ContinuousOn (fun x : ℝ => α * x ^ (α - 1)) (Icc δ 20) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun _ hx =>
      Or.inl (hp.trans_le hx.1).ne')
  obtain ⟨z,hz,hz'⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show δ ≤ 20 by linarith)) hc
  let β := (α * z ^ (α - 1)) / 40
  have hz0 := hp.trans_le hz.1
  have hβ : 0 < β := by unfold β; positivity
  have hd (x : ℝ) (hx : x ∈ interior (Icc δ 20)) :
      HasDerivAt (fun d : ℝ => d ^ α - β * d ^ 2)
        (α * x ^ (α - 1) - β * (2 * x)) x := by
    have hx' := hp.trans_le (interior_subset hx).1
    simpa using! (Real.hasDerivAt_rpow_const (p := α) (.inl hx'.ne')).sub
      ((hasDerivAt_pow 2 x).const_mul β)
  have hm : MonotoneOn (fun d : ℝ => d ^ α - β * d ^ 2) (Icc δ 20) := by
    apply monotoneOn_of_deriv_nonneg (f := fun d : ℝ => d ^ α - β * d ^ 2) (convex_Icc _ _)
      (((Real.continuous_rpow_const hα.le).sub
        (continuous_const.mul (continuous_id.pow 2))).continuousOn)
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hd x hx).deriv]
    have h := interior_subset hx
    have hmin : α * z ^ (α - 1) ≤ α * x ^ (α - 1) := hz' h
    have ha : 40 * β = α * z ^ (α - 1) := by unfold β; ring
    nlinarith [h.2]
  refine ⟨β,hβ,?_⟩
  intro x hx y hy hxy
  dsimp only
  rcases le_total δ x with h|h
  · rw [max_eq_left (pow_le_pow_left₀ hp.le h 2),
      max_eq_left (pow_le_pow_left₀ hp.le (h.trans hxy) 2)]
    exact hm ⟨h,hx.2⟩ ⟨h.trans hxy,hy.2⟩ hxy
  rw [max_eq_right (pow_le_pow_left₀ hx.1 h 2)]
  rcases le_total δ y with h'|h'
  · rw [max_eq_left (pow_le_pow_left₀ hp.le h' 2)]
    exact (sub_le_sub (Real.rpow_le_rpow hx.1 h hα.le) le_rfl).trans
      (hm ⟨le_rfl,by linarith⟩ ⟨h',hy.2⟩ h')
  rw [max_eq_right (pow_le_pow_left₀ hy.1 h' 2)]
  exact sub_le_sub (Real.rpow_le_rpow hx.1 hxy hα.le) le_rfl

private theorem residual {α δ : ℝ} (hα : 0 < α) (hp : 0 < δ) (hs : δ ≤ 1) :
    ∃ (β K : ℝ) (k : ℝ → ℝ), 0 < β ∧ Falling k ∧
      ∀ d, 0 ≤ d → β * (Q d + bump δ d) + (K - k d) = (min d 20) ^ α := by
  obtain ⟨β,hβ,hm⟩ := slope hα hp hs
  let u (d : ℝ) := d ^ α - β * max (d ^ 2) (δ ^ 2)
  let k (d : ℝ) := u 20 - u (min d 20)
  have hc : Continuous u := (Real.continuous_rpow_const hα.le).sub
    (continuous_const.mul ((continuous_id.pow 2).max continuous_const))
  have hk : Continuous k := continuous_const.sub (hc.comp (continuous_id.min continuous_const))
  have ha : AntitoneOn k (Ici 0) := by
    intro x hx y hy hxy
    apply sub_le_sub_left
    exact hm ⟨le_min hx (by norm_num),min_le_right _ _⟩
      ⟨le_min hy (by norm_num),min_le_right _ _⟩ (min_le_min_right _ hxy)
  have ht (d : ℝ) (hd : 20 ≤ d) : k d = 0 := by simp [k, min_eq_right hd]
  have hn (d : ℝ) (hd : 0 ≤ d) : 0 ≤ k d := by
    unfold k
    exact sub_nonneg.mpr (hm ⟨le_min hd (by norm_num), min_le_right _ _⟩
      ⟨by norm_num,le_rfl⟩ (min_le_right _ _))
  have hg := gb hk.measurable (hn 0 le_rfl) fun d hd => by
    rw [abs_of_nonneg (hn d hd)]
    exact ha le_rfl hd hd
  refine ⟨β,u 20,k,hβ,⟨hg,ha,ht,?_⟩,?_⟩
  · intro ε he
    obtain ⟨η,hη,hu⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) 20)
        hc.continuousOn) ε he
    refine ⟨min (η / 2) 1, by positivity, min_le_right _ _, ?_⟩
    intro r t hr ht' hrt
    have hh : dist (min r 20) (min t 20) < η := by
      rw [Real.dist_eq]
      have := (le_min_iff.mp hrt).1
      have := abs_le.mp this
      simp only [min_def]
      split_ifs <;> rw [abs_lt] <;> constructor <;> linarith
    have hh' := hu _ ⟨le_min hr (by norm_num),min_le_right _ _⟩ _
      ⟨le_min ht' (by norm_num),min_le_right _ _⟩ hh
    rw [Real.dist_eq, abs_lt] at hh'
    unfold k
    linarith
  · intro d hd
    have he : Q d + bump δ d = max ((min d 20) ^ 2) (δ ^ 2) := by
      unfold Q bump
      rcases le_total d 20 with h|h
      · rw [min_eq_left h, min_eq_left (by nlinarith : d ^ 2 ≤ 400)]
        rcases le_total (d ^ 2) (δ ^ 2) with h'|h'
        · rw [max_eq_right h', max_eq_left (sub_nonneg.mpr h')]; ring
        · rw [max_eq_left h', max_eq_right (sub_nonpos.mpr h'), add_zero]
      rw [min_eq_right h, min_eq_right (by nlinarith : 400 ≤ d ^ 2),
        max_eq_right (by nlinarith : δ ^ 2 - d ^ 2 ≤ 0),
        max_eq_left (by nlinarith : δ ^ 2 ≤ 20 ^ 2)]
      norm_num
    rw [he]
    unfold k u
    ring

private theorem Good.mix (h : Good k) (h' : Good l) (a b : ℝ) :
    Good (fun d => a * k d + b * l d) := by
  obtain ⟨p,hp,hkp⟩ := h.bd
  obtain ⟨q,hq,hlq⟩ := h'.bd
  exact ⟨(measurable_const.mul h.meas).add (measurable_const.mul h'.meas),
    |a| * p + |b| * q, by positivity, fun d hd => by
      rw [add_mul, mul_assoc |a|, mul_assoc |b|]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hkp _ hd) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hlq _ hd) (abs_nonneg _))⟩

private theorem linear (h : Good k) (h' : Good l) (a b : ℝ) (hf : Density f) :
    J (fun d => a * k d + b * l d) f f = a * J k f f + b * J l f f := by
  rw [J, J, J, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((h.outer hf hf).const_mul a) ((h'.outer hf hf).const_mul b)]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_left_comm a, mul_left_comm b, ← mul_add]
  congr 1
  rw [U,U,U, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((h.row hf x).const_mul a) ((h'.row hf x).const_mul b)]
  apply integral_congr_ae
  filter_upwards with y
  ring

private noncomputable def kernel (α r d : ℝ) :=
  r⁻¹ * d⁻¹ + r ^ α * (min d 20) ^ α

private theorem kernelPos {α r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) :
    0 ≤ kernel α r d := by unfold kernel; positivity

private theorem kernelGood {α : ℝ} (hα : 0 < α) (r : ℝ) : Good (kernel α r) := by
  apply gi.mix (l := fun d => (min d 20) ^ α) (a := r⁻¹) (b := r ^ α)
  refine gb (a := (20 : ℝ) ^ α) (by fun_prop) (by positivity) ?_
  intro d hd
  rw [abs_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (min_le_right _ _) hα.le

private theorem decompose (hf : Density f) {α β δ K : ℝ} (r : ℝ) (hk : Falling k)
    (hm : ∀ d, 0 ≤ d → β * (Q d + bump δ d) + (K - k d) = (min d 20) ^ α) :
    J (kernel α r) f f = r⁻¹ * J (fun d => d⁻¹) f f +
      r ^ α * (β * (J Q f f + J (bump δ) f f) + (V * (V * K) - J k f f)) := by
  have hK : Good (fun _ => K) :=
    gb measurable_const (abs_nonneg K) (fun _ _ => le_rfl)
  have hJ : J (fun _ => K) f f = V * (V * K) := by
    simp only [J, U, integral_mul_const, hf.mass]
  have h1 := qg.mix (bumpGood δ) 1 1
  have h2 := hK.mix hk.toGood 1 (-1)
  have h3 := h1.mix h2 β 1
  have he := linear gi h3 r⁻¹ (r ^ α) hf
  rw [linear h1 h2 β 1 hf, linear qg (bumpGood δ) 1 1 hf,
    linear hK hk.toGood 1 (-1) hf, hJ] at he
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at he
  refine Eq.trans ?_ he
  unfold J U kernel
  apply integral_congr_ae
  filter_upwards with x
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  rw [hm _ dist_nonneg]

-- Choose δ first to absorb the flattening error. The resulting quadratic coefficient
-- β is positive, so increasing the radius then absorbs the inverse-distance error.
private theorem normalized {α : ℝ} (hα : 0 < α) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, R < r → ∀ f, Density f →
      (∀ c, J (kernel α r) f f ≤ J (kernel α r) (B c) (B c)) →
      ∃ c, f =ᵐ[volume] B c := by
  have hv := vpos
  have hc := cp
  let δ := min 1 (V / (416 * C))
  have hp : 0 < δ := by unfold δ; positivity
  have hs : δ ≤ 1 := min_le_left _ _
  have he : 52 * (2 * δ) * C ≤ V / 4 := by
    have h := (le_div_iff₀ (show 0 < 416 * C by positivity)).mp
      (show δ ≤ V / (416 * C) from min_le_right _ _)
    linarith
  obtain ⟨β,K,k,hβ,hk,hm⟩ := residual hα hp hs
  refine ⟨max 1 (52 * C / (β * (V / 4))), by positivity, ?_⟩
  intro r hr f hf hj
  obtain ⟨hr1,hr2⟩ := max_lt_iff.mp hr
  have hr0 : 0 < r := by linarith
  have hr3 := Real.one_le_rpow hr1.le hα.le
  have hsmall : r⁻¹ * (52 * C) < r ^ α * (β * (V / 4)) := by
    apply lt_of_lt_of_le _ (le_mul_of_one_le_left (by positivity) hr3)
    rw [inv_mul_lt_iff₀ hr0]
    exact (div_lt_iff₀ (by positivity)).mp hr2
  obtain ⟨c,hc'⟩ := center hf
  refine ⟨c, rigidity hf c ?_⟩
  by_contra! hl
  have h1 := err gi hf c zero_le_one
    (fun d hd => by rw [abs_of_pos (inv_pos.mpr hd), one_mul]) ilip
  have h2 := bumpErr hf c hp hs
  have h3 := rearrange hk hf c
  have h4 := hj c
  rw [decompose hf r hk hm, decompose (bd c) r hk hm] at h4
  have h5 : V / 4 * L f c + (J Q (B c) (B c) + J (bump δ) (B c) (B c)) ≤
      J Q f f + J (bump δ) f f := by linarith [mul_le_mul_of_nonneg_right he hl.le]
  have h6 := mul_le_mul_of_nonneg_left h5
    (show 0 ≤ r ^ α * β by positivity)
  linarith only [h4, h6, mul_lt_mul_of_pos_right hsmall hl,
    mul_le_mul_of_nonneg_left h3 (show 0 ≤ r ^ α by positivity),
    mul_le_mul_of_nonneg_left h1 (show 0 ≤ r⁻¹ by positivity)]

private theorem scale {r : ℝ} (hr : 0 < r) (g : E → ℝ≥0∞) :
    ∫⁻ x, g (r • x) = ENNReal.ofReal (r ^ 3)⁻¹ * ∫⁻ x, g x := by
  have he : MeasurableEmbedding (fun x : E => r • x) :=
    (MeasurableEquiv.smul₀ r hr.ne').measurableEmbedding
  rw [← he.lintegral_map g, Measure.map_addHaar_smul volume hr.ne',
    finrank_euclideanSpace_fin, abs_of_pos (by positivity), lintegral_smul_measure]
  rfl

private theorem rescale {m r : ℝ} (hr : 0 < r) (hm : r ^ 3 * V = m)
    {ρ : E → ℝ} (h : IsAdmissible m ρ) : Density (fun x => ρ (r • x)) := by
  let f (x : E) := ρ (r • x)
  have h0 (x : E) : 0 ≤ f x := (h.2.1 _).1
  have hv := vpos
  have he : ∫⁻ x, ENNReal.ofReal (f x) = ENNReal.ofReal V := by
    unfold f
    rw [scale hr (fun x => ENNReal.ofReal (ρ x)), h.2.2, ← hm,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel_left₀ (by positivity)]
  have hmeas : Measurable f := h.1.comp (show Measurable (fun x : E => r • x) by fun_prop)
  have hi : Integrable f := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (h0 _), he]
    exact ENNReal.ofReal_lt_top
  refine ⟨hmeas,h0,fun x => (h.2.1 _).2,hi,?_⟩
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg h0) hv.le).mp
    ((ofReal_integral_eq_lintegral_ofReal hi (.of_forall h0)).trans he)

private theorem ballScale {r : ℝ} (hr : 0 < r) (c : E) (x : E) :
    br (r • c) r (r • x) = B c x := by
  simp [br, B, indicator, dist_eq_norm, ← smul_sub, norm_smul, abs_of_pos hr,
    mul_lt_iff_lt_one_right hr]

private theorem ballMass {m r : ℝ} (hr : 0 < r) (hm : r ^ 3 * V = m) (c : E) :
    IsAdmissible m (br (r • c) r) := by
  refine ⟨measurable_one.indicator isOpen_ball.measurableSet, fun x => ?_, ?_⟩
  · simp only [br, indicator, Pi.one_apply]
    split <;> norm_num
  have hv := vpos
  apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr
    (show 0 < (r ^ 3)⁻¹ by positivity)).ne' ENNReal.ofReal_ne_top).mp
  rw [← scale hr (fun x => ENNReal.ofReal (br (r • c) r x)), ← hm,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel_left₀ (by positivity)]
  simp_rw [ballScale hr]
  rw [← ofReal_integral_eq_lintegral_ofReal (bd c).int (.of_forall (bd c).pos), (bd c).mass]

-- Keep the original energy in the extended nonnegative reals through the dilation.
-- Truncating the attractive term lowers the energy and leaves the unit ball unchanged.
private noncomputable def raw (α r : ℝ) (f : E → ℝ) :=
  ∫⁻ x, ∫⁻ y, ENNReal.ofReal
    (f x * ((r * dist x y)⁻¹ + (r * dist x y) ^ α) * f y)

private theorem scaleEnergy {r : ℝ} (hr : 0 < r) (α : ℝ) (ρ : E → ℝ) :
    raw α r (fun x => ρ (r • x)) =
      ENNReal.ofReal (r ^ 3)⁻¹ * (ENNReal.ofReal (r ^ 3)⁻¹ *
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ρ x * (‖x - y‖⁻¹ + ‖x - y‖ ^ α) * ρ y)) := by
  rw [← scale hr (fun x => ∫⁻ y, ENNReal.ofReal (ρ x * (‖x - y‖⁻¹ + ‖x - y‖ ^ α) * ρ y)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  rw [← scale hr (fun y => ENNReal.ofReal
    (ρ (r • x) * (‖r • x - y‖⁻¹ + ‖r • x - y‖ ^ α) * ρ y))]
  simp only [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, dist_eq_norm]

private theorem convertJ (hk : Good k) (hn : ∀ d, 0 ≤ d → 0 ≤ k d) (hf : Density f) :
    ENNReal.ofReal (J k f f) = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f x * k (dist x y) * f y) := by
  have hp (x y : E) := mul_nonneg (hf.pos y) (hn (dist x y) dist_nonneg)
  rw [J, ofReal_integral_eq_lintegral_ofReal (hk.outer hf hf)
    (.of_forall fun x => mul_nonneg (hf.pos x) (integral_nonneg (hp x)))]
  apply lintegral_congr
  intro x
  rw [U, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
    ((hk.row hf x).const_mul (f x)) (.of_forall fun y => mul_nonneg (hf.pos x) (hp x y))]
  apply lintegral_congr
  intro y
  rw [mul_comm (f y), mul_assoc]

private theorem closeKernel {r : ℝ} (hr : 0 < r) (α : ℝ) (x y : E)
    (h : dist x y ≤ 20) :
    kernel α r (dist x y) = (r * dist x y)⁻¹ + (r * dist x y) ^ α := by
  rw [kernel, min_eq_left h, mul_inv, Real.mul_rpow hr.le dist_nonneg]

private theorem rawBound {r α : ℝ} (hr : 0 < r) (hα : 0 < α) (hf : Density f) :
    ENNReal.ofReal (J (kernel α r) f f) ≤ raw α r f := by
  rw [convertJ (kernelGood hα r) (fun _ => kernelPos hr) hf]
  apply lintegral_mono
  intro x
  apply lintegral_mono
  intro y
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (hf.pos y)
  apply mul_le_mul_of_nonneg_left _ (hf.pos x)
  rw [kernel, mul_inv, Real.mul_rpow hr.le dist_nonneg]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (min_le_left _ _) hα.le) (by positivity))

private theorem rawBall {r α : ℝ} (hr : 0 < r) (hα : 0 < α) (c : E) :
    raw α r (B c) = ENNReal.ofReal (J (kernel α r) (B c) (B c)) := by
  rw [convertJ (kernelGood hα r) (fun _ => kernelPos hr) (bd c)]
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro y
  by_cases hx : x ∈ ball c 1
  · by_cases hy : y ∈ ball c 1
    · have hd : dist x y ≤ 20 := by
        linarith [dist_triangle_right x y c, mem_ball.mp hx, mem_ball.mp hy]
      rw [closeKernel hr α x y hd]
    · simp [B, indicator_of_notMem hy]
  · simp [B, indicator_of_notMem hx]

private theorem minimizerBound {α m r : ℝ} (hr : 0 < r) (hα : 0 < α)
    (hm : r ^ 3 * V = m) {ρ : E → ℝ} (h : IsMinimizer α m ρ) (c : E) :
    J (kernel α r) (fun x => ρ (r • x)) (fun x => ρ (r • x)) ≤
      J (kernel α r) (B c) (B c) := by
  have hj : 0 ≤ J (kernel α r) (B c) (B c) :=
    integral_nonneg fun x => mul_nonneg ((bd c).pos x)
      (integral_nonneg fun y => mul_nonneg ((bd c).pos y) (kernelPos hr dist_nonneg))
  apply (ENNReal.ofReal_le_ofReal_iff hj).mp
  refine (rawBound hr hα (rescale hr hm h.1)).trans ?_
  have hi := h.2 _ (ballMass hr hm c)
  unfold energy at hi
  have hi' := (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ 0)
    (by norm_num)).mp hi
  rw [← rawBall hr hα, ← show (fun x => br (r • c) r (r • x)) = B c from
    funext (ballScale hr c), scaleEnergy hr, scaleEnergy hr]
  exact mul_le_mul_right (mul_le_mul_right hi' _) _

private theorem unscale {r : ℝ} (hr : 0 < r) {ρ : E → ℝ} {c : E}
    (he : (fun x => ρ (r • x)) =ᵐ[volume] B c) :
    ρ =ᵐ[volume] br (r • c) r := by
  have hp : QuasiMeasurePreserving (fun x : E => r⁻¹ • x) volume volume := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hr.ne')]
    intro s hs
    simp [hs]
  filter_upwards [hp.ae_eq_comp he] with x hx
  simp only [Function.comp_apply, smul_inv_smul₀ hr.ne'] at hx
  rw [hx, ← ballScale hr c, smul_inv_smul₀ hr.ne']

/--
Resolved true: Frank and Lieb proved (Theorem 1.1 of the published paper, Theorem 1 of
arXiv:1909.04595) that for `0 < λ < N - 1` and `α > 0`, for all large masses `m` the only minimizers
of `½ ∬ ρ(x)(|x - y|^α + |x - y|^{-λ}) ρ(y) dx dy` under `0 ≤ ρ ≤ 1`, `∫ ρ = m` on `ℝ^N` are
characteristic functions of balls, up to null sets; here `N = 3`, `λ = 1`. Before, only `α = 2` and
`2 < α ≤ 4` were known. Source: R. L. Frank (with E. H. Lieb), in Many-Body Quantum Systems and
Effective Theories, Oberwolfach Reports 13 (2016), no. 3 (Report 43/2016), p. 2506, DOI
10.4171/OWR/2016/43; resolution: R. L. Frank and E. H. Lieb, Proof of spherical flocking based on
quantitative rearrangement inequalities, Ann. Sc. Norm. Super. Pisa Cl. Sci. (2021), Theorem 1.1;
arXiv:1909.04595, Theorem 1: for 0 < λ < N - 1 and α > 0 there is m_{N,α,λ} < ∞ such that for all m
> m_{N,α,λ} the only minimizers for E_{α,λ}(m) are characteristic functions of balls (up to sets of
measure zero); here N = 3, λ = 1, https://arxiv.org/abs/1909.04595.
-/
public theorem largeMassMinimizersAreBalls_holds : largeMassMinimizersAreBalls
    := by
  intro α hα
  obtain ⟨R,hR,h⟩ := normalized hα
  refine ⟨R ^ 3 * V, ?_⟩
  intro m hm ρ hρ
  have hv := vpos
  have hm0 : 0 < m := lt_trans (by positivity) hm
  let r := (m / V) ^ (↑(3 : ℕ) : ℝ)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have he : r ^ 3 * V = m := by
    unfold r
    rw [Real.rpow_inv_natCast_pow (by positivity) (by decide), div_mul_cancel₀ _ hv.ne']
  have hRr : R < r := by
    by_contra! hle
    exact hm.not_ge (he.symm.le.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hr.le hle 3) hv.le))
  obtain ⟨c,hc⟩ := h r hRr _ (rescale hr he hρ.1) (minimizerBound hr hα he hρ)
  exact ⟨r • c,r,unscale hr hc⟩

end MathlibExt.Analysis.FlockingMinimizerBallOWR14751Problem005Wanted
