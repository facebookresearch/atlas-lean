/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.TwoPhaseSquare.GroundState
import MathlibExt.Analysis.TwoPhaseSquare.Shifts
import MathlibExt.Analysis.TwoPhaseSquare.Compact
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Equality in the ground-state bound

For a smooth test `v`, differences of `v / sine` along segments are controlled by the ground-state
remainder after multiplication by the endpoint sine values. This yields an estimate in terms of
translations of the zero extensions alone and passes directly to the closed graph.
-/

open MeasureTheory Set Filter Topology Function Real InnerProductSpace
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open scoped ContDiff RealInnerProductSpace ENNReal

noncomputable section
namespace MathlibExt.Analysis.TwoPhaseSquare

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "H" => Lp ℝ 2 (volume : Measure E)
local notation "V" => Lp E 2 (volume : Measure E)
local notation "ψ" => square.indicator sine

variable {f u : H} {G g : V}

private lemma segment_weight (x h : E) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (ψ x * ψ (x + h)) ^ 2 ≤ sine (x + t • h) ^ 2 := by
  by_cases hx : x ∈ square
  case neg => simp [hx, sq_nonneg]
  by_cases hy : x + h ∈ square
  case neg => simp [hy, sq_nonneg]
  have e (i : Fin 2) (hi : x i ∈ Ioo 0 π) (hj : (x + h) i ∈ Ioo 0 π) :
      sin (x i) * sin ((x + h) i) ≤ sin ((x + t • h) i) := by
    have hs := strictConcaveOn_sin_Icc.concaveOn.2 (Ioo_subset_Icc_self hi)
      (Ioo_subset_Icc_self hj) (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      show (1 - t) * x i + t * (x + h) i = (x + t • h) i by simp; ring] at hs
    have h₁ := mul_le_of_le_one_right (sin_pos_of_pos_of_lt_pi hi.1 hi.2).le
      (sin_le_one ((x + h) i))
    have h₂ := mul_le_of_le_one_left (sin_pos_of_pos_of_lt_pi hj.1 hj.2).le (sin_le_one (x i))
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left h₂ ht.1.le]) hs
  rw [indicator_of_mem hx, indicator_of_mem hy]
  apply pow_le_pow_left₀ (mul_nonneg (sine_pos hx).le (sine_pos hy).le) _ 2
  have h₀ := e 0 hx.1 hy.1
  have h₁ := e 1 hx.2 hy.2
  have pos {z : E} (hz : z ∈ square) (i : Fin 2) : 0 ≤ sin (z i) := by
    fin_cases i
    · exact (sin_pos_of_pos_of_lt_pi hz.1.1 hz.1.2).le
    · exact (sin_pos_of_pos_of_lt_pi hz.2.1 hz.2.2).le
  unfold sine
  rw [mul_mul_mul_comm]
  exact mul_le_mul h₀ h₁ (mul_nonneg (pos hx _) (pos hy _))
    ((mul_nonneg (pos hx _) (pos hy _)).trans h₀)

private lemma increment (x h : E) {v w : E → ℝ} (hv : IsTestFunctionOn square v)
    (hw : ContDiff ℝ ∞ w) (he : v = sine * w) :
    (ψ x * v (x + h) - ψ (x + h) * v x) ^ 2 ≤ ‖h‖ ^ 2 *
      ∫ t in Ioc (0 : ℝ) 1, sine (x + t • h) ^ 2 * ‖fderiv ℝ w (x + t • h)‖ ^ 2 := by
  have e (y) : v y = ψ y * w y := by
    by_cases hy : y ∈ square
    · rw [indicator_of_mem hy, he, Pi.mul_apply]
    · rw [indicator_of_notMem hy, zero_mul]
      exact image_eq_zero_of_notMem_tsupport fun h => hy (hv.2.2 h)
  rw [e x, e (x + h), show ψ x * (ψ (x + h) * w (x + h)) - ψ (x + h) * (ψ x * w x) =
    (ψ x * ψ (x + h)) * (w (x + h) - w x) by ring, mul_pow]
  refine (mul_le_mul_of_nonneg_left (segment_bound hw x h) (sq_nonneg _)).trans ?_
  rw [mul_left_comm, ← integral_const_mul]
  have hc : Continuous (fun t : ℝ => x + t • h) := by fun_prop
  have hd := (((hw.continuous_fderiv (by simp)).comp hc).norm.pow 2)
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
    ((continuous_const.mul hd).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((((sine_smooth.continuous.comp hc).pow 2).mul hd).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self)
    measurableSet_Ioc (fun t ht => ?_)) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (segment_weight x h ht) (sq_nonneg _)

private lemma increment_map (h : E) : ∃ L : H →L[ℝ] H, ∀ u : H,
    L u =ᵐ[volume] fun x => ψ x * u (x + h) - ψ (x + h) * u x := by
  have hb : MemLp ψ ∞ := by
    have hm := sine_smooth.continuous.measurable.indicator square_open.measurableSet
    refine memLp_top_of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
    refine (norm_indicator_le_norm_self _ _).trans ?_
    unfold sine
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (abs_sin_le_one _)
  let k := hb.toLp _
  have ht := hb.comp_measurePreserving (measurePreserving_add_right volume h)
  let t := ht.toLp _
  let P : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let B := P.holderL (volume : Measure E) ∞ 2 2
  refine ⟨(B k).comp (shift h).toContinuousLinearMap - B t, fun u => ?_⟩
  have e₁ : B k (shift h u) =ᵐ[volume] fun x => P (k x) (shift h u x) := P.coeFn_holder _ _
  have e₂ : B t u =ᵐ[volume] fun x => P (t x) (u x) := P.coeFn_holder _ _
  refine (Lp.coeFn_sub (B k (shift h u)) (B t u)).trans ?_
  filter_upwards [e₁, e₂, hb.coeFn_toLp, ht.coeFn_toLp, shift_ae h u] with x h₁ h₂ hk ht' hu
  rw [Pi.sub_apply, h₁, h₂, hu]
  unfold k t
  rw [hk, ht']
  rfl

private lemma proportional (h : (u, g) ∈ dirichlet square) (he : ‖g‖ ^ 2 = 2 * ‖u‖ ^ 2)
    (y : E) : ∀ᵐ x ∂volume, ψ x * u (x + y) = ψ (x + y) * u x := by
  obtain ⟨L, hL⟩ := increment_map y
  have bound (p : H) (k : V) (hp : (p, k) ∈ testPairs square) :
      ‖L p‖ ^ 2 ≤ ‖y‖ ^ 2 * (‖k‖ ^ 2 - 2 * ‖p‖ ^ 2) := by
    obtain ⟨v, hv, ep, ek⟩ := hp
    obtain ⟨w, hw, hc, ev, hi⟩ := ground_identity hv
    have eq : L p =ᵐ[volume] fun x => ψ x * v (x + y) - ψ (x + y) * v x := by
      refine (hL p).trans ?_
      have ep' : p =ᵐ[volume] v := ep
      filter_upwards [ep', (measurePreserving_add_right volume y).quasiMeasurePreserving.ae_eq_comp
        ep'] with x hx hx'
      simp only [comp_apply] at hx'
      rw [hx, hx']
    rw [mass_eq eq, gradient_energy (g := k) (v := v) ek, mass_eq (u := p) (v := v) ep, hi]
    have hq : Continuous (fun x => sine x ^ 2 * ‖fderiv ℝ w x‖ ^ 2) :=
      (sine_smooth.continuous.pow 2).mul ((hw.continuous_fderiv (by simp)).norm.pow 2)
    have hqs : HasCompactSupport (fun x => ‖fderiv ℝ w x‖ ^ 2) :=
      (hc.fderiv ℝ).comp_left (g := fun a => ‖a‖ ^ 2) (by simp)
    exact integrate_segments y ((Lp.memLp _).ae_eq eq).integrable_sq hq
      (hq.integrable_of_hasCompactSupport hqs.mul_left) (fun x => increment x y hv hw ev)
  obtain ⟨f, G, hw, hu, hg⟩ := test_approx h
  have hl := le_of_tendsto_of_tendsto' (((L.continuous.tendsto _).comp hu).norm.pow 2)
    (((hg.norm.pow 2).sub ((hu.norm.pow 2).const_mul 2)).const_mul (‖y‖ ^ 2))
    (fun n => bound _ _ (hw n))
  rw [he, sub_self, mul_zero] at hl
  have hz : L u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hl (sq_nonneg _)))
  have ez := hL u
  rw [hz] at ez
  filter_upwards [ez, Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx hx'
  exact sub_eq_zero.mp (hx.symm.trans hx')

private lemma value_multiple (hf : f =ᵐ[volume] ψ) (h : (u, g) ∈ dirichlet square)
    (he : ‖g‖ ^ 2 = 2 * ‖u‖ ^ 2) : ∃ c : ℝ, u = c • f := by
  have hm := sine_smooth.continuous.measurable.indicator square_open.measurableSet
  have hu := (Lp.stronglyMeasurable u).measurable
  have ha : ∀ᵐ x ∂volume, ∀ᵐ y ∂volume, ψ x * u (x + y) = ψ (x + y) * u x := by
    rw [Measure.ae_ae_comm]
    · exact Eventually.of_forall (proportional h he)
    · exact measurableSet_eq_fun ((hm.comp measurable_fst).mul
        (hu.comp (measurable_fst.add measurable_snd)))
        ((hm.comp (measurable_fst.add measurable_snd)).mul (hu.comp measurable_fst))
  obtain ⟨x, hx, hs⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (square_open.measure_pos volume square_connected.nonempty).ne' (ae_restrict_of_ae ha)
  have hp : ψ x ≠ 0 := by rw [indicator_of_mem hx]; exact (sine_pos hx).ne'
  refine ⟨u x / ψ x, Lp.ext ?_⟩
  filter_upwards [hf, Lp.coeFn_smul (u x / ψ x) f,
    (measurePreserving_sub_right volume x).quasiMeasurePreserving.ae hs] with y hy hsm e
  rw [hsm, Pi.smul_apply, hy, smul_eq_mul]
  rw [add_sub_cancel] at e
  field_simp
  nlinarith only [e]

/-- For a Dirichlet pair whose squared gradient norm equals twice the squared value norm on
the open square of side `π`, both components are the same real multiple of the corresponding
components of the zero-extended sine pair. -/
public lemma ground_unique (hf : f =ᵐ[volume] ψ)
    (hG : G =ᵐ[volume] square.indicator (gradient sine)) (hfg : (f, G) ∈ dirichlet square)
    (h : (u, g) ∈ dirichlet square) (he : ‖g‖ ^ 2 = 2 * ‖u‖ ^ 2) :
    ∃ c : ℝ, u = c • f ∧ g = c • G := by
  obtain ⟨c, hc⟩ := value_multiple hf h he
  refine ⟨c, hc, ?_⟩
  have eg := sine_weak hf hG h
  have eG := sine_weak hf hG hfg
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at eG
  rw [hc, real_inner_smul_right, real_inner_self_eq_norm_sq] at eg
  rw [hc, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at he
  suffices ‖g - c • G‖ ^ 2 = 0 from sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp this))
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm G g, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, he, eg, eG]
  ring

end MathlibExt.Analysis.TwoPhaseSquare
