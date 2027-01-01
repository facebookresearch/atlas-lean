/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.TwoPhaseSquare.Density
public import MathlibExt.Analysis.TwoPhaseSquare.Rayleigh
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Replacing material in one square

The local cost subtracts the linear part of the change in mass. The omitted quadratic term
has the favorable sign in the Rayleigh comparison. Young's inequality controls the interaction
of the constant-field construction with the local oscillation of the actual gradient.
-/

open MeasureTheory Set Filter Topology Function InnerProductSpace
open MathlibExt.Analysis.TwoPhaseEigenvalueOptimalDesignOWR12180Problem001Wanted
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open scoped ContDiff RealInnerProductSpace

noncomputable section
namespace MathlibExt.Analysis.TwoPhaseSquare

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "H" => Lp ℝ 2 (volume : Measure E)
local notation "V" => Lp E 2 (volume : Measure E)

variable {Ω A B : Set E} {a s ε l μ : ℝ} {u : H} {g : V} {v : E → ℝ} {z : E}

/-- Energy-density change from replacing `A` by `B` and adding `v` to the value `u` with
gradient `g`, minus `μ` times the linearized change in squared value. Conductivities are `a`
on the indicated set and `1` off it. -/
@[expose] public def cost (a μ : ℝ) (A B : Set E) (u : H) (g : V) (v : E → ℝ) (x : E) : ℝ :=
  twoPhase a 1 B x * ‖g x + gradient v x‖ ^ 2 - twoPhase a 1 A x * ‖g x‖ ^ 2 -
    2 * μ * (u x * v x)

/-- At a good point the square averages of the squared gradient error, old energy density,
absolute value and phase indicator converge to their pointwise values. -/
@[expose] public def Good (a : ℝ) (A : Set E) (u : H) (g : V) (z : E) : Prop :=
  Tendsto (fun l => (l ^ 2)⁻¹ * ∫ x in patch z l, ‖g x - g z‖ ^ 2) (𝓝[>] 0) (𝓝 0) ∧
  Tendsto (fun l => (l ^ 2)⁻¹ * ∫ x in patch z l, twoPhase a 1 A x * ‖g x‖ ^ 2)
    (𝓝[>] 0) (𝓝 (twoPhase a 1 A z * ‖g z‖ ^ 2)) ∧
  Tendsto (fun l => (l ^ 2)⁻¹ * ∫ x in patch z l, |u x|) (𝓝[>] 0) (𝓝 |u z|) ∧
  Tendsto (fun l => (l ^ 2)⁻¹ * volume.real (patch z l ∩ A)) (𝓝[>] 0)
    (𝓝 (A.indicator (fun _ => (1 : ℝ)) z))

private lemma weight_bound (ha : 0 < a) (ha' : a ≤ 1) (A : Set E) (x : E) :
    0 ≤ twoPhase a 1 A x ∧ twoPhase a 1 A x ≤ 1 := by
  unfold twoPhase
  split <;> simp [ha.le, ha']

private lemma weighted {ν : Measure E} {f : E → E} (ha : 0 < a) (ha' : a ≤ 1)
    (hA : MeasurableSet A) (hf : MemLp f 2 ν) :
    Integrable (fun x => twoPhase a 1 A x * ‖f x‖ ^ 2) ν := by
  have hm : Measurable (twoPhase a 1 A) := Measurable.ite hA measurable_const measurable_const
  refine hf.norm.integrable_sq.bdd_mul (c := 1) hm.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  obtain ⟨h, h'⟩ := weight_bound ha ha' A x
  rwa [Real.norm_of_nonneg h]

/-- For any `L²` value and field, measurable phase and `0 < a ≤ 1`, almost every point is good. -/
public lemma good_ae (ha : 0 < a) (ha' : a ≤ 1) (hA : MeasurableSet A) (u : H) (g : V) :
    ∀ᵐ z ∂volume, Good a A u g z := by
  have hi := weighted ha ha' hA (Lp.memLp g)
  have hu : LocallyIntegrable (fun x => |u x|) := (Lp.memLp u).norm.locallyIntegrable (by norm_num)
  have hx := patch_mean ((locallyIntegrable_const (μ := (volume : Measure E)) (1 : ℝ)).indicator hA)
  simp only [setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one] at hx
  filter_upwards [patch_sq g, patch_mean hi.locallyIntegrable, patch_mean hu, hx]
    with z hz he hu' ha' using ⟨hz, he, hu', ha'⟩

/-- The local cost is integrable for measurable phases, `0 < a ≤ 1`, arbitrary `μ`, an `L²`
value and field, and a smooth compactly supported perturbation. -/
public lemma cost_integrable (ha : 0 < a) (ha' : a ≤ 1) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (μ : ℝ) (u : H) (g : V) (hv : IsTestFunctionOn Ω v) :
    Integrable (cost a μ A B u g v) := by
  obtain ⟨w, k, ew, ek⟩ := test_lift hv
  have hk := (Lp.memLp k).ae_eq ek
  have hw := (Lp.memLp w).ae_eq ew
  exact ((weighted ha ha' hB ((Lp.memLp g).add hk)).sub
    (weighted ha ha' hA (Lp.memLp g))).sub (((Lp.memLp u).integrable_mul hw).const_mul _)

private lemma young {d : ℝ} (hd : 0 < d) (p q : E) :
    ‖p + q‖ ^ 2 ≤ (1 + d) * ‖p‖ ^ 2 + (1 + d⁻¹) * ‖q‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  field_simp
  nlinarith [sq_nonneg (d * ‖p‖ - ‖q‖)]

private lemma shifted_bound {d : ℝ} (hd : 0 < d) (ha : 0 < a) (ha' : a ≤ 1)
    (hl : 0 < l) (hA : MeasurableSet A) (hB : MeasurableSet B) (μ : ℝ) (u : H) (g : V)
    (hv : IsTestFunctionOn (patch z l) v) (hb : ∀ x, ‖v x‖ ≤ l) :
    (∫ x in patch z l, cost a μ A B u g v x) ≤
      (1 + d) * (∫ x in patch z l, twoPhase a 1 B x * ‖g z + gradient v x‖ ^ 2) +
      (1 + d⁻¹) * (∫ x in patch z l, ‖g x - g z‖ ^ 2) -
      (∫ x in patch z l, twoPhase a 1 A x * ‖g x‖ ^ 2) +
      2 * |μ| * l * (∫ x in patch z l, |u x|) := by
  let S := patch z l
  have hfin : volume S ≠ ⊤ := by
    intro e
    have hz := patch_volume z hl
    rw [show patch z l = S from rfl, measureReal_def, e, ENNReal.toReal_top] at hz
    exact (sq_pos_of_pos hl).ne hz
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hfin.lt_top⟩
  have hi : MemLp (fun _ => g z) 2 (volume.restrict S) := memLp_const _
  obtain ⟨w, k, -, ek⟩ := test_lift hv
  have hk := ((Lp.memLp k).ae_eq ek).restrict S
  have hn := (weighted ha ha' hB (hi.add hk)).const_mul (1 + d)
  have hd' := (((Lp.memLp g).restrict S).sub hi).norm.integrable_sq.const_mul (1 + d⁻¹)
  have ho := (weighted ha ha' hA (Lp.memLp g)).integrableOn (s := S)
  have hu : IntegrableOn (fun x => |u x|) S :=
    ((Lp.memLp u).restrict S).norm.integrable (by norm_num)
  have hmass := hu.const_mul (2 * |μ| * l)
  have hi' := ((hn.add hd').sub ho).add hmass
  refine (setIntegral_mono_on (cost_integrable ha ha' hA hB μ u g hv).integrableOn
    hi' (patch_open z l).measurableSet ?_).trans_eq ?_
  · intro x _
    have hσ := weight_bound ha ha' B x
    have hsum : g z + gradient v x + (g x - g z) = g x + gradient v x := by abel
    have h := young hd (g z + gradient v x) (g x - g z)
    rw [hsum] at h
    have h₁ := mul_le_mul_of_nonneg_left h hσ.1
    have h₂ := mul_le_of_le_one_left (by positivity : 0 ≤ (1 + d⁻¹) * ‖g x - g z‖ ^ 2) hσ.2
    have h₃ : -(2 * μ * (u x * v x)) ≤ 2 * |μ| * l * |u x| := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        mul_comm |u x| |v x|, ← mul_assoc]
      gcongr
      exact hb x
    simp only [cost, Pi.add_apply, Pi.sub_apply]
    linarith only [h₁, h₂, h₃]
  · rw [integral_add' ((hn.add hd').sub ho) hmass, integral_sub' (hn.add hd') ho,
      integral_add' hn hd', integral_const_mul, integral_const_mul, integral_const_mul]
    rfl

/-- Let `A` be measurable and `z` a good point for `a, A, u, g`. For `0 < a,s < 1`, any real
`μ` and any `ε > 0`, each sufficiently small open square with lower corner `z` admits a
measurable replacement of area fraction `s` and a smooth perturbation supported compactly
inside it. Their mean cost is less than the harmonic energy at `g z` minus the old energy
density at `z` plus `ε`. -/
public lemma replace_patch (ha : 0 < a) (ha' : a < 1) (hs : 0 < s) (hs' : s < 1)
    (hA : MeasurableSet A) (hz : Good a A u g z) (μ : ℝ) (he : 0 < ε) :
    ∀ᶠ l in 𝓝[>] (0 : ℝ), ∃ B ⊆ patch z l, MeasurableSet B ∧ volume.real B = l ^ 2 * s ∧
      ∃ v : E → ℝ, IsTestFunctionOn (patch z l) v ∧
      (∫ x in patch z l, cost a μ A B u g v x) <
        l ^ 2 * (1 / (s / a + (1 - s)) * ‖g z‖ ^ 2 - twoPhase a 1 A z * ‖g z‖ ^ 2 + ε) := by
  let R := 1 / (s / a + (1 - s)) * ‖g z‖ ^ 2
  let P := twoPhase a 1 A z * ‖g z‖ ^ 2
  have hp : ∀ᶠ l : ℝ in 𝓝[>] 0, 0 < l := self_mem_nhdsWithin
  have ht : Tendsto (fun t => (1 + t) * (R + t)) (𝓝[>] 0) (𝓝 R) := by
    have hc : Continuous (fun t => (1 + t) * (R + t)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨d, hd, hd'⟩ := (hp.and (ht.eventually (gt_mem_nhds (lt_add_of_pos_right R he)))).exists
  have hzero : Tendsto (fun l : ℝ => l) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hv := (((tendsto_const_nhds (x := (1 + d) * (R + d))).add
    (hz.1.const_mul (1 + d⁻¹))).sub hz.2.1).add
    ((hzero.const_mul (2 * |μ|)).mul hz.2.2.1)
  rw [mul_zero, add_zero, mul_zero, zero_mul, add_zero] at hv
  have e : (1 + d) * (R + d) - P < R - P + ε := by linarith
  filter_upwards [hp, hv.eventually (gt_mem_nhds e)] with l hl hsmall
  obtain ⟨B, hB, hm, hsB, v, hv, hc, ht, hb, hE⟩ := exists_layers
    (toDual ℝ E (g z)) z hl ha ha' hs hs' hd
  have htest : IsTestFunctionOn (patch z l) v := ⟨hv, hc, ht⟩
  refine ⟨B, hB, hm, hsB, v, htest, ?_⟩
  have eq (x : E) : ‖toDual ℝ E (g z) + fderiv ℝ v x‖ = ‖g z + gradient v x‖ := by
    rw [← toDual_gradient, ← map_add, LinearIsometryEquiv.norm_map]
  simp_rw [eq, LinearIsometryEquiv.norm_map] at hE
  change (∫ x in patch z l, twoPhase a 1 B x * ‖g z + gradient v x‖ ^ 2) < l ^ 2 * (R + d) at hE
  refine (shifted_bound hd ha ha'.le hl hA hm μ u g htest hb).trans_lt ?_
  have hh := (mul_lt_mul_of_pos_left hsmall (sq_pos_of_pos hl))
  have hnew := mul_lt_mul_of_pos_left hE (by positivity : 0 < 1 + d)
  simp only [mul_add, mul_sub, mul_left_comm (l ^ 2) (1 + d⁻¹),
    mul_left_comm (l ^ 2) (2 * |μ| * l), mul_inv_cancel_left₀ (by positivity : l ^ 2 ≠ 0)] at hh
  unfold P R at *
  linarith only [hh, hnew]

end MathlibExt.Analysis.TwoPhaseSquare
