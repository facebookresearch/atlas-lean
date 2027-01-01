/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.ElevenCoordinates
import Mathlib.Tactic

/-!
# Vanishing of the level eleven curve polynomial

Divide by the twelfth power of the eta quotient. Its order five at
infinity and pole of order five at zero allow the two-cusp test to
recognize a zero series. Apply this test to the two expansions of
the curve polynomial.
-/

open UpperHalfPlane Filter PowerSeries
open MetaMathlibExt.phi_sq_mul_phi_sq_ten_eisenstein
open scoped Manifold Topology

noncomputable section

namespace MathlibExt.PartitionCongruences

/-- Sums preserve the level condition. -/
public theorem Level.add {p : ℕ} {f g : ℍ → ℂ} (hf : Level p f) (hg : Level p g) :
    Level p (f + g) :=
  ⟨hf.holo.add hg.holo, fun γ h z ↦ by simp only [Pi.add_apply, hf.invariant γ h,
    hg.invariant γ h]⟩

namespace Eleven

/-- The eta parameter has a fifth-order zero at infinity and a
fifth-order pole at zero with denominator exponent six. -/
public theorem parameter (S : Subring ℂ) :
    Pole S 11 5 5 6 (Eta.quotient 11 ^ 12) (X ^ 5 * etaUnit 11 ^ 12) :=
  parameter_pole (by decide) Eta.prime_tables.2.2 (by decide)

private theorem vanish (f : ℍ → ℂ) (hl : Level 11 f) (a b : ℂ⟦X⟧)
    (ha : HasQSeries a f ∧ HasQSeries b
      (fun z ↦ 11 ^ 5 * seriesParam z ^ 6 * f (frickeArg 11 z)))
    (ia : X ^ 6 ∣ a) (ib : X ∣ b) : a = 0 := by
  obtain ⟨qa, qb⟩ := ha
  obtain ⟨a', rfl⟩ := ia
  obtain ⟨b', rfl⟩ := ib
  have qa' : HasQSeries (X * a') (f / seriesParam ^ 5) := by
    apply HasQSeries.unshift 5
    rw [← mul_assoc, ← pow_succ]
    convert qa using 1
    funext z
    exact mul_div_cancel₀ _ (pow_ne_zero _ (Function.Periodic.qParam_ne_zero _))
  have qb' : HasQSeries b' (fun z ↦ 11 ^ 5 * seriesParam z ^ 5 * f (frickeArg 11 z)) := by
    apply HasQSeries.unshift 1
    rw [pow_one, pow_one]
    convert qb using 1
    funext z
    simp only [Pi.mul_apply]
    ring
  let t := Eta.quotient 11 ^ 12
  have ht : Level 11 t := (parameter ⊤).level
  have hn (z : ℍ) : t z ≠ 0 := pow_ne_zero _ (Eta.quotient_ne (by decide : 11 ≠ 0) z)
  have hi : Tendsto (f / t) atImInfty (𝓝 0) := by
    have h := qa'.limit.mul (inverse_etaUnit (p := 11) (n := 12) (i := 5) (by decide)).limit
    rw [map_mul, constantCoeff_X, zero_mul, zero_mul] at h
    refine h.congr' (Eventually.of_forall fun z ↦ ?_)
    have hq : seriesParam z ≠ 0 := Function.Periodic.qParam_ne_zero _
    simp only [Pi.div_apply, Pi.pow_apply, t]
    field_simp
  obtain ⟨u, _, hu, qu⟩ := (parameter ⊤).fricke
  have ho : Tendsto (fun z ↦ (f / t) (frickeArg 11 z)) atImInfty
      (𝓝 (11 * constantCoeff b' / constantCoeff u)) := by
    refine ((qb'.limit.const_mul 11).div qu.limit (by simp [hu])).congr'
      (Eventually.of_forall fun z ↦ ?_)
    have hq : seriesParam z ≠ 0 := Function.Periodic.qParam_ne_zero _
    simp only [Pi.div_apply, t]
    push_cast
    field_simp
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hz := zero_of_two_cusps (p := 11) (f := f / t)
    (fun γ h z ↦ by simp only [Pi.div_apply, hl.invariant γ h, ht.invariant γ h])
    (hl.holo.div ht.holo hn) hi ho
  have hf : f = 0 := by
    funext z
    exact (div_eq_zero_iff.mp (congrFun hz z)).resolve_right (hn z)
  rw [hf] at qa
  exact qa.unique (by simpa using! HasQSeries.constant 0)

private def polynomial : ℍ → ℂ :=
  (11 : ℂ) • second ^ 2 - (11 : ℂ) • first ^ 3 + (12 : ℂ) • first * second - first ^ 2 +
    second

private theorem polynomial_level : Level 11 polynomial := by
  obtain ⟨_, hx, hy⟩ := coordinate_levels
  exact (((((hy.pow 2).smul _).sub ((hx.pow 3).smul _)).add
    ((hx.smul _).mul hy)).sub (hx.pow 2)).add hy

private theorem polynomial_series {x y a b : ℂ⟦X⟧}
    (hx : HasQSeries x first) (hy : HasQSeries y second)
    (ha : HasQSeries a (fun z ↦ 11 ^ 2 * seriesParam z ^ 2 * first (frickeArg 11 z)))
    (hb : HasQSeries b (fun z ↦ 11 ^ 3 * seriesParam z ^ 3 * second (frickeArg 11 z))) :
    HasQSeries (equation x y) polynomial ∧ HasQSeries (frickeEquation a b)
      (fun z ↦ 11 ^ 5 * seriesParam z ^ 6 * polynomial (frickeArg 11 z)) := by
  constructor
  · simpa only [equation, polynomial, map_ofNat] using (((((hy.pow 2).smul 11).sub
      ((hx.pow 3).smul 11)).add ((hx.smul 12).mul hy)).sub (hx.pow 2)).add hy
  · have hq := HasQSeries.variable_series
    have h := ((((hb.pow 2).sub (ha.pow 3)).add (((hq.smul 12).mul ha).mul hb)).sub
      (((hq.pow 2).smul 11).mul (ha.pow 2))).add (((hq.pow 3).smul 121).mul hb)
    simp only [map_ofNat] at h
    rw [frickeEquation]
    convert h using 1
    funext z
    simp only [polynomial, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Pi.pow_apply]
    ring

/-- The pole-six basis function, obtained by multiplying the eta
parameter by the weight-two ratio normalized by five. -/
@[expose] public def sixth : ℍ → ℂ := Eta.quotient 11 ^ 12 * ((5 : ℂ)⁻¹ • R)

/-- Its Fourier series, with leading term `X⁴`. -/
@[expose] public def sixthSeries : ℂ⟦X⟧ :=
  X ^ 4 * (etaUnit 11 ^ 12 * (C (5 : ℂ)⁻¹ * (H * G⁻¹)))

private theorem sixth_pole {S : Subring ℂ} (hi : C (5 : ℂ)⁻¹ * (H * G⁻¹) ∈ seriesOver S)
    (hc : constantCoeff (C (5 : ℂ)⁻¹ * (H * G⁻¹)) = 1)
    (hp : Pivot S 4 sixthSeries) : Pole S 11 4 6 6 sixth sixthSeries := by
  obtain ⟨w, iw, cw, qw⟩ := (parameter S).fricke
  have hr := ratio_expansion.smul (5 : ℂ)⁻¹
  refine ⟨(parameter S).level.mul (coordinate_levels.1.smul _), ?_, hp,
    w * (C (5 : ℂ)⁻¹ * (H * G⁻¹)), mul_mem iw hi, by simp [cw, hc], ?_⟩
  · apply HasQSeries.unshift 1
    rw [sixthSeries, pow_one, pow_one, ← mul_assoc, ← pow_succ', ← mul_assoc]
    convert (parameter S).fourier.mul hr using 1
    funext z
    simp only [sixth, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
    ring
  · convert qw.mul hr using 1
    funext z
    simp only [sixth, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, ratio_fricke]
    push_cast
    ring

/-- Over any subring of `ℂ` containing `1/3000`, the two Fourier
coordinates satisfy the level eleven curve equation and the displayed
equation for the first coordinate. The functions of pole orders two,
three, four and six have the indicated pivots at both cusps. Order
five is given by `parameter`. -/
public theorem basis (S : Subring ℂ) (hs : (3000 : ℂ)⁻¹ ∈ S) :
    ∃ x y : ℂ⟦X⟧,
      3000 * (X ^ 2 * x) = (H * G⁻¹) ^ 2 - 24 * X * (H * G⁻¹) - 456 * X ^ 2 -
        25 * (expand 11 (by decide) E * G⁻¹ ^ 2) ∧ equation x y = 0 ∧
      Pole S 11 1 2 2 first x ∧ Pole S 11 2 3 3 second y ∧
      Pole S 11 3 4 4 (first ^ 2 - second) (x ^ 2 - y) ∧ Pole S 11 4 6 6 sixth sixthSeries := by
  obtain ⟨x, y, qx, qy, hx, jx, jy⟩ := coordinate_expansions
  obtain ⟨a, b, qa, qb, ha, hb⟩ := fricke_expansions
  obtain ⟨ig, ih, ie⟩ := input_integral S
  obtain ⟨cg, ch, ce⟩ := input_leads
  have ir := inverse_integral ig cg
  have iu := mul_mem ih ir
  have cu : constantCoeff (H * G⁻¹) = 5 := by simp [cg, ch]
  have cw : constantCoeff (E * G⁻¹ ^ 2) = 1 := by simp [ce, cg]
  obtain ⟨ca, cb, ia, ib⟩ := fricke_coordinates hs iu (mul_mem ie (pow_mem ir 2)) cu cw ha hb
  have he := curve jx jy ca cb (polynomial_series qx qy qa qb) (vanish polynomial polynomial_level)
  have ix := first_integral hs iu (mul_mem (expand_integral (by decide : 11 ≠ 0) ie)
    (pow_mem ir 2)) hx
  have h5 : (5 : ℂ)⁻¹ ∈ S := by
    rw [show (5 : ℂ)⁻¹ = 600 * (3000 : ℂ)⁻¹ by norm_num]
    exact mul_mem (by norm_num) hs
  have i5 : C (5 : ℂ)⁻¹ ∈ seriesOver S := by
    refine mem_seriesOver.mpr fun n ↦ ?_
    rw [coeff_C]
    split
    · exact h5
    · exact zero_mem _
  have cr : constantCoeff (C (5 : ℂ)⁻¹ * (H * G⁻¹)) = 1 := by norm_num [cu]
  have it : etaUnit 11 ^ 12 ∈ seriesOver S := pow_mem (etaUnit_integral _) _
  obtain ⟨px, py, p4, _, p6⟩ := fourier_pivots jx jy he ix it (mul_mem i5 iu)
    (by simp [etaUnit_lead]) cr
  obtain ⟨_, _, fw, _, _⟩ := fricke_pivots ia ib it (mul_mem i5 iu) ca cb
    (by simp [etaUnit_lead]) cr
  obtain ⟨w, iw, cw', hw⟩ := fw
  rw [pow_zero, one_mul] at hw
  obtain ⟨_, lx, ly⟩ := coordinate_levels
  refine ⟨x, y, hx, he, ⟨lx, qx, px, a, ia, ca, by simpa using qa⟩,
    ⟨ly, qy, py, b, ib, cb, by simpa using qb⟩,
    ⟨(lx.pow 2).sub ly, (qx.pow 2).sub qy, p4, w, iw, cw', ?_⟩, sixth_pole (mul_mem i5 iu) cr p6⟩
  rw [← hw]
  have hf := (qa.pow 2).sub ((HasQSeries.variable_series.smul 11).mul qb)
  rw [map_ofNat] at hf
  convert hf using 1
  funext z
  simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]
  push_cast
  ring

end Eleven

end MathlibExt.PartitionCongruences
