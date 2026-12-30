/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.SimplePole
public import MathlibExt.NumberTheory.PartitionCongruences.ElevenPoleBasis
import Mathlib.Tactic

/-!
# Functions with prescribed poles

For a weight-zero function of level `p`, keep a monic Fourier series
at infinity and a monic Fourier series after clearing the pole and
a power of `p` at zero. Products add all three exponents. The eta
parameters give examples with explicit expansions at both cusps.
-/

open Function UpperHalfPlane PowerSeries ModularForm MetaMathlibExt Filter CongruenceSubgroup
open MetaMathlibExt.phi_sq_mul_phi_sq_ten_eisenstein
open scoped Manifold Topology MatrixGroups

namespace MathlibExt.PartitionCongruences

variable {p m n d i j k : ℕ} {S : Subring ℂ} {f g : ℍ → ℂ} {a b : ℂ⟦X⟧}

/-- A holomorphic function on the upper half-plane invariant under `Γ₀(p)`. -/
public structure Level (p : ℕ) (f : ℍ → ℂ) : Prop where
  holo : MDiff f
  invariant : ∀ γ ∈ Gamma0 p, ∀ z : ℍ, f (γ • z) = f z

/-- Products preserve the level condition. -/
public theorem Level.mul (hf : Level p f) (hg : Level p g) : Level p (f * g) :=
  ⟨hf.holo.mul hg.holo, fun γ h z ↦ by simp only [Pi.mul_apply, hf.invariant γ h, hg.invariant γ h]⟩

/-- A level function with a series over `S` of leading term `q^i` at
infinity. After the Fricke substitution and multiplication by `p^d q^m`,
it has a series over `S` with constant term one. -/
public structure Pole (S : Subring ℂ) (p i m d : ℕ) (f : ℍ → ℂ) (a : ℂ⟦X⟧) : Prop where
  level : Level p f
  fourier : HasQSeries a f
  pivot : Pivot S i a
  fricke : ∃ b ∈ seriesOver S, constantCoeff b = 1 ∧
    HasQSeries b (fun z ↦ (p : ℂ) ^ d * seriesParam z ^ m * f (frickeArg p z))

/-- The exponents of two functions with prescribed leading terms at
both cusps add under multiplication. -/
public theorem Pole.mul (hf : Pole S p i m d f a) (hg : Pole S p j n k g b) :
    Pole S p (i + j) (m + n) (d + k) (f * g) (a * b) := by
  obtain ⟨u, iu, cu, hu⟩ := hf.fricke
  obtain ⟨v, iv, cv, hv⟩ := hg.fricke
  refine ⟨hf.level.mul hg.level, hf.fourier.mul hg.fourier, hf.pivot.mul hg.pivot,
    u * v, mul_mem iu iv, by simp [cu, cv], ?_⟩
  convert hu.mul hv using 1
  funext z
  simp only [Pi.mul_apply, pow_add]
  ring

/-- The constant one has all exponents zero. -/
public theorem Pole.one : Pole S p 0 0 0 1 1 := by
  have h : HasQSeries 1 (1 : ℍ → ℂ) := by simpa using HasQSeries.variable_series.pow 0
  exact ⟨⟨mdifferentiable_const, fun _ _ _ ↦ rfl⟩, h, ⟨1, one_mem _, map_one _, by simp⟩,
    1, one_mem _, map_one _, by simpa using! h⟩

/-- Powers multiply each of the three exponents by the power. -/
public theorem Pole.pow (hf : Pole S p i m d f a) (r : ℕ) :
    Pole S p (r * i) (r * m) (r * d) (f ^ r) (a ^ r) := by
  induction r with
  | zero => simpa using (Pole.one (S := S) (p := p))
  | succ r ih => simpa only [Nat.succ_mul, pow_succ] using ih.mul hf

/-- The complex pentagonal series has coefficients in every subring. -/
public theorem euler_integral : pentagonalSeries ℂ ∈ seriesOver S := by
  refine mem_seriesOver.mpr fun n ↦ ?_
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [coeff_pentagonalSeries_pentagonal]
    exact intCast_mem S _
  · rw [coeff_pentagonalSeries_eq_zero _ hn]
    exact zero_mem _

/-- Expansion by a nonzero factor preserves the coefficient subring. -/
public theorem expand_integral (hp : p ≠ 0) (ha : a ∈ seriesOver S) :
    expand p hp a ∈ seriesOver S := by
  refine mem_seriesOver.mpr fun n ↦ ?_
  rw [coeff_expand]
  split
  · exact mem_seriesOver.mp ha _
  · exact zero_mem _

/-- The reciprocal of a series over a subring with constant coefficient
one also has coefficients in that subring. -/
public theorem inverse_integral (ha : a ∈ seriesOver S) (h : constantCoeff a = 1) :
    a⁻¹ ∈ seriesOver S := by
  let f := toSubring a S (mem_seriesOver.mp ha)
  have he : PowerSeries.map S.subtype f = a := map_toSubring a S _
  rw [← he] at h ⊢
  have hf : constantCoeff f = 1 := by
    apply Subtype.ext
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply] at h
    exact h
  apply mem_seriesOver.mpr
  suffices PowerSeries.map S.subtype (invOfUnit f 1) = (PowerSeries.map S.subtype f)⁻¹ by
    rw [← this]
    intro n
    rw [coeff_map]
    exact (coeff n (invOfUnit f 1)).property
  have hu := congrArg (PowerSeries.map S.subtype) (mul_invOfUnit f 1 hf)
  rw [map_mul, map_one] at hu
  rw [← one_mul ((PowerSeries.map S.subtype) (invOfUnit f 1)),
    ← PowerSeries.inv_mul_cancel _ (show constantCoeff (PowerSeries.map S.subtype f) ≠ 0 by
      rw [h]; exact one_ne_zero), mul_assoc, hu, mul_one]

/-- The Euler quotient remaining after stripping the leading power
from the eta quotient. -/
@[expose] public noncomputable def etaUnit (p : ℕ) [NeZero p] : ℂ⟦X⟧ :=
  expand p (NeZero.ne _) (pentagonalSeries ℂ) * (pentagonalSeries ℂ)⁻¹

/-- At nonzero level, the Euler quotient has coefficients in any subring of `ℂ`. -/
public theorem etaUnit_integral (p : ℕ) [NeZero p] : etaUnit p ∈ seriesOver S :=
  mul_mem (expand_integral _ euler_integral) (inverse_integral euler_integral euler_lead)

/-- At nonzero level, the Euler quotient starts with one. -/
public theorem etaUnit_lead (p : ℕ) [NeZero p] : constantCoeff (etaUnit p) = 1 := by
  simp [etaUnit, euler_lead]

/-- For `p ≠ 0` and `24i + n = pn`, removing `q^i` from the `n`th power of
the level-`p` eta quotient gives the series `etaUnit p ^ n`. -/
public theorem etaUnit_expansion [NeZero p] (he : 24 * i + n = p * n) :
    HasQSeries (etaUnit p ^ n) (fun z ↦ Eta.quotient p z ^ n / seriesParam z ^ i) := by
  apply HasQSeries.unshift i
  rw [etaUnit, partition_series]
  convert quotient_expansion (NeZero.ne p) he using 1
  funext z
  exact mul_div_cancel₀ _ (pow_ne_zero _ (Periodic.qParam_ne_zero _))

/-- The Fourier parameter is holomorphic on the upper half-plane. -/
public theorem param_md : MDiff seriesParam :=
  Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe

/-- For `p ≠ 0` and `24i + n = pn`, the reciprocal of `etaUnit p ^ n`
represents `q^i` divided by the `n`th power of the level-`p` eta quotient. -/
public theorem inverse_etaUnit [NeZero p] (he : 24 * i + n = p * n) :
    HasQSeries (etaUnit p ^ n)⁻¹ (fun z ↦ seriesParam z ^ i / Eta.quotient p z ^ n) := by
  have h := (etaUnit_expansion he).reciprocal (by simp [etaUnit_lead])
    (((Eta.quotient_md (NeZero.ne p)).pow n).div (param_md.pow i)
      (fun z ↦ pow_ne_zero _ (Periodic.qParam_ne_zero _)))
    (fun z ↦ div_ne_zero (pow_ne_zero _ (Eta.quotient_ne (NeZero.ne p) _))
      (pow_ne_zero _ (Periodic.qParam_ne_zero _)))
  convert h using 1
  ext z
  exact (inv_div ..).symm

/-- A passing level-`p` eta table at even exponent `2d` gives a
function with pole order `i` and denominator exponent `d` whenever
`24i = (p - 1) 2d` and `p > 1`. -/
public theorem parameter_pole [NeZero p] (hp : 1 < p) (ht : Eta.table p p (2 * d) = true)
    (he : 24 * i + 2 * d = p * (2 * d)) :
    Pole S p i i d (Eta.quotient p ^ (2 * d)) (X ^ i * etaUnit p ^ (2 * d)) := by
  have hn := NeZero.ne p
  have hl := etaUnit_lead p
  have hi : etaUnit p ^ (2 * d) ∈ seriesOver S := pow_mem (etaUnit_integral p) _
  refine ⟨⟨(Eta.quotient_md hn).pow _, Eta.quotient_invariant (by omega) le_rfl hp ht⟩,
    ?_, ⟨_, hi, by simp [hl], rfl⟩, _, inverse_integral hi (by simp [hl]), by simp [hl], ?_⟩
  · rw [etaUnit, partition_series]
    exact quotient_expansion hn he
  · convert inverse_etaUnit he using 1
    funext z
    have hz := congrArg (fun x : ℂ ↦ x ^ (2 * d)) (Eta.quotient_fricke hn z)
    simp only [mul_pow, pow_mul (Complex.sqrt (p : ℂ)), one_pow] at hz
    simp only [Complex.sqrt, Complex.cpow_ofNat_inv_pow] at hz
    rw [eq_div_iff (pow_ne_zero _ (Eta.quotient_ne hn _)), Pi.pow_apply]
    linear_combination seriesParam z ^ i * hz

end MathlibExt.PartitionCongruences
