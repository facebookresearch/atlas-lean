/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.TranslatedBranches
import Mathlib.Tactic

/-!
# Principal part of the twisted average

Assume `p` is prime, `Twist p` holds, and the input has pole data
`Pole S p i m d f a`. After the Fricke substitution, only the zero
branch can contribute a pole. It raises the Fourier variable in the
input expansion to its `p`th power and replaces the level-`p²` eta
quotient `Q` by `1 / (p * Q)`. The other branches have finite limits.
-/

open UpperHalfPlane ModularForm Filter PowerSeries Finset
open MetaMathlibExt.phi_sq_mul_phi_sq_ten_eisenstein
open scoped Topology

namespace MathlibExt.PartitionCongruences

/-- Conditions on the level for the eta twist, including the
multiplier table and the integral leading degree. -/
public structure Twist (p : ℕ) : Prop where
  table : Eta.table p (p ^ 2) 1 = true
  degree : 24 * ((p ^ 2 - 1) / 24) + 1 = p ^ 2

/-- The three eta twists meet the multiplier and degree conditions. -/
public theorem twists : Twist 5 ∧ Twist 7 ∧ Twist 11 :=
  ⟨⟨Eta.table25, by decide⟩, ⟨Eta.table49, by decide⟩, ⟨Eta.table121, by decide⟩⟩

/-- Average after multiplying by the `e`th power of the eta ratio
at level `p²`. -/
@[expose] public noncomputable def average (p e : ℕ) (f : ℍ → ℂ) :=
  ModularForm.heckeU 0 p (Eta.quotient (p ^ 2) ^ e * f)

/-- At nonzero level, multiply by the formal twist and extract every
`p`th coefficient. Under `Twist p`, this sends a Fourier expansion of
the input to one of its twisted average. -/
@[expose] public noncomputable def transform (p : ℕ) [NeZero p] (e : ℕ) (a : ℂ⟦X⟧) :=
  PowerSeries.heckeU p ((X ^ ((p ^ 2 - 1) / 24) * etaUnit (p ^ 2)) ^ e * a)

variable {p e m d i : ℕ} {f : ℍ → ℂ} {a : ℂ⟦X⟧} {S : Subring ℂ}

/-- If the eta twist conditions hold, the twisted average at a
nonzero level acts on Fourier series by `transform`. -/
public theorem Twist.series [NeZero p] (h : Twist p) (e : ℕ) (hf : HasQSeries a f) :
    HasQSeries (transform p e a) (average p e f) := by
  have ht : HasQSeries (X ^ ((p ^ 2 - 1) / 24) * etaUnit (p ^ 2)) (Eta.quotient (p ^ 2)) := by
    rw [etaUnit, partition_series]
    simpa only [pow_one] using! quotient_expansion (NeZero.ne (p ^ 2)) (r := 1)
      (h.degree.trans (mul_one _).symm)
  exact average_series (NeZero.ne p) ((ht.pow e).mul hf)

/-- At any nonzero level `transform` preserves the coefficient subring. -/
public theorem transform_integral [NeZero p] (e : ℕ) (ha : a ∈ seriesOver S) :
    transform p e a ∈ seriesOver S := by
  refine mem_seriesOver.mpr fun n ↦ ?_
  rw [transform, coeff_heckeU]
  exact mem_seriesOver.mp (mul_mem
    (pow_mem ((shift_mem_seriesOver _).mpr (etaUnit_integral _)) _) ha) _

/-- With the twist conditions at prime level, the twisted average of
a level function stays at the original level. -/
public theorem Twist.level [Fact p.Prime] (h : Twist p) (e : ℕ) (hf : Level p f) :
    Level p (average p e f) := by
  have hp := Fact.out (p := p.Prime)
  have hm : Level (p ^ 2) (Eta.quotient (p ^ 2)) := by
    refine ⟨Eta.quotient_md (NeZero.ne _), fun γ hγ z ↦ ?_⟩
    simpa only [pow_one] using Eta.quotient_invariant hp.pos (by nlinarith [hp.one_lt])
      (one_lt_pow₀ hp.one_lt (by decide)) h.table γ hγ z
  have hi : Level (p ^ 2) f := by
    refine ⟨hf.holo, fun γ hγ ↦ hf.invariant γ ?_⟩
    rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ ⊢
    rw [Nat.cast_pow] at hγ
    exact dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hγ
  exact ((hm.pow e).mul hi).average

private theorem zero_branch [NeZero p] (z : ℍ) :
    heckeUpperMatrix p 0 • frickeArg p z = frickeArg (p ^ 2) z ∧
    frickeArg (p ^ 2) z = frickeArg p (heckeDiagMatrix p • z) := by
  have hp := NeZero.ne p
  have hn : (p : ℂ) ≠ 0 := NeZero.ne _
  constructor <;> apply UpperHalfPlane.ext
  · rw [coe_heckeUpperMatrix_smul hp, fricke_matrix hp, coe_frickeGL_smul,
      fricke_matrix (NeZero.ne _), coe_frickeGL_smul]
    push_cast
    field_simp
    simp
  · rw [fricke_matrix hp, coe_frickeGL_smul, fricke_matrix (NeZero.ne _),
      coe_frickeGL_smul, coe_heckeDiagMatrix_smul hp]
    push_cast
    rw [sq, mul_assoc]

private theorem main_term [NeZero p] (e d m : ℕ) (f : ℍ → ℂ) (z : ℍ) :
    (p : ℂ) ^ (d + 1 + e) * ((p : ℂ)⁻¹ * (Eta.quotient (p ^ 2) ^ e * f)
        (heckeUpperMatrix p 0 • frickeArg p z)) =
      ((seriesParam z ^ ((p ^ 2 - 1) / 24) / Eta.quotient (p ^ 2) z) ^ e *
        (p ^ d * seriesParam (heckeDiagMatrix p • z) ^ m *
          f (frickeArg p (heckeDiagMatrix p • z)))) /
        seriesParam z ^ (p * m + (p ^ 2 - 1) / 24 * e) := by
  have hp := NeZero.ne p
  have hn : (p : ℂ) ≠ 0 := NeZero.ne _
  have hq : seriesParam z ≠ 0 := Function.Periodic.qParam_ne_zero _
  have he := Eta.quotient_ne (NeZero.ne (p ^ 2)) z
  have hv : Eta.quotient (p ^ 2) (frickeArg (p ^ 2) z) =
      1 / ((p : ℂ) * Eta.quotient (p ^ 2) z) := by
    rw [eq_div_iff (mul_ne_zero hn he), ← mul_assoc, mul_comm _ (p : ℂ), Eta.square_fricke hp]
  have hd : seriesParam (heckeDiagMatrix p • z) = seriesParam z ^ p :=
    PeriodMapPort.Internal.Regularity.M4cP1W2.qParam_heckeDiagMatrix_smul hp z
  rw [(zero_branch z).1, Pi.mul_apply, Pi.pow_apply, hv, (zero_branch z).2, hd,
    pow_add, pow_add, pow_one, pow_add, pow_mul, pow_mul, div_pow, div_pow, one_pow, mul_pow]
  field_simp

/-- At prime level with the twist conditions, if the input has
the prescribed pole data over `S`, its twisted average has pole order
at most `pm + e(p²−1)/24` and denominator exponent at most `d+1+e`
in the principal part over `S`. -/
public theorem Twist.principal [Fact p.Prime] (h : Twist p) (e : ℕ) (hf : Pole S p i m d f a) :
    Principal S p (d + 1 + e) (p * m + (p ^ 2 - 1) / 24 * e) (average p e f) := by
  let t (j : ℕ) (z : ℍ) :=
    (Eta.quotient (p ^ 2) ^ e * f) (heckeUpperMatrix p j • frickeArg p z)
  have ht (j : ℕ) (hj : j ∈ (range p).erase 0) : ∃ c, Tendsto (t j) atImInfty (𝓝 c) :=
    nonzero_branch hf.level hf.fourier.limit (Nat.pos_of_ne_zero (mem_erase.mp hj).1)
      (mem_range.mp (mem_erase.mp hj).2) e
  choose! c hc using ht
  have hs := tendsto_finsetSum (f := t) ((range p).erase 0) hc
  obtain ⟨u, iu, _, qu⟩ := hf.fricke
  have qt : HasQSeries (etaUnit (p ^ 2))⁻¹
      (fun z ↦ seriesParam z ^ ((p ^ 2 - 1) / 24) / Eta.quotient (p ^ 2) z) := by
    simpa only [pow_one] using inverse_etaUnit (p := p ^ 2) (n := 1)
      (h.degree.trans (mul_one _).symm)
  have iq : (etaUnit (p ^ 2))⁻¹ ∈ seriesOver S :=
    inverse_integral (etaUnit_integral _) (etaUnit_lead _)
  have hp := NeZero.ne p
  refine ⟨_, mul_mem (pow_mem iq e) (expand_integral hp iu), _,
    (qt.pow e).mul (qu.expand hp), _,
    ((hs.const_mul (p : ℂ)⁻¹).const_mul ((p : ℂ) ^ (d + 1 + e))).congr'
      (Eventually.of_forall fun z ↦ ?_)⟩
  dsimp only
  rw [average, heckeU_apply _ hp, ← add_sum_erase _ _
    (mem_range.mpr (Nat.pos_of_ne_zero hp)), mul_add, mul_add, main_term e d m f z]
  simp only [Pi.mul_apply, Pi.pow_apply, t, add_sub_cancel_left]

/-- The constant term vanishes after a twisted average at a prime
level satisfying the twist conditions for input with prescribed pole
data when the pivot degree or the twist exponent is positive. -/
public theorem Twist.zero [Fact p.Prime] (h : Twist p) (hf : Pole S p i m d f a)
    (he : 0 < i ∨ 0 < e) : constantCoeff (transform p e a) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, transform, coeff_heckeU, mul_zero,
    coeff_zero_eq_constantCoeff_apply, map_mul]
  rcases he with hi | he
  · rw [tendsto_nhds_unique hf.fourier.limit (hf.limit hi), mul_zero]
  · have hpos : 0 < (p ^ 2 - 1) / 24 := by
      have hp := one_lt_pow₀ (Fact.out (p := p.Prime)).one_lt (by decide : 2 ≠ 0)
      have := h.degree
      omega
    simp [he.ne', hpos.ne']

end MathlibExt.PartitionCongruences
