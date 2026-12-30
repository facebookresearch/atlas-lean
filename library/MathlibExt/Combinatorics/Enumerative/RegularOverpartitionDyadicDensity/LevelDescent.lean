/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.CoefficientModules
public import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.LevelThreeReduction
import MathlibExt.NumberTheory.ModularForms.StrictPeriodsGamma0

/-!
# Removing the power of two from the level modulo two

Multiply a form by successive powers of the discriminant quotient, then trace down
to level three. The difference from the identity term eventually has coefficients
in an additive subgroup containing no odd integers. This suffices for reduction
using the triangular system of level-three forms.
-/

namespace MetaMathlibExt.RegularOverpartitionDyadicDensity

open UpperHalfPlane ModularForm CongruenceSubgroup PowerSeries
open scoped MatrixGroups

local notation "𝕢" => Function.Periodic.qParam
local notation "Z" => PowerSeries ℤ
local notation "liftQ" => PowerSeries.map (Int.castRingHom ℂ)
local notation "red" => PowerSeries.map (Int.castRingHom (ZMod 2))
local notation "Γ₃" => (Gamma0 3 : Subgroup (GL (Fin 2) ℝ))

variable {N : ℕ} [NeZero N] {k : ℤ}

private theorem trace_sums (g : ModularForm (Gamma0 N) k) (a : Z)
    (ha : qExpansion 1 g = liftQ a) (z : ℍ) :
    HasSum (fun n => coeff n (qExpansion 1 (ModularForm.trace Γ₃ g) - liftQ a) * 𝕢 1 z ^ n)
      ((⇑(ModularForm.trace Γ₃ g) - ⇑g) z) := by
  have hu := ModularForm.hasSum_qExpansion g one_pos (one_mem_strictPeriods_Gamma0 N) z
  rw [ha] at hu
  simpa only [map_sub, sub_mul, Pi.sub_apply] using
    (ModularForm.hasSum_qExpansion (ModularForm.trace Γ₃ g) one_pos
      (one_mem_strictPeriods_Gamma0 3) z).sub hu

private theorem trace_finite (g : ModularForm (Gamma0 N) k) (a : Z)
    (ha : qExpansion 1 g = liftQ a) (d : ℕ) (hk : k = 6 * (d : ℤ)) :
    ∃ (P : PowerSeries ℂ) (B : Submodule ℤ ℂ), B.FG ∧ (∀ n, coeff n P ∈ B) ∧
      ∀ z : ℍ, HasSum (fun n => coeff n P * 𝕢 1 z ^ n) ((⇑(ModularForm.trace Γ₃ g) - ⇑g) z) := by
  subst k
  obtain ⟨B, hB, hb⟩ := levelThree_coefficients d (ModularForm.trace Γ₃ g)
  refine ⟨_, B ⊔ Submodule.span ℤ {(1 : ℂ)}, hB.sup (Submodule.fg_span_singleton _),
    fun n => ?_, trace_sums g a ha⟩
  rw [map_sub, coeff_map, Int.coe_castRingHom]
  refine Submodule.sub_mem _ (Submodule.mem_sup_left (hb n)) (Submodule.mem_sup_right ?_)
  exact Submodule.mem_span_singleton.mpr ⟨coeff n a, by rw [zsmul_eq_mul, mul_one]⟩

private theorem trace_span (g : ModularForm (Gamma0 N) k) (a : Z)
    (d : ℕ) (hk : k = 6 * (d : ℤ))
    (A : AddSubgroup ℂ) (hA : ∀ z : ℤ, (z : ℂ) ∈ A → 2 ∣ z)
    (h : ∀ n, coeff n (qExpansion 1 (ModularForm.trace Γ₃ g) - liftQ a) ∈ A) :
    red a ∈ powerSpan levelThreeSeries (2 * d + 1) := by
  subst k
  refine levelThree_reduction d (ModularForm.trace Γ₃ g) A hA a (fun n => ?_)
  simpa only [map_sub, coeff_map, Int.coe_castRingHom] using h n

private theorem outside {M : ℕ} (ht : ∃ t : ℕ, M = 2 ^ t)
    {γ : SL(2, ℤ)} (h3 : γ ∈ Gamma0 3) (hn : γ ∉ Gamma0 (3 * M)) :
    γ ∉ Gamma0 M := by
  intro h
  have hc : Nat.Coprime 3 M := by
    obtain ⟨t, rfl⟩ := ht
    exact (by decide : Nat.Coprime 3 2).pow_right _
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at h3 h hn
  rw [Nat.cast_mul] at hn
  exact hn ((Nat.isCoprime_iff_coprime.mpr hc).mul_dvd h3 h)

/-- For a positive power of two `M = 2^t` (including `t = 0`), a form of weight
`6d` with natural `d` on `Γ₀(3M)` with integral width-one expansion has reduction
modulo two in the span of finitely many powers of the level-three divisor series. -/
public theorem level_descent {M : ℕ} [NeZero M] (ht : ∃ t : ℕ, M = 2 ^ t) (d : ℕ)
    (f : ModularForm (Gamma0 (3 * M)) (6 * (d : ℤ))) (a : Z) (ha : qExpansion 1 f = liftQ a) :
    ∃ n : ℕ, red a ∈ powerSpan levelThreeSeries n := by
  obtain ⟨H, u, O, hO, hH, hu, hslash⟩ := descent_factor ht (dvd_mul_left M 3)
  let K := (Gamma0 (3 * M) : Subgroup (GL (Fin 2) ℝ))
  let t := K.relIndex Γ₃ - 1
  let g (n : ℕ) := f.mul (H.pow n)
  let b (n : ℕ) := a * u ^ n
  let D (n : ℕ) := d + n * (2 * (M - 1))
  have hk (n : ℕ) :
      6 * (d : ℤ) + n * (12 * ((M : ℤ) - 1)) = 6 * (D n : ℤ) := by
    have hm := Nat.pos_of_ne_zero (NeZero.ne M)
    dsimp only [D]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 1 ≤ M from hm)]
    push_cast
    ring
  have hb (n : ℕ) : qExpansion 1 (g n) = liftQ (b n) := by
    have hper := one_mem_strictPeriods_Gamma0 (3 * M)
    dsimp only [g, b]
    rw [ModularForm.qExpansion_mul one_pos hper, ModularForm.qExpansion_pow one_pos hper,
      ha, hH, map_mul, map_pow]
  obtain ⟨B, hB, hinit⟩ := common_expansionGroup M O
    (fun i : Fin t => ⇑(ModularForm.trace Γ₃ (g i)) - ⇑(g i))
    (fun i => trace_finite (g i) (b i) (hb i) (D i) (hk i))
  obtain ⟨e, he⟩ := expansionGroup_even M B hB
  let m := e + t
  obtain ⟨A, hA, hcoeff⟩ := he (m + 1 - t) (by dsimp [m]; omega)
  obtain ⟨x, hx, hgap⟩ := trace_mul_pow_sub_mem (G := Γ₃) f H (expansionGroup M B)
    (by
      rintro _ ⟨γ, hγ, rfl⟩ hnot
      have hn : γ ∉ Gamma0 (3 * M) := fun h => hnot ⟨γ, h, rfl⟩
      obtain ⟨P, hP⟩ := hslash γ (outside ht hγ hn)
      let v := fun z : ℍ => ((H : ℍ → ℂ) ∣[(12 * ((M : ℤ) - 1))] γ) z / 2
      refine ⟨v, ?_, expansionGroup_mul B P v hP⟩
      funext z
      change ((H : ℍ → ℂ) ∣[(12 * ((M : ℤ) - 1))] γ) z = (2 : ℂ) * v z
      exact (mul_div_cancel₀ _ two_ne_zero).symm)
    (fun n hn => hinit ⟨n, hn⟩) m
  have hq (z : ℍ) := trace_sums (g m) (b m) (hb m) z
  have hs := hcoeff (qExpansion 1 (ModularForm.trace Γ₃ (g m)) - liftQ (b m)) x hx (by
    intro z
    have hs := hq z
    change ⇑(ModularForm.trace Γ₃ (g m)) - ⇑(g m) = (2 : ℍ → ℂ) ^ (m + 1 - t) * x at hgap
    rw [hgap, Pi.mul_apply, Pi.pow_apply] at hs
    exact hs)
  have h := trace_span (g m) (b m) (D m) (hk m) A hA hs
  simpa only [b, map_mul, map_pow, hu, one_pow, mul_one] using
    (show ∃ n, red (b m) ∈ powerSpan levelThreeSeries n from ⟨_, h⟩)

end MetaMathlibExt.RegularOverpartitionDyadicDensity
