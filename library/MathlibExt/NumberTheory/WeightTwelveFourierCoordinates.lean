/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.Tactic

/-!
# Coordinates of a weight-twelve form from its first two Fourier coefficients

## References

* J. S. Milne, *Modular Functions and Modular Forms*, version 1.31, §§4.14–4.20.
-/

namespace ModularForm
open ModularFormClass EisensteinSeries UpperHalfPlane
open scoped MatrixGroups

private noncomputable abbrev A : ModularForm 𝒮ℒ 12 := E₄.pow 3
private noncomputable abbrev B : ModularForm 𝒮ℒ 12 := E₆.pow 2
private noncomputable def q (f : ModularForm 𝒮ℒ 12) (i : ℕ) : ℂ := (qExpansion 1 f).coeff i

private lemma qlin (a b : ℂ) (i : ℕ) : q (a • A + b • B) i = a*q A i + b*q B i := by
  change (PowerSeries.coeff i) (qExpansion 1 (⇑(a • A) + ⇑(b • B))) = _
  rw [ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL (a • A) (b • B),map_add]
  change (PowerSeries.coeff i) (qExpansion 1 (a • ⇑A)) +
    (PowerSeries.coeff i) (qExpansion 1 (b • ⇑B)) = _
  rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL a A,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL b B]
  simp [q,smul_eq_mul]

private lemma jets : q A 0 = 1 ∧ q A 1 = 720 ∧ q B 0 = 1 ∧ q B 1 = -1008 := by
  simp only [q,A,B,ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,pow_succ,pow_zero,
    one_mul]
  norm_num [PowerSeries.coeff_mul,Finset.Nat.antidiagonal_succ,E₄_qExpansion_coeff_one,
    E₆_qExpansion_coeff_one,E_qExpansion_coeff_zero _ ⟨2,rfl⟩,E_qExpansion_coeff_zero _ ⟨3,rfl⟩]

/-- **Fourier coordinates in the weight-twelve Eisenstein monomial basis.**
Let $f$ be a complex modular form of weight $12$ for the full modular group, and let $c_0,c_1$
be its constant and linear Fourier coefficients at infinity for $q=\exp(2\pi i\tau)$. In the
basis $E_4^3,E_6^2$, with each Eisenstein series normalized to constant term one, the unique
coordinates of $f$ are $(1008c_0+c_1)/1728$ and $(720c_0-c_1)/1728$, respectively.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), version 1.31 (2017), Example 4.14 and Proposition 4.16 with its basis argument, pp. 54–55, give the dimension and Eisenstein monomial basis (weight $2k$ in Milne's notation). The displayed interpolation constants in the normalized basis are derived here. -/
public theorem level_one_weight_twelve_fourier_coordinates (f : ModularForm 𝒮ℒ 12) :
    let c₀ := (qExpansion 1 f).coeff 0
    let c₁ := (qExpansion 1 f).coeff 1
    ∀ a b : ℂ, f = a • (mcast (b := 12) (by decide) (E₄.pow 3)) +
      b • (mcast (b := 12) (by decide) (E₆.pow 2)) ↔
      a = (1008*c₀+c₁)/1728 ∧ b = (720*c₀-c₁)/1728 := by
  intro c₀ c₁ a b
  change f = a • A + b • B ↔ a = (1008*q f 0+q f 1)/1728 ∧ b = (720*q f 0-q f 1)/1728
  obtain ⟨A₀,A₁,B₀,B₁⟩ := jets
  constructor
  · intro h; rw [h,qlin,qlin,A₀,A₁,B₀,B₁]; exact ⟨by ring,by ring⟩
  · rintro ⟨rfl,rfl⟩; apply sub_eq_zero.mp; apply sturm_bound_levelOne
    apply lt_of_lt_of_le (b := (2 : ℕ∞)) (by decide)
    apply PowerSeries.nat_le_order; intro i hi
    change q (f-_) i=0
    rw [q,FunLike.coe_sub,ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,map_sub]
    change q f i - q (_ • A + _ • B) i = 0
    rw [qlin]; interval_cases i <;> simp only [A₀,B₀,A₁,B₁] <;> ring

end ModularForm
