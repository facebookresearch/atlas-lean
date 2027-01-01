/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PedOverpartitionsDissectionsDefs
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientThreeDissection
import MathlibExt.Combinatorics.Enumerative.Partition.FourthEulerThreeDissection
import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesF2DivF1SqDissection
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProductCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesComplete

/-!
# Congruences modulo 64 for `[9, 18]`-overpartitions with even parts distinct

For each natural number `α`, the generating series on the progression
`3^(4α + 2)n + (3^(4α + 3) + 1)/4` is congruent modulo 64 to `12 f₁⁴ f₃⁶ / f₂²`,
where `fₖ` is the Euler product in `qᵏ`. Three further congruences compare individual
counts on pairs of arithmetic progressions.
-/

open PowerSeries

namespace MetaMathlibExt

local notation "𝔣" => qEulerProduct

namespace PedNineEighteen

open regularTripartitionComplete

local notation "E" => PowerSeries.expand 3 (by decide)
local notation "P" => PowerSeries.mk pedNineEighteen

private lemma first_extraction :
    𝔣 1 ^ 4 * PowerSeries.mk (fun n => coeff (3 * n + 1) P) = 𝔣 2 ^ 2 * 𝔣 3 ^ 2 := by
  have h : E (𝔣 1 ^ 4 * 𝔣 12 ^ 3 * 𝔣 3) * P =
      E (𝔣 4 * 𝔣 6 ^ 6 * 𝔣 1) + X * E (𝔣 2 ^ 2 * 𝔣 3 ^ 3 * 𝔣 12 ^ 3) +
        X ^ 2 * E (2 * 𝔣 2 * 𝔣 6 ^ 3 * 𝔣 12 ^ 3 * 𝔣 1) := by
    simp (disch := decide) only [map_mul, map_pow, map_ofNat, expand_qEulerProduct]
    norm_num1
    have unit : IsUnit (𝔣 1) := by
      simp [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qEulerProduct]
    apply unit.mul_right_inj.mp
    linear_combination (𝔣 3 ^ 4 * 𝔣 36 ^ 2) * pedNineEighteen_generatingFunction +
      f4_div_f1_dissection
  have u : IsUnit (𝔣 12 ^ 3 * 𝔣 3) := by
    simp (disch := decide) [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qEulerProduct]
  apply u.mul_right_inj.mp
  linear_combination (extract_three_slices h).2.1

-- The coefficient of the quadratic term of a squared three-dissection is `b² + 2ac`.
private lemma square_extraction (a b c d g F : ℤ⟦X⟧)
    (h : E d * F = (E a + X * E b + X ^ 2 * E c) ^ 2 * E g) :
    d * PowerSeries.mk (fun n => coeff (3 * n + 2) F) = (b ^ 2 + 2 * a * c) * g := by
  have hd : E d * F = E ((a ^ 2 + 2 * X * b * c) * g) +
      X * E ((2 * a * b + X * c ^ 2) * g) + X ^ 2 * E ((b ^ 2 + 2 * a * c) * g) := by
    rw [h]
    simp only [map_add, map_mul, map_pow, map_ofNat, expand_X]
    ring
  exact (extract_three_slices hd).2.2

private lemma initial_product :
    𝔣 1 ^ 12 * PowerSeries.mk (fun n => pedNineEighteen (9 * n + 7)) =
      12 * 𝔣 2 ^ 6 * 𝔣 3 ^ 6 := by
  let F := PowerSeries.mk (fun n => coeff (3 * n + 1) P)
  have h := square_extraction (𝔣 2 ^ 4 * 𝔣 3 ^ 6) (2 * 𝔣 1 * 𝔣 2 ^ 3 * 𝔣 3 ^ 3 * 𝔣 6 ^ 3)
    (4 * 𝔣 1 ^ 2 * 𝔣 2 ^ 2 * 𝔣 6 ^ 6) ((𝔣 1 ^ 8 * 𝔣 6 ^ 3) ^ 2) (𝔣 1 ^ 2) F (by
      simp (disch := decide) only [map_mul, map_pow, map_ofNat, expand_qEulerProduct]
      norm_num1
      have unit : IsUnit (𝔣 1 ^ 4) := by
        simp [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qEulerProduct]
      apply unit.mul_right_inj.mp
      have hh : 𝔣 1 ^ 2 * (𝔣 6 ^ 4 * 𝔣 9 ^ 6 +
          X * (2 * 𝔣 3 * 𝔣 6 ^ 3 * 𝔣 9 ^ 3 * 𝔣 18 ^ 3) +
          X ^ 2 * (4 * 𝔣 3 ^ 2 * 𝔣 6 ^ 2 * 𝔣 18 ^ 6)) = 𝔣 2 * 𝔣 3 ^ 8 * 𝔣 18 ^ 3 := by
        linear_combination -f2_div_f1_sq_dissection
      have h₁ : 𝔣 1 ^ 4 * F = 𝔣 2 ^ 2 * 𝔣 3 ^ 2 := first_extraction
      linear_combination (𝔣 3 ^ 8 * 𝔣 18 ^ 3) ^ 2 * h₁ -
        𝔣 3 ^ 2 * congrArg (fun z : ℤ⟦X⟧ => z ^ 2) hh)
  have he (n : ℕ) : coeff (3 * n + 2) F = pedNineEighteen (9 * n + 7) := by
    simp only [F, coeff_mk, show 3 * (3 * n + 2) + 1 = 9 * n + 7 by ring]
  simp_rw [he] at h
  have u : IsUnit (𝔣 1 ^ 4 * 𝔣 6 ^ 6) := by
    simp (disch := decide) [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qEulerProduct]
  apply u.mul_right_inj.mp
  linear_combination h

local notation "ρ" => PowerSeries.map (Int.castRingHom (ZMod 64))

-- The Euler congruence modulo 16 suffices because the prefactor is a multiple of four.
private lemma initial_reduction {θ : ℤ⟦X⟧} (ht : 𝔣 1 ^ 2 = 𝔣 2 * θ) :
    ρ (PowerSeries.mk (fun n => pedNineEighteen (9 * n + 7))) = ρ (12 * (θ ^ 2 * 𝔣 3 ^ 6)) := by
  have h : ρ (12 * 𝔣 1 ^ 16) = ρ (12 * 𝔣 2 ^ 8) := by
    ext n
    simp only [coeff_map, Int.coe_castRingHom, ZMod.intCast_eq_intCast_iff, coeff_ofNat_mul]
    have hc : coeff n (𝔣 1 ^ 16) ≡ coeff n (𝔣 2 ^ 8) [ZMOD 16] :=
      qEulerProduct_iterated_primePower_congruence 2 4 1 1 1 Nat.prime_two
        (by decide) (by decide) (by decide) (by decide) n
    exact (hc.mul_left' (c := 12)).of_dvd (by decide)
  have u : IsUnit (𝔣 1 ^ 12 * 𝔣 2 ^ 2) := by
    simp (disch := decide) [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qEulerProduct]
  apply (u.map ρ).mul_right_inj.mp
  rw [← map_mul, ← map_mul]
  calc
    _ = ρ ((12 * 𝔣 2 ^ 8) * 𝔣 3 ^ 6) := by
      congr 1
      linear_combination 𝔣 2 ^ 2 * initial_product
    _ = ρ ((12 * 𝔣 1 ^ 16) * 𝔣 3 ^ 6) := by rw [map_mul, ← h, ← map_mul]
    _ = _ := by
      congr 1
      linear_combination 12 * 𝔣 1 ^ 12 * 𝔣 3 ^ 6 * congrArg (fun z : ℤ⟦X⟧ => z ^ 2) ht

-- As in `cube_split`, only degrees congruent to 0 or 1 modulo 3 occur.
private lemma theta_split {θ : ℤ⟦X⟧} (ht : 𝔣 1 ^ 2 = 𝔣 2 * θ) :
    ∃ b : ℤ⟦X⟧, θ = E (E θ) - 2 * X * E b := by
  have u : IsUnit (𝔣 2 * 𝔣 3) := by
    simp (disch := decide) [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qEulerProduct]
  obtain ⟨b, hb⟩ := u.dvd (a := 𝔣 1 * 𝔣 6 ^ 2)
  have h₃ := congrArg E hb
  have h₉ := congrArg E (congrArg E ht)
  simp (disch := decide) only [map_mul, map_pow, expand_qEulerProduct] at h₃ h₉
  norm_num1 at h₃ h₉
  refine ⟨b, ?_⟩
  have v : IsUnit (𝔣 2 * 𝔣 6 * 𝔣 9 * 𝔣 18) := by
    simp (disch := decide) [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qEulerProduct]
  apply v.mul_right_inj.mp
  linear_combination qEulerProduct_sq_div_three_dissection - 𝔣 6 * 𝔣 9 * 𝔣 18 * ht +
    𝔣 2 * 𝔣 6 * 𝔣 9 * h₉ - 2 * X * 𝔣 2 * 𝔣 18 * h₃

-- Squaring the two linear dissections in turn gives an exact eigenvalue and the
-- extra factors of eight in the three classes off the main progression.
private lemma cycle {θ : ℤ⟦X⟧} (ht : 𝔣 1 ^ 2 = 𝔣 2 * θ) :
    let T := 12 * (θ ^ 2 * 𝔣 3 ^ 6)
    ∀ n, coeff (9 * n + 6) T = 9 * coeff n T ∧
      8 ∣ coeff (3 * n + 1) T ∧ 8 ∣ coeff (3 * n + 2) T ∧ 8 ∣ coeff (9 * n + 3) T := by
  intro T
  let U := 12 * ((E θ) ^ 2 * 𝔣 1 ^ 6)
  obtain ⟨b, hb⟩ := theta_split ht
  obtain ⟨c, hc⟩ := cube_split
  have hT : E (1 : ℤ⟦X⟧) * T = E U + X * E (48 * (-(E θ) * b * 𝔣 1 ^ 6)) +
      X ^ 2 * E (48 * (b ^ 2 * 𝔣 1 ^ 6)) := by
    dsimp only [T, U]
    conv_lhs => rw [hb]
    simp (disch := decide) only [map_one, map_mul, map_pow, map_neg, map_ofNat,
      expand_qEulerProduct]
    norm_num1
    ring
  have hU : E (1 : ℤ⟦X⟧) * U = E (12 * (θ ^ 2 * c ^ 2)) +
      X * E (72 * (-(θ ^ 2) * c * 𝔣 3 ^ 3)) + X ^ 2 * E (9 * T) := by
    dsimp only [U, T]
    rw [show 𝔣 1 ^ 6 = (𝔣 1 ^ 3) ^ 2 by ring, hc]
    simp only [map_one, map_mul, map_pow, map_neg, map_ofNat]
    ring
  obtain ⟨h0, h1, h2⟩ := extract_three_slices hT
  obtain ⟨-, h3, h6⟩ := extract_three_slices hU
  simp only [one_mul] at h0 h1 h2 h3 h6
  intro n
  have h0' (m : ℕ) : coeff (3 * m) T = coeff m U := by
    simpa only [coeff_mk] using congrArg (coeff m) h0
  replace h1 := congrArg (coeff n) h1
  replace h2 := congrArg (coeff n) h2
  replace h3 := congrArg (coeff n) h3
  replace h6 := congrArg (coeff n) h6
  simp only [coeff_mk, coeff_ofNat_mul] at h1 h2 h3 h6
  rw [show 9 * n + 6 = 3 * (3 * n + 2) by ring, h0', h6,
    show 9 * n + 3 = 3 * (3 * n + 1) by ring, h0', h1, h2, h3]
  exact ⟨rfl, dvd_mul_of_dvd_left (by decide) _, dvd_mul_of_dvd_left (by decide) _,
    dvd_mul_of_dvd_left (by decide) _⟩

private noncomputable def family (α m : ℕ) : ℤ :=
  pedNineEighteen (3 ^ (4 * α + 2) * m + (3 ^ (4 * α + 3) + 1) / 4)

-- The `9n + 7` series reduces modulo 64 to `12 θ² f₃⁶`. Extracting degrees `9n + 6`
-- multiplies this series by 9, so two extractions fix it modulo 64 since `64 ∣ 12 * (9² - 1)`.
private lemma family_mod {θ : ℤ⟦X⟧} (ht : 𝔣 1 ^ 2 = 𝔣 2 * θ) (α m : ℕ) :
    family α m ≡ coeff m (12 * (θ ^ 2 * 𝔣 3 ^ 6)) [ZMOD 64] := by
  induction α generalizing m with
  | zero =>
    have h := congrArg (coeff m) (initial_reduction ht)
    simp only [coeff_map, Int.coe_castRingHom, ZMod.intCast_eq_intCast_iff, coeff_mk] at h
    exact h
  | succ α ih =>
    have hs : family (α + 1) m = family α (9 * (9 * m + 6) + 6) := by
      unfold family
      congr 1
      rw [Nat.mul_add]
      simp only [pow_add]
      ring_nf
      omega
    rw [hs]
    apply (ih _).trans
    rw [(cycle ht _).1, (cycle ht _).1, coeff_ofNat_mul, Int.modEq_iff_dvd]
    omega

private lemma cleared (α n : ℕ) {θ : ℤ⟦X⟧} (ht : 𝔣 1 ^ 2 = 𝔣 2 * θ) :
    coeff n (𝔣 2 ^ 2 * PowerSeries.mk (family α)) ≡ coeff n (12 * 𝔣 1 ^ 4 * 𝔣 3 ^ 6) [ZMOD 64] := by
  have h : ρ (PowerSeries.mk (family α)) = ρ (12 * (θ ^ 2 * 𝔣 3 ^ 6)) := by
    ext m
    simpa only [coeff_map, Int.coe_castRingHom, ZMod.intCast_eq_intCast_iff, coeff_mk,
      Nat.cast_ofNat] using family_mod ht α m
  have he : ρ (𝔣 2 ^ 2 * PowerSeries.mk (family α)) = ρ (12 * 𝔣 1 ^ 4 * 𝔣 3 ^ 6) := by
    rw [map_mul, h, ← map_mul, show 𝔣 1 ^ 4 = (𝔣 1 ^ 2) ^ 2 by ring, ht]
    congr 1
    ring
  simpa only [coeff_map, Int.coe_castRingHom, ZMod.intCast_eq_intCast_iff, Nat.cast_ofNat] using
    congrArg (coeff n) he

end PedNineEighteen

open PedNineEighteen

/-- **Congruences modulo 64 for [9, 18]-overpartitions with even parts distinct.** Let
$\mathrm{ped}_{9,18}(n)$ be the number of $[9, 18]$-overpartitions of $n$ with even parts
distinct, let $f_k = \prod_{m \ge 1} (1 - q^{km})$, and read congruences between integer power
series in $q$ coefficientwise. For all $\alpha \ge 0$ the following hold modulo $64$, where the
statements about single values hold for every $n \ge 0$:
(73) $f_2^2 \sum_{n \ge 0} \mathrm{ped}_{9,18}\bigl(3^{4\alpha+2} n + (3^{4\alpha+3} + 1)/4\bigr)
q^n \equiv 12 f_1^4 f_3^6$;
(74) $\mathrm{ped}_{9,18}\bigl(3^{4\alpha+5} n + (7 \cdot 3^{4\alpha+4} + 1)/4\bigr) \equiv
\mathrm{ped}_{9,18}\bigl(3^{4\alpha+3} n + (7 \cdot 3^{4\alpha+2} + 1)/4\bigr)$;
(75) $\mathrm{ped}_{9,18}\bigl(3^{4\alpha+5} n + (11 \cdot 3^{4\alpha+4} + 1)/4\bigr) \equiv
\mathrm{ped}_{9,18}\bigl(3^{4\alpha+3} n + (11 \cdot 3^{4\alpha+2} + 1)/4\bigr)$;
(76) $\mathrm{ped}_{9,18}\bigl(3^{4\alpha+6} n + (5 \cdot 3^{4\alpha+5} + 1)/4\bigr) \equiv
\mathrm{ped}_{9,18}\bigl(3^{4\alpha+4} n + (5 \cdot 3^{4\alpha+3} + 1)/4\bigr)$.
All divisions by $4$ are exact.

The paper states (73) with $12 f_1^4 f_3^6 / f_2^2$ on the right; here $f_2^2$ is cleared.

Source: Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with
Even Parts Distinct*, INTEGERS 25 (2025), Article A69, Theorem 4 (`integers-2025-A69-thm-4`). -/
public theorem pedNineEighteen_congruences_mod_sixtyFour (α n : ℕ) :
    coeff n (𝔣 2 ^ 2 *
        PowerSeries.mk fun m => pedNineEighteen (3 ^ (4 * α + 2) * m + (3 ^ (4 * α + 3) + 1) / 4)) ≡
      coeff n (12 * 𝔣 1 ^ 4 * 𝔣 3 ^ 6) [ZMOD 64] ∧
    pedNineEighteen (3 ^ (4 * α + 5) * n + (7 * 3 ^ (4 * α + 4) + 1) / 4) ≡
      pedNineEighteen (3 ^ (4 * α + 3) * n + (7 * 3 ^ (4 * α + 2) + 1) / 4) [ZMOD 64] ∧
    pedNineEighteen (3 ^ (4 * α + 5) * n + (11 * 3 ^ (4 * α + 4) + 1) / 4) ≡
      pedNineEighteen (3 ^ (4 * α + 3) * n + (11 * 3 ^ (4 * α + 2) + 1) / 4) [ZMOD 64] ∧
    pedNineEighteen (3 ^ (4 * α + 6) * n + (5 * 3 ^ (4 * α + 5) + 1) / 4) ≡
      pedNineEighteen (3 ^ (4 * α + 4) * n + (5 * 3 ^ (4 * α + 3) + 1) / 4) [ZMOD 64] := by
  have u : IsUnit (𝔣 2) := by
    simp (disch := decide) [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qEulerProduct]
  obtain ⟨θ, ht⟩ := u.dvd (a := 𝔣 1 ^ 2)
  have step (m : ℕ) (hm : 8 ∣ coeff m (12 * (θ ^ 2 * 𝔣 3 ^ 6))) :
      family α (9 * m + 6) ≡ family α m [ZMOD 64] := by
    refine (family_mod ht α _).trans (Int.ModEq.trans ?_ (family_mod ht α m).symm)
    rw [(cycle ht _).1, Int.modEq_iff_dvd]
    omega
  obtain ⟨-, h1, h2, h3⟩ := cycle ht n
  refine ⟨cleared α n ht, ?_, ?_, ?_⟩
  · convert step (3 * n + 1) h1 using 2 <;> unfold family <;> congr 1 <;>
      simp only [pow_add] <;> ring_nf <;> omega
  · convert step (3 * n + 2) h2 using 2 <;> unfold family <;> congr 1 <;>
      simp only [pow_add] <;> ring_nf <;> omega
  · convert step (9 * n + 3) h3 using 2 <;> unfold family <;> congr 1 <;>
      simp only [pow_add] <;> ring_nf <;> omega

end MetaMathlibExt
