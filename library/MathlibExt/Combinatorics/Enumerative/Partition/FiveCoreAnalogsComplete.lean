/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.LevelFiveEulerDissection
public import MathlibExt.Combinatorics.Enumerative.Partition.FiveCoreAnalogs
public import MathlibExt.Data.Set.Density
import all MathlibExt.Analysis.SpecialFunctions.JacobiTripleProduct
import all MathlibExt.Combinatorics.Enumerative.Partition.FiveCoreAnalogs
import all MathlibExt.Combinatorics.Enumerative.Partition.LevelFiveEulerDissection
import all MathlibExt.Combinatorics.Enumerative.Partition.OddDistinctsPentagonalRecurrence
import all MathlibExt.Combinatorics.Enumerative.Partition.ReciprocalEulerDissection
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanSummability
import MathlibExt.NumberTheory.QuadraticForms.LegendreThreeSquare
import MathlibExt.NumberTheory.RamanujanFiveDissection

/-!
# Complete arithmetic identities for analogs of the 5-core partition function

This file proves the remaining results from Subhajit Bandyopadhyay and Nayandeep Deka Baruah,
*Arithmetic Identities for Some Analogs of the 5-Core Partition Function*, Journal of Integer
Sequences 27 (2024), Article 24.4.5 (arXiv:2409.02034):

* `theta_level_five_identities` (Lemma 9): seven level-5 theta- and Euler-product identities.
* `fiveCoreCount_identities` (Lemma 11): `c_5(4n+1) = c_5(2n)` and `c_5(5n+4) = 5 c_5(n)`.
* `phiFiveCoreAnalog_eq_fiveCoreCount` (Theorem 2) and `phiFiveCoreAnalog_congruences`
  (Corollary 3).
* `psiFiveCoreAnalog_four_mul_add_three` and `psiFiveCoreAnalog_five_pow_mul` (Theorem 4).
* `psiFiveCoreAnalog_identities` (Theorem 5), `psiFiveCoreAnalog_sign_densities` (Corollary 6),
  `phiFiveCoreAnalog_eq_twenty_mul_psiFiveCoreAnalog` (Corollary 7), and
  `psiFiveCoreAnalog_congruences` (Corollary 8).
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

local notation "𝔣" => qEulerProduct
local notation "Φ" => ramanujanThetaPow 1 1
local notation "Ψ" => ramanujanThetaPow 1 3

namespace FiveCoreAnalogsComplete

open UpperHalfPlane Function
open Analysis.SpecialFunctions.JacobiTripleProduct
open one_div_f1_pow_four_eight_twelve_two_dissection
  (Represents represents_euler represents_X represents_const)
open one_div_f1_cube_f5_two_dissection
  (E E_ne E_pow U U_plus theta_factors factors factors_prod all_minus all_plus odd_minus odd_plus
    level_five dual_level_five represents_sub qParam_level)
open oddDistincts_pentagonal_recurrence (norm_pow_lt)

local notation "𝕢" => Periodic.qParam 1

/-- Expanding the series by `k ≠ 0` represents substitution of `q ^ k` for `q`. -/
public lemma represents_expand {F : ℤ⟦X⟧} {f : ℂ → ℂ} (k : ℕ) (hk : k ≠ 0)
    (hf : Represents F f) : Represents (PowerSeries.expand k hk F) (fun q ↦ f (q ^ k)) := by
  intro τ
  let τ' : ℍ := ⟨(k : ℂ) * τ, by
    simpa using mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)) τ.im_pos⟩
  have hq : 𝕢 τ' = 𝕢 τ ^ k := qParam_level (τ : ℂ) k 1
  have hτ' := hf τ'
  rw [hq] at hτ'
  have inj : Function.Injective (k * ·) := mul_right_injective₀ hk
  apply (inj.hasSum_iff ?_).mp
  · refine hτ'.congr_fun fun n ↦ ?_
    simp [Function.comp_apply, coeff_expand_mul, pow_mul]
  · intro n hn
    have hd : ¬ k ∣ n := by simpa [dvd_def, eq_comm] using hn
    simp [coeff_expand_of_not_dvd _ _ _ hd]

private lemma represents_rescale_neg {F : ℤ⟦X⟧} {f : ℂ → ℂ}
    (hf : Represents F f) : Represents (rescale (-1) F) (fun q ↦ f (-q)) := by
  intro τ
  let τ' : ℍ := ⟨(τ : ℂ) + 1 / 2, by simpa using τ.im_pos⟩
  have hq : 𝕢 τ' = -𝕢 τ := by
    simp only [Periodic.qParam, τ', Complex.ofReal_one, div_one]
    rw [show 2 * ↑Real.pi * Complex.I * ((τ : ℂ) + 1 / 2) =
        2 * ↑Real.pi * Complex.I * (τ : ℂ) + ↑Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hτ' := hf τ'
  rw [hq] at hτ'
  refine hτ'.congr_fun fun n ↦ ?_
  simp only [coeff_rescale, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [neg_pow]
  ring

/-- The formal theta series with positive exponents `i, j` represents Ramanujan’s
theta function at `q ^ i, q ^ j`. -/
public lemma represents_ramanujanThetaPow (i j : ℕ+) :
    Represents (ramanujanThetaPow i j)
      (fun q ↦ ramanujanThetaRaw (q ^ (i : ℕ)) (q ^ (j : ℕ))) := by
  intro τ
  set q := 𝕢 τ
  have hq : ‖q‖ < 1 := Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have hij : (i : ℕ) + (j : ℕ) ≠ 0 := (Nat.add_pos_left i.pos _).ne'
  have hsum : HasSum (ramanujanThetaTerm (q ^ (i : ℕ)) (q ^ (j : ℕ)))
      (ramanujanThetaRaw (q ^ (i : ℕ)) (q ^ (j : ℕ))) := by
    have hpow : ‖q ^ (i : ℕ) * q ^ (j : ℕ)‖ < 1 := by
      rw [← pow_add]
      exact norm_pow_lt hq hij
    exact (ramanujanTheta_summable (q ^ (i : ℕ)) (q ^ (j : ℕ)) hpow).of_norm.hasSum
  have hterm (z : ℤ) : ramanujanThetaTerm (q ^ (i : ℕ)) (q ^ (j : ℕ)) z =
      q ^ (thetaDegree i j z) := by
    rw [term_eq, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    have h1 := twice_triangular (-z)
    have h2 := twice_triangular z
    have h3 := twice_thetaDegree i j z
    have hw : thetaWeight i j z =
        ((i : ℕ) : ℤ) * (2 * (triangular (-z) : ℤ)) +
        ((j : ℕ) : ℤ) * (2 * (triangular z : ℤ)) := by
      dsimp [thetaWeight]
      linear_combination -((i : ℕ) : ℤ) * h1 - ((j : ℕ) : ℤ) * h2
    have heq : (2 : ℤ) * ((thetaDegree i j z : ℕ) : ℤ) =
        2 * (((i : ℕ) * triangular (-z) + (j : ℕ) * triangular z : ℕ) : ℤ) := by
      push_cast
      linarith
    omega
  have hsum' : HasSum (fun z : ℤ ↦ q ^ (thetaDegree i j z))
      (ramanujanThetaRaw (q ^ (i : ℕ)) (q ^ (j : ℕ))) :=
    hsum.congr_fun fun z ↦ (hterm z).symm
  have hfib := (Equiv.sigmaFiberEquiv (thetaDegree i j)).hasSum_iff.mpr hsum'
  have hinner (m : ℕ) :
      HasSum (fun z : {z : ℤ // thetaDegree i j z = m} ↦ q ^ (thetaDegree i j z.1))
        (((ramanujanThetaPow i j).coeff m : ℂ) * q ^ m) := by
    have : Finite {z : ℤ // thetaDegree i j z = m} :=
      Finite.of_equiv _ (thetaFiberEquiv i j m).symm
    let : Fintype {z : ℤ // thetaDegree i j z = m} := Fintype.ofFinite _
    rw [theta_coeff_fiber, Nat.card_eq_fintype_card]
    convert hasSum_fintype (fun z : {z : ℤ // thetaDegree i j z = m} ↦ q ^ (thetaDegree i j z.1))
      using 1
    rw [Finset.sum_congr rfl fun (z : {z : ℤ // thetaDegree i j z = m}) _ ↦ congrArg (q ^ ·) z.2]
    simp
  exact hfib.sigma hinner

private lemma euler_neg {q : ℂ} (h : ‖q‖ < 1) :
    E (-q) 1 = E q 2 ^ 3 / (E q 1 * E q 4) := by
  have he : HasProd (fun n : ℕ ↦ 1 - (-q) ^ (2 * n + 2)) (E q 2) := by
    refine (hasProd_eulerFunction (norm_pow_lt h two_ne_zero)).congr_fun fun n ↦ ?_
    rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul, neg_sq, ← pow_mul]
  have ho : HasProd (fun n : ℕ ↦ 1 - (-q) ^ (2 * n + 1)) (E q 2 ^ 2 / (E q 1 * E q 4)) := by
    rw [← odd_plus h]
    refine (factors_prod (by norm_num) h 2 1 two_ne_zero).congr_fun fun n ↦ ?_
    rw [neg_pow, Odd.neg_one_pow ⟨n, rfl⟩]
    ring
  have hprod := HasProd.even_mul_odd (f := fun n : ℕ ↦ 1 - (-q) ^ (n + 1)) ho he
  have hneg : HasProd (fun n : ℕ ↦ 1 - (-q) ^ (n + 1)) (E (-q) 1) := by
    simpa [E, pow_one] using hasProd_eulerFunction (by simpa using h : ‖-q‖ < 1)
  rw [hneg.unique hprod]
  ring

private lemma phi_eval {q : ℂ} (hq : q ≠ 0) (h : ‖q‖ < 1) :
    ramanujanThetaRaw q q = E q 2 ^ 5 / (E q 1 ^ 2 * E q 4 ^ 2) := by
  have ht := theta_factors (s := 1) (.inl rfl) hq h 1 1 (by decide)
  simp only [one_mul, pow_one, Nat.reduceAdd] at ht
  rw [ht, odd_plus h]
  ring

/-- For nonzero `q` in the unit disc, `f(q, q³) = E₂² / E₁`. -/
public lemma psi_eval {q : ℂ} (hq : q ≠ 0) (h : ‖q‖ < 1) :
    ramanujanThetaRaw q (q ^ 3) = E q 2 ^ 2 / E q 1 := by
  have ht := theta_factors (s := 1) (.inl rfl) hq h 1 3 (by decide)
  simp only [one_mul, pow_one, Nat.reduceAdd] at ht
  have h13 : factors 1 q 4 1 * factors 1 q 4 3 = factors 1 q 2 1 := by
    have hp := HasProd.even_mul_odd (f := fun n : ℕ ↦ 1 + (1 : ℂ) * q ^ (2 * n + 1))
      ((factors_prod (s := 1) (by norm_num) h 4 1 (by decide)).congr_fun fun n ↦ by
        congr 2; congr 1; ring)
      ((factors_prod (s := 1) (by norm_num) h 4 3 (by decide)).congr_fun fun n ↦ by
        congr 2; congr 1; ring)
    exact hp.unique (factors_prod (s := 1) (by norm_num) h 2 1 two_ne_zero)
  rw [ht, mul_assoc, h13, odd_plus h]
  field_simp [E_ne h 1, E_ne h 4]

private lemma chi_neg_mul_f2 :
    (∏' m : ℕ, (1 - X ^ (2 * m + 1)) : ℤ⟦X⟧) * 𝔣 2 = 𝔣 1 := by
  have hm_odd : Multipliable (fun m : ℕ ↦ (1 : ℤ⟦X⟧) - X ^ (2 * m + 1)) := by
    simp_rw [sub_eq_add_neg]
    apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n ↦ Filter.eventually_atTop.mpr ⟨n, ?_⟩
    intro m hm
    rw [order_neg, order_X_pow]
    norm_cast
    omega
  have hm_even := (hasProd_qEulerProduct 2 two_ne_zero).multipliable
  have hp := HasProd.even_mul_odd (f := fun m : ℕ ↦ (1 : ℤ⟦X⟧) - X ^ (1 * (m + 1)))
    (hm_odd.hasProd.congr_fun fun m ↦ by congr 2; omega)
    (hm_even.hasProd.congr_fun fun m ↦ by congr 2; omega)
  exact hp.tprod_eq.symm

private lemma f2_ne_zero : (𝔣 2 : ℤ⟦X⟧) ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  rw [constantCoeff_qEulerProduct (by decide)] at this
  norm_num at this

private lemma rescale_neg_f2 : rescale (-1 : ℤ) (𝔣 2) = 𝔣 2 := by
  ext n
  rw [coeff_rescale, qEulerProduct_eq_expand 2 two_ne_zero]
  by_cases h : 2 ∣ n
  · obtain ⟨k, rfl⟩ := h
    simp [pow_mul]
  · simp [coeff_expand_of_not_dvd _ _ _ h]

private lemma level_five_neg {q : ℂ} (hq : q ≠ 0) (h : ‖q‖ < 1) :
    E q 2 ^ 10 * E q 5 ^ 4 * E q 20 ^ 4 - E q 10 ^ 10 * E q 1 ^ 4 * E q 4 ^ 4 =
      4 * q * E q 1 ^ 3 * E q 2 ^ 2 * E q 4 ^ 3 * E q 5 ^ 5 * E q 20 ^ 5 := by
  have hl := level_five (neg_ne_zero.mpr hq) (by simpa using h : ‖-q‖ < 1)
  have he1 : E (-q) 1 = E q 2 ^ 3 / (E q 1 * E q 4) := euler_neg h
  have he2 : E (-q) 2 = E q 2 := by simp [E]
  have he5 : E (-q) 5 = E q 10 ^ 3 / (E q 5 * E q 20) := by
    have h5 : (-q) ^ 5 = -(q ^ 5) := by ring
    simpa [E, h5, ← pow_mul] using euler_neg (norm_pow_lt h (by decide : (5 : ℕ) ≠ 0))
  have he10 : E (-q) 10 = E q 10 := by
    have h10 : (-q) ^ 10 = q ^ 10 := by ring
    simp [E, h10]
  rw [he1, he2, he5, he10] at hl
  field_simp [E_ne h 1, E_ne h 2, E_ne h 4, E_ne h 5, E_ne h 10, E_ne h 20] at hl
  linear_combination -hl

private lemma analytic_9f {q : ℂ} (hq : q ≠ 0) (h : ‖q‖ < 1) :
    E q 5 ^ 5 * E q 4 * E (-q) 1 * E q 2 -
        4 * q ^ 3 * E q 20 ^ 5 * E q 1 * E (-q) 1 * E q 2 =
      E (-q) 5 ^ 5 * E q 1 * E q 4 * E q 2 +
        2 * q * E q 10 ^ 5 * E q 1 * E q 4 * E (-q) 1 := by
  have h1 := level_five hq h
  have h2 := level_five (pow_ne_zero 2 hq) (norm_pow_lt h two_ne_zero)
  simp only [E_pow, Nat.reduceMul] at h2
  have hm := level_five_neg hq h
  have he1 : E (-q) 1 = E q 2 ^ 3 / (E q 1 * E q 4) := euler_neg h
  have he5 : E (-q) 5 = E q 10 ^ 3 / (E q 5 * E q 20) := by
    have h5 : (-q) ^ 5 = -(q ^ 5) := by ring
    simpa [E, h5, ← pow_mul] using euler_neg (norm_pow_lt h (by decide : (5 : ℕ) ≠ 0))
  rw [he1, he5]
  have e1 := E_ne h 1
  have e2 := E_ne h 2
  have e4 := E_ne h 4
  have e5 := E_ne h 5
  have e10 := E_ne h 10
  have e20 := E_ne h 20
  let X := q * E q 2 * E q 10 ^ 3 / (E q 1 ^ 3 * E q 5)
  let Y := q ^ 2 * E q 4 * E q 20 ^ 3 / (E q 2 ^ 3 * E q 10)
  have hX : E q 2 ^ 2 * E q 5 ^ 4 / (E q 1 ^ 4 * E q 10 ^ 2) = 1 + 4 * X := by
    dsimp [X]; field_simp; linear_combination h1
  have hY : E q 4 ^ 2 * E q 10 ^ 4 / (E q 2 ^ 4 * E q 20 ^ 2) = 1 + 4 * Y := by
    dsimp [Y]; field_simp; linear_combination h2
  have hX0 : X ≠ 0 := by
    dsimp [X]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hq e2) (pow_ne_zero 3 e10))
      (mul_ne_zero (pow_ne_zero 3 e1) e5)
  have hY0 : Y ≠ 0 := by
    dsimp [Y]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq) e4) (pow_ne_zero 3 e20))
      (mul_ne_zero (pow_ne_zero 3 e2) e10)
  have h1X : 1 + 4 * X ≠ 0 := by
    rw [← hX]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 e2) (pow_ne_zero 4 e5))
      (mul_ne_zero (pow_ne_zero 4 e1) (pow_ne_zero 2 e10))
  have h1Y : 1 + 4 * Y ≠ 0 := by
    rw [← hY]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 e4) (pow_ne_zero 4 e10))
      (mul_ne_zero (pow_ne_zero 4 e2) (pow_ne_zero 2 e20))
  have hXY : X ^ 2 = Y + 4 * Y ^ 2 + 6 * X * Y + 20 * X * Y ^ 2 := by
    have hL : (1 + 4 * X) / (1 + 4 * Y) ^ 2 - 1 = 4 * (1 + 4 * X) * Y / (X * (1 + 4 * Y)) := by
      rw [← hX, ← hY]
      dsimp [X, Y]
      field_simp
      linear_combination hm
    field_simp at hL
    linear_combination (1 / 4 : ℂ) * hL
  have hAB : E q 2 * E q 5 ^ 5 / (E q 1 * E q 10 ^ 5) = q * (1 + 4 * X) / X := by
    rw [← hX]; dsimp [X]; field_simp
  have hBC : E q 4 * E q 10 ^ 5 / (E q 2 * E q 20 ^ 5) = q ^ 2 * (1 + 4 * Y) / Y := by
    rw [← hY]; dsimp [Y]; field_simp
  have hgoal : (1 + 4 * X) / X - X * (1 + 4 * Y) / (Y * (1 + 4 * X)) =
      2 + 4 * Y / (1 + 4 * Y) := by
    field_simp
    linear_combination -hXY
  have hscaled : E q 5 ^ 5 / E q 1 -
      (E q 10 ^ 3 / (E q 5 * E q 20)) ^ 5 / (E q 2 ^ 3 / (E q 1 * E q 4)) =
      2 * q * (E q 10 ^ 5 / E q 2) + 4 * q ^ 3 * (E q 20 ^ 5 / E q 4) := by
    have h1' : E q 5 ^ 5 / E q 1 = (E q 10 ^ 5 / E q 2) * (q * (1 + 4 * X) / X) := by
      rw [← hAB]; field_simp
    have h2' : E q 20 ^ 5 / E q 4 = (E q 10 ^ 5 / E q 2) * (Y / (q ^ 2 * (1 + 4 * Y))) := by
      have : E q 20 ^ 5 / E q 4 =
          (E q 10 ^ 5 / E q 2) / (E q 4 * E q 10 ^ 5 / (E q 2 * E q 20 ^ 5)) := by
        field_simp
      rw [this, hBC]; field_simp
    have h3' : (E q 10 ^ 3 / (E q 5 * E q 20)) ^ 5 / (E q 2 ^ 3 / (E q 1 * E q 4)) =
        (E q 10 ^ 5 / E q 2) * (q * X * (1 + 4 * Y) / (Y * (1 + 4 * X))) := by
      have hprod : (E q 10 ^ 3 / (E q 5 * E q 20)) ^ 5 / (E q 2 ^ 3 / (E q 1 * E q 4)) =
          (E q 10 ^ 5 / E q 2) *
            ((E q 4 * E q 10 ^ 5 / (E q 2 * E q 20 ^ 5)) /
              (E q 2 * E q 5 ^ 5 / (E q 1 * E q 10 ^ 5))) := by
        field_simp
      rw [hprod, hAB, hBC]; field_simp
    rw [h1', h2', h3']
    linear_combination (norm := (field_simp; ring)) q * (E q 10 ^ 5 / E q 2) * hgoal
  field_simp at hscaled ⊢
  linear_combination hscaled

end FiveCoreAnalogsComplete

open FiveCoreAnalogsComplete
open one_div_f1_pow_four_eight_twelve_two_dissection
  (Represents represents_euler represents_X represents_const)
open one_div_f1_cube_f5_two_dissection
  (E E_ne E_pow U U_plus level_five dual_level_five represents_sub)
open oddDistincts_pentagonal_recurrence (norm_pow_lt)

@[expose] public section

/-- **Theta-function identities of level 5.** Let $f_k = \prod_{m \ge 1} (1 - q^{km})$,
$f(q) = \prod_{m \ge 1} (1 - (-q)^m)$ (so that $f(-q) = f_1$),
$\chi(-q) = \prod_{m \ge 0} (1 - q^{2m+1})$ and $\chi(q) = \prod_{m \ge 0} (1 + q^{2m+1})$. Let
$f(a, b) = \sum_{n \in \mathbb{Z}} a^{n(n+1)/2} b^{n(n-1)/2}$ be Ramanujan's general theta
function, $\varphi(q) = f(q, q)$ and $\psi(q) = f(q, q^3)$. Then, as integer power series in
$q$ (every denominator below has constant term $1$):
$\varphi^5(q^5)/\varphi(q) + 4q f^5(q^5)/f(q) = \varphi(q) \varphi^3(q^5)$;
$\varphi^2(q) - \varphi^2(q^5) = 4q \chi(q) f_5 f_{20}$;
$\psi^5(-q^5)/\psi(-q) - \psi^5(q^5)/\psi(q) = 4q^3 \psi^5(q^{10})/\psi(q^2) + 2q f_{20}^5/f_4$;
$\psi^2(q) - q \psi^2(q^5) = f_5 \varphi(-q^5)/\chi(-q) = f(q, q^4) f(q^2, q^3)$;
$f_5^5/f_1 - 4q^3 f_{20}^5/f_4 = f^5(q^5)/f(q) + 2q f_{10}^5/f_2$; and
$f_2^2/f_1^4 = f_{10}^2/f_5^4 + 4q f_2 f_{10}^5/(f_1^3 f_5^5)$.

Source: Subhajit Bandyopadhyay and Nayandeep Deka Baruah, *Arithmetic Identities for Some
Analogs of the 5-Core Partition Function*, Journal of Integer Sequences 27 (2024),
Article 24.4.5, Lemma 9 (`jis-2024-24.4.5-lem-9`). -/
public theorem theta_level_five_identities :
    expand 5 (by norm_num) Φ ^ 5 * rescale (-1) (𝔣 1) +
        4 * X * expand 5 (by norm_num) (rescale (-1) (𝔣 1)) ^ 5 * Φ =
      Φ ^ 2 * expand 5 (by norm_num) Φ ^ 3 * rescale (-1) (𝔣 1) ∧
    Φ ^ 2 - expand 5 (by norm_num) Φ ^ 2 =
      4 * X * rescale (-1) (∏' m : ℕ, (1 - X ^ (2 * m + 1)) : ℤ⟦X⟧) * 𝔣 5 * 𝔣 20 ∧
    expand 5 (by norm_num) (rescale (-1) Ψ) ^ 5 * Ψ * expand 2 (by norm_num) Ψ * 𝔣 4 -
        expand 5 (by norm_num) Ψ ^ 5 * rescale (-1) Ψ * expand 2 (by norm_num) Ψ * 𝔣 4 =
      4 * X ^ 3 * expand 10 (by norm_num) Ψ ^ 5 * rescale (-1) Ψ * Ψ * 𝔣 4 +
        2 * X * 𝔣 20 ^ 5 * rescale (-1) Ψ * Ψ * expand 2 (by norm_num) Ψ ∧
    (Ψ ^ 2 - X * expand 5 (by norm_num) Ψ ^ 2) * (∏' m : ℕ, (1 - X ^ (2 * m + 1)) : ℤ⟦X⟧) =
      𝔣 5 * expand 5 (by norm_num) (rescale (-1) Φ) ∧
    Ψ ^ 2 - X * expand 5 (by norm_num) Ψ ^ 2 = ramanujanThetaPow 1 4 * ramanujanThetaPow 2 3 ∧
    𝔣 5 ^ 5 * 𝔣 4 * rescale (-1) (𝔣 1) * 𝔣 2 -
        4 * X ^ 3 * 𝔣 20 ^ 5 * 𝔣 1 * rescale (-1) (𝔣 1) * 𝔣 2 =
      expand 5 (by norm_num) (rescale (-1) (𝔣 1)) ^ 5 * 𝔣 1 * 𝔣 4 * 𝔣 2 +
        2 * X * 𝔣 10 ^ 5 * 𝔣 1 * 𝔣 4 * rescale (-1) (𝔣 1) ∧
    𝔣 2 ^ 2 * 𝔣 5 ^ 5 = 𝔣 10 ^ 2 * 𝔣 5 * 𝔣 1 ^ 4 + 4 * X * 𝔣 2 * 𝔣 10 ^ 5 * 𝔣 1 := by
  have h2 : Represents 2 (fun _ ↦ 2) := by simpa using represents_const 2
  have h4 : Represents 4 (fun _ ↦ 4) := by simpa using represents_const 4
  have hX : Represents X (fun q ↦ q) := represents_X
  have f (k : ℕ) (hk : k ≠ 0 := by decide) := represents_euler k hk
  have hΦ : Represents Φ (fun q ↦ ramanujanThetaRaw q q) := by
    simpa only [PNat.val_ofNat, pow_one] using represents_ramanujanThetaPow 1 1
  have hΨ : Represents Ψ (fun q ↦ ramanujanThetaRaw q (q ^ 3)) := by
    simpa only [PNat.val_ofNat, pow_one] using represents_ramanujanThetaPow 1 3
  have hf1neg : Represents (rescale (-1) (𝔣 1)) (fun q ↦ E (-q) 1) :=
    represents_rescale_neg (f 1)
  have hΦ5 := represents_expand 5 (by norm_num) hΦ
  have hΨ5 := represents_expand 5 (by norm_num) hΨ
  have hΨ2 := represents_expand 2 (by norm_num) hΨ
  have hΨ10 := represents_expand 10 (by norm_num) hΨ
  have hΨneg := represents_rescale_neg hΨ
  have hΨneg5 := represents_expand 5 (by norm_num) hΨneg
  have hΦneg5 := represents_expand 5 (by norm_num) (represents_rescale_neg hΦ)
  have hf1neg5 := represents_expand 5 (by norm_num) hf1neg
  have he5 {q : ℂ} (h : ‖q‖ < 1) : E (-q) 5 = E q 10 ^ 3 / (E q 5 * E q 20) := by
    have h5 : (-q) ^ 5 = -(q ^ 5) := by ring
    simpa [E, h5, ← pow_mul] using euler_neg (norm_pow_lt h (by decide : (5 : ℕ) ≠ 0))
  have hphi5 {q : ℂ} (hq : q ≠ 0) (h : ‖q‖ < 1) :
      ramanujanThetaRaw (q ^ 5) (q ^ 5) = E q 10 ^ 5 / (E q 5 ^ 2 * E q 20 ^ 2) := by
    simpa [E_pow] using phi_eval (pow_ne_zero 5 hq) (norm_pow_lt h (by decide))
  have hphineg {q : ℂ} (hq : q ≠ 0) (h : ‖q‖ < 1) :
      ramanujanThetaRaw (-q) (-q) = E q 1 ^ 2 / E q 2 := by
    rw [phi_eval (neg_ne_zero.mpr hq) (by simpa using h : ‖-q‖ < 1), euler_neg h]
    have h2' : E (-q) 2 = E q 2 := by simp [E]
    have h4' : E (-q) 4 = E q 4 := by
      have : (-q) ^ 4 = q ^ 4 := by ring
      simp [E, this]
    rw [h2', h4']
    field_simp [E_ne h 1, E_ne h 2, E_ne h 4]
  have hpsineg {q : ℂ} (hq : q ≠ 0) (h : ‖q‖ < 1) :
      ramanujanThetaRaw (-q) ((-q) ^ 3) = E q 1 * E q 4 / E q 2 := by
    rw [psi_eval (neg_ne_zero.mpr hq) (by simpa using h : ‖-q‖ < 1), euler_neg h]
    have h2' : E (-q) 2 = E q 2 := by simp [E]
    rw [h2']
    field_simp [E_ne h 1, E_ne h 2, E_ne h 4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (9a)
    refine (((hΦ5.pow 5).mul hf1neg).add (((h4.mul hX).mul (hf1neg5.pow 5)).mul hΦ)).eq_of_eval
      (((hΦ.pow 2).mul (hΦ5.pow 3)).mul hf1neg) fun q hq h ↦ ?_
    rw [phi_eval hq h, hphi5 hq h, euler_neg h, show E (-(q ^ 5)) 1 = E (-q) 5 by
      simp [E, show (-q) ^ 5 = -(q ^ 5) by ring], he5 h]
    field_simp [E_ne h 1, E_ne h 2, E_ne h 4, E_ne h 5, E_ne h 10, E_ne h 20]
    linear_combination -level_five_neg hq h
  · -- (9b)
    apply mul_right_cancel₀ f2_ne_zero
    rw [show 4 * X * rescale (-1) (∏' m : ℕ, (1 - X ^ (2 * m + 1)) : ℤ⟦X⟧) * 𝔣 5 * 𝔣 20 * 𝔣 2 =
        4 * X * (rescale (-1) (∏' m : ℕ, (1 - X ^ (2 * m + 1)) : ℤ⟦X⟧) *
          rescale (-1) (𝔣 2)) * 𝔣 5 * 𝔣 20 by rw [rescale_neg_f2]; ring,
      ← map_mul, chi_neg_mul_f2]
    refine ((represents_sub (hΦ.pow 2) (hΦ5.pow 2)).mul (f 2)).eq_of_eval
      ((((h4.mul hX).mul hf1neg).mul (f 5)).mul (f 20)) fun q hq h ↦ ?_
    rw [phi_eval hq h, hphi5 hq h, euler_neg h]
    field_simp [E_ne h 1, E_ne h 2, E_ne h 4, E_ne h 5, E_ne h 10, E_ne h 20]
    linear_combination level_five_neg hq h
  · -- (9c)
    refine (represents_sub ((((hΨneg5.pow 5).mul hΨ).mul hΨ2).mul (f 4))
        ((((hΨ5.pow 5).mul hΨneg).mul hΨ2).mul (f 4))).eq_of_eval
      ((((((h4.mul (hX.pow 3)).mul (hΨ10.pow 5)).mul hΨneg).mul hΨ).mul (f 4)).add
        (((((h2.mul hX).mul ((f 20).pow 5)).mul hΨneg).mul hΨ).mul hΨ2))
      fun q hq h ↦ ?_
    have hq2 := norm_pow_lt h two_ne_zero
    have hq5 := norm_pow_lt h (by decide : (5 : ℕ) ≠ 0)
    have hq10 := norm_pow_lt h (by decide : (10 : ℕ) ≠ 0)
    have h9f := analytic_9f hq h
    rw [euler_neg h, he5 h] at h9f
    rw [psi_eval hq h, hpsineg hq h,
      show ramanujanThetaRaw (-(q ^ 5)) ((-(q ^ 5)) ^ 3) = E q 5 * E q 20 / E q 10 by
        simpa [E_pow] using hpsineg (pow_ne_zero 5 hq) hq5,
      show ramanujanThetaRaw (q ^ 5) ((q ^ 5) ^ 3) = E q 10 ^ 2 / E q 5 by
        simpa [E_pow] using psi_eval (pow_ne_zero 5 hq) hq5,
      show ramanujanThetaRaw (q ^ 2) ((q ^ 2) ^ 3) = E q 4 ^ 2 / E q 2 by
        simpa [E_pow] using psi_eval (pow_ne_zero 2 hq) hq2,
      show ramanujanThetaRaw (q ^ 10) ((q ^ 10) ^ 3) = E q 20 ^ 2 / E q 10 by
        simpa [E_pow] using psi_eval (pow_ne_zero 10 hq) hq10]
    field_simp [E_ne h 1, E_ne h 2, E_ne h 4, E_ne h 5, E_ne h 10, E_ne h 20] at h9f ⊢
    linear_combination h9f
  · -- (9d)
    apply mul_right_cancel₀ f2_ne_zero
    rw [mul_assoc, chi_neg_mul_f2]
    refine ((represents_sub (hΨ.pow 2) (hX.mul (hΨ5.pow 2))).mul (f 1)).eq_of_eval
      (((f 5).mul hΦneg5).mul (f 2)) fun q hq h ↦ ?_
    have hq5 := norm_pow_lt h (by decide : (5 : ℕ) ≠ 0)
    rw [psi_eval hq h,
      show ramanujanThetaRaw (q ^ 5) ((q ^ 5) ^ 3) = E q 10 ^ 2 / E q 5 by
        simpa [E_pow] using psi_eval (pow_ne_zero 5 hq) hq5,
      show ramanujanThetaRaw (-(q ^ 5)) (-(q ^ 5)) = E q 5 ^ 2 / E q 10 by
        simpa [E_pow] using hphineg (pow_ne_zero 5 hq) hq5]
    change ((E q 2 ^ 2 / E q 1) ^ 2 - q * (E q 10 ^ 2 / E q 5) ^ 2) * E q 1 =
      E q 5 * (E q 5 ^ 2 / E q 10) * E q 2
    field_simp [E_ne h 1, E_ne h 2, E_ne h 5, E_ne h 10]
    have hl := level_five hq h
    have hd := dual_level_five hq h
    apply mul_left_cancel₀ (E_ne h 2)
    linear_combination E q 10 * hd - E q 1 * hl
  · -- (9e)
    refine (represents_sub (hΨ.pow 2) (hX.mul (hΨ5.pow 2))).eq_of_eval
      ((represents_ramanujanThetaPow 1 4).mul (represents_ramanujanThetaPow 2 3)) fun q hq h ↦ ?_
    have hq5 := norm_pow_lt h (by decide : (5 : ℕ) ≠ 0)
    rw [psi_eval hq h,
      show ramanujanThetaRaw (q ^ 5) ((q ^ 5) ^ 3) = E q 10 ^ 2 / E q 5 by
        simpa [E_pow] using psi_eval (pow_ne_zero 5 hq) hq5]
    have hu : ramanujanThetaRaw (q ^ 1) (q ^ 4) * ramanujanThetaRaw (q ^ 2) (q ^ 3) =
        E q 5 ^ 3 * E q 2 / (E q 1 * E q 10) := by
      simpa [U, one_mul] using U_plus hq h
    change _ = ramanujanThetaRaw (q ^ 1) (q ^ 4) * ramanujanThetaRaw (q ^ 2) (q ^ 3)
    rw [hu]
    field_simp [E_ne h 1, E_ne h 2, E_ne h 5, E_ne h 10]
    have hl := level_five hq h
    have hd := dual_level_five hq h
    apply mul_left_cancel₀ (E_ne h 2)
    linear_combination E q 10 * hd - E q 1 * hl
  · -- (9f)
    refine (represents_sub (((((f 5).pow 5).mul (f 4)).mul hf1neg).mul (f 2))
        ((((((h4.mul (hX.pow 3)).mul ((f 20).pow 5)).mul (f 1)).mul hf1neg).mul
          (f 2)))).eq_of_eval
      (((((hf1neg5.pow 5).mul (f 1)).mul (f 4)).mul (f 2)).add
        (((((h2.mul hX).mul ((f 10).pow 5)).mul (f 1)).mul (f 4)).mul hf1neg))
      fun q hq h ↦ ?_
    have h5 : E (-(q ^ 5)) 1 = E (-q) 5 := by simp [E, show (-q) ^ 5 = -(q ^ 5) by ring]
    simpa only [h5] using analytic_9f hq h
  · -- (9g)
    refine (((f 2).pow 2).mul ((f 5).pow 5)).eq_of_eval
      ((((((f 10).pow 2).mul (f 5)).mul ((f 1).pow 4))).add
        ((((h4.mul hX).mul (f 2)).mul ((f 10).pow 5)).mul (f 1))) fun q hq h ↦ ?_
    linear_combination level_five hq h

end

namespace FiveCoreAnalogsComplete

open UpperHalfPlane Function
open one_div_f1_pow_four_eight_twelve_two_dissection
  (Represents represents_euler represents_X represents_const)
open one_div_f1_cube_f5_two_dissection (E E_ne U theta_factors)
open oddDistincts_pentagonal_recurrence (norm_pow_lt)

local notation "𝕢" => Periodic.qParam 1

private lemma qEulerProduct_ne_zero (k : ℕ) (hk : 1 ≤ k := by decide) : (𝔣 k : ℤ⟦X⟧) ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  rw [constantCoeff_qEulerProduct hk] at this
  norm_num at this

private lemma rescale_neg_ne_zero {F : ℤ⟦X⟧} (h0 : constantCoeff F = 1) :
    rescale (-1 : ℤ) F ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply,
    h0] at this
  norm_num at this

private lemma rescale_neg_expand_odd (d : ℕ) (hd : d ≠ 0) (hodd : Odd d) (F : ℤ⟦X⟧) :
    rescale (-1 : ℤ) (expand d hd F) = expand d hd (rescale (-1 : ℤ) F) := by
  ext n
  by_cases h : d ∣ n
  · obtain ⟨k, rfl⟩ := h
    simp [coeff_rescale, coeff_expand_mul, pow_mul, hodd.neg_one_pow]
  · simp [coeff_rescale, coeff_expand_of_not_dvd _ _ _ h]

private lemma rescale_neg_expand_even (d : ℕ) (hd : d ≠ 0) (heven : Even d) (F : ℤ⟦X⟧) :
    rescale (-1 : ℤ) (expand d hd F) = expand d hd F := by
  ext n
  by_cases h : d ∣ n
  · obtain ⟨k, rfl⟩ := h
    simp [coeff_rescale, coeff_expand_mul, pow_mul, heven.neg_one_pow]
  · simp [coeff_rescale, coeff_expand_of_not_dvd _ _ _ h]

private lemma rescale_neg_rescale_neg (F : ℤ⟦X⟧) :
    rescale (-1 : ℤ) (rescale (-1 : ℤ) F) = F := by
  ext n
  simp [coeff_rescale, ← mul_assoc, ← mul_pow]

private lemma expand_expand (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (F : ℤ⟦X⟧) :
    expand a ha (expand b hb F) = expand (a * b) (mul_ne_zero ha hb) F :=
  (expand_mul a ha b hb F).symm

private lemma mk_fiveCoreCount_mul_f1 : mk fiveCoreCount * 𝔣 1 = 𝔣 5 ^ 5 := by
  rw [qEulerProduct_one]
  exact mk_fiveCoreCount_mul

private lemma fiveCoreCount_two_dissection :
    mk fiveCoreCount - rescale (-1) (mk fiveCoreCount) =
      2 * X * expand 2 (by norm_num) (mk fiveCoreCount) +
        4 * X ^ 3 * expand 4 (by norm_num) (mk fiveCoreCount) := by
  have h9f := theta_level_five_identities.2.2.2.2.2.1
  have h1 : 𝔣 5 ^ 5 = mk fiveCoreCount * 𝔣 1 := mk_fiveCoreCount_mul_f1.symm
  have h1n : expand 5 (by norm_num) (rescale (-1) (𝔣 1)) ^ 5 =
      rescale (-1) (mk fiveCoreCount) * rescale (-1) (𝔣 1) := by
    have := congrArg (rescale (-1 : ℤ)) mk_fiveCoreCount_mul_f1
    rw [map_mul, map_pow, qEulerProduct_eq_expand 5 (by decide), ← qEulerProduct_one,
      rescale_neg_expand_odd 5 (by decide) (by decide)] at this
    exact this.symm
  have h2 : 𝔣 10 ^ 5 = expand 2 (by norm_num) (mk fiveCoreCount) * 𝔣 2 := by
    have := congrArg (expand 2 (by norm_num)) mk_fiveCoreCount_mul_f1
    simp only [map_mul, map_pow, expand_qEulerProduct 2 1 (by decide) (by decide),
      expand_qEulerProduct 2 5 (by decide) (by decide), Nat.reduceMul] at this
    exact this.symm
  have h4 : 𝔣 20 ^ 5 = expand 4 (by norm_num) (mk fiveCoreCount) * 𝔣 4 := by
    have := congrArg (expand 4 (by norm_num)) mk_fiveCoreCount_mul_f1
    simp only [map_mul, map_pow, expand_qEulerProduct 4 1 (by decide) (by decide),
      expand_qEulerProduct 4 5 (by decide) (by decide), Nat.reduceMul] at this
    exact this.symm
  rw [h1, h1n, h2, h4] at h9f
  have hne : 𝔣 1 * 𝔣 2 * 𝔣 4 * rescale (-1) (𝔣 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (qEulerProduct_ne_zero 1) (qEulerProduct_ne_zero 2))
      (qEulerProduct_ne_zero 4)) (rescale_neg_ne_zero (constantCoeff_qEulerProduct (by decide)))
  apply mul_right_cancel₀ hne
  linear_combination h9f

private lemma fiveCoreCount_four_mul_add_one (n : ℕ) :
    fiveCoreCount (4 * n + 1) = fiveCoreCount (2 * n) := by
  have hc := congrArg (coeff (4 * n + 1)) fiveCoreCount_two_dissection
  simp only [map_sub, map_add, coeff_mk, coeff_rescale,
    show (-1 : ℤ) ^ (4 * n + 1) = -1 by
      rw [pow_succ, show 4 * n = 2 * (2 * n) by omega, pow_mul]; norm_num,
    neg_one_mul, sub_neg_eq_add] at hc
  have h1 : coeff (4 * n + 1) (X * expand 2 (by norm_num) (mk fiveCoreCount)) =
      fiveCoreCount (2 * n) := by
    rw [coeff_succ_X_mul, show 4 * n = 2 * (2 * n) by omega, coeff_expand_mul, coeff_mk]
  have h2 : coeff (4 * n + 1) (X ^ 3 * expand 4 (by norm_num) (mk fiveCoreCount)) = 0 := by
    rw [coeff_X_pow_mul']
    split_ifs with h
    · have hnd : ¬ 4 ∣ 4 * n + 1 - 3 := by omega
      exact coeff_expand_of_not_dvd _ _ _ hnd
    · rfl
  rw [show 2 * X * expand 2 (by norm_num) (mk fiveCoreCount) =
      2 * (X * expand 2 (by norm_num) (mk fiveCoreCount)) by ring,
    show 4 * X ^ 3 * expand 4 (by norm_num) (mk fiveCoreCount) =
      4 * (X ^ 3 * expand 4 (by norm_num) (mk fiveCoreCount)) by ring,
    coeff_ofNat_mul, coeff_ofNat_mul, h1, h2] at hc
  omega

private lemma euler_five_trace_poly {R : Type*} [CommRing R] (z A B q : R)
    (hz : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 = 0) (hAB : A * B = 1) :
    let f (j : ℕ) : R := A - z ^ j * q - z ^ (2 * j) * q ^ 2 * B
    ∑ i ∈ Finset.range 5, z ^ i * ∏ j ∈ (Finset.range 5).erase i, f j = 25 * q ^ 4 := by
  intro f
  have he : ∑ i ∈ Finset.range 5, z ^ i * ∏ j ∈ (Finset.range 5).erase i, f j =
      f 1 * f 2 * f 3 * f 4 + z * (f 0 * f 2 * f 3 * f 4) +
        z ^ 2 * (f 0 * f 1 * f 3 * f 4) + z ^ 3 * (f 0 * f 1 * f 2 * f 4) +
        z ^ 4 * (f 0 * f 1 * f 2 * f 3) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have e0 : (Finset.range 5).erase 0 = {1, 2, 3, 4} := by decide
    have e1 : (Finset.range 5).erase 1 = {0, 2, 3, 4} := by decide
    have e2 : (Finset.range 5).erase 2 = {0, 1, 3, 4} := by decide
    have e3 : (Finset.range 5).erase 3 = {0, 1, 2, 4} := by decide
    have e4 : (Finset.range 5).erase 4 = {0, 1, 2, 3} := by decide
    rw [e0, e1, e2, e3, e4]
    simp only [Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert,
      Finset.mem_singleton, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true]
    ring
  rw [he]
  dsimp only [f]
  norm_num
  grobner

private lemma euler_five_trace_series (z : ℂ) (hz : IsPrimitiveRoot z 5) :
    ∑ i ∈ Finset.range 5,
      C (z ^ i) * ∏ j ∈ (Finset.range 5).erase i,
        rescale (z ^ j) (pentagonalSeries ℂ) =
      25 * X ^ 4 * expand 25 (by decide) (pentagonalSeries ℂ) ^ 4 := by
  have hw : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 = 0 := by
    simpa [Finset.sum_range_succ] using hz.geom_sum_eq_zero (by decide : 1 < 5)
  let L : ℂ⟦X⟧ := ∑ i ∈ Finset.range 5,
    C (z ^ i) * ∏ j ∈ (Finset.range 5).erase i, rescale (z ^ j) (pentagonalSeries ℂ)
  let R : ℂ⟦X⟧ := 25 * X ^ 4 * expand 25 (by decide) (pentagonalSeries ℂ) ^ 4
  have hsum_twist (j : ℕ) (τ : ℍ) :
      HasSum (fun n : ℕ ↦ (rescale (z ^ j) (pentagonalSeries ℂ)).coeff n * 𝕢 τ ^ n)
        (eulerFunction (z ^ j * 𝕢 τ)) := by
    have hq : ‖z ^ j * 𝕢 τ‖ < 1 := by
      rw [norm_mul, norm_pow, hz.norm'_eq_one (by decide), one_pow, one_mul]
      exact Periodic.norm_qParam_lt_one one_pos τ.im_pos
    refine (hasSum_eulerFunction_pentagonalSeries hq).congr_fun fun n ↦ ?_
    rw [coeff_rescale, mul_pow]
    ring
  have hsum_L (τ : ℍ) : HasSum (fun n : ℕ ↦ L.coeff n * 𝕢 τ ^ n)
      (∑ i ∈ Finset.range 5,
        z ^ i * ∏ j ∈ (Finset.range 5).erase i, eulerFunction (z ^ j * 𝕢 τ)) := by
    dsimp [L]
    have hterm (i : ℕ) : HasSum
        (fun n : ℕ ↦ (C (z ^ i) * ∏ j ∈ (Finset.range 5).erase i,
          rescale (z ^ j) (pentagonalSeries ℂ)).coeff n * 𝕢 τ ^ n)
        (z ^ i * ∏ j ∈ (Finset.range 5).erase i, eulerFunction (z ^ j * 𝕢 τ)) := by
      have hprod (s : Finset ℕ) : ∀ τ' : ℍ,
          HasSum (fun n : ℕ ↦ (∏ j ∈ s, rescale (z ^ j) (pentagonalSeries ℂ)).coeff n *
            𝕢 τ' ^ n) (∏ j ∈ s, eulerFunction (z ^ j * 𝕢 τ')) := by
        induction s using Finset.cons_induction with
        | empty =>
          intro τ'
          refine (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun n ↦ ?_
          rw [Finset.prod_empty, coeff_one]
          split_ifs with h <;> simp [h]
        | cons a s ha ih =>
          intro τ'
          simp only [Finset.prod_cons]
          exact ModularCurve.hasSum_qParam_mul 1 one_pos _ _
            (fun w ↦ eulerFunction (z ^ a * 𝕢 w))
            (fun w ↦ ∏ j ∈ s, eulerFunction (z ^ j * 𝕢 w))
            (hsum_twist a) ih τ'
      have hC : HasSum (fun n : ℕ ↦ (C (z ^ i)).coeff n * 𝕢 τ ^ n) (z ^ i) := by
        refine (hasSum_ite_eq (0 : ℕ) (z ^ i)).congr_fun fun n ↦ ?_
        rw [coeff_C]
        split_ifs with h <;> simp [h]
      exact ModularCurve.hasSum_qParam_mul 1 one_pos _ _ (fun _ ↦ z ^ i)
        (fun w ↦ ∏ j ∈ (Finset.range 5).erase i, eulerFunction (z ^ j * 𝕢 w))
        (fun w ↦ by
          refine (hasSum_ite_eq (0 : ℕ) (z ^ i)).congr_fun fun n ↦ ?_
          rw [coeff_C]
          split_ifs with h <;> simp [h])
        (hprod _) τ
    simpa [map_sum, Finset.sum_mul] using hasSum_sum fun i _ ↦ hterm i
  have hsum_R (τ : ℍ) : HasSum (fun n : ℕ ↦ R.coeff n * 𝕢 τ ^ n)
      (25 * 𝕢 τ ^ 4 * eulerFunction (𝕢 τ ^ 25) ^ 4) := by
    have h25 : Represents (𝔣 25) (fun q ↦ eulerFunction (q ^ 25)) :=
      represents_euler 25 (by decide)
    have h25c : Represents (25 * X ^ 4 * 𝔣 25 ^ 4)
        (fun q ↦ 25 * q ^ 4 * eulerFunction (q ^ 25) ^ 4) :=
      ((by simpa using represents_const 25 : Represents 25 (fun _ ↦ 25)).mul
        (represents_X.pow 4)).mul (h25.pow 4)
    have hRcast : PowerSeries.map (Int.castRingHom ℂ) (25 * X ^ 4 * 𝔣 25 ^ 4) = R := by
      simp [R, map_mul, map_pow, map_ofNat, map_X, qEulerProduct_eq_expand 25 (by decide),
        map_expand, phiFiveCoreAnalog_five_pow_mul.map_pentagonal]
    simpa only [← hRcast, coeff_map, Int.coe_castRingHom] using h25c τ
  have heval (τ : ℍ) :
      ∑ i ∈ Finset.range 5,
        z ^ i * ∏ j ∈ (Finset.range 5).erase i, eulerFunction (z ^ j * 𝕢 τ) =
      25 * 𝕢 τ ^ 4 * eulerFunction (𝕢 τ ^ 25) ^ 4 := by
    set q := 𝕢 τ
    have hq : ‖q‖ < 1 := Periodic.norm_qParam_lt_one one_pos τ.im_pos
    have hq0 : q ≠ 0 := Periodic.qParam_ne_zero _
    have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt hq (by decide)
    set Rq := ramanujanThetaRaw (-(q ^ 5)) (-((q ^ 5) ^ 4)) /
      ramanujanThetaRaw (-((q ^ 5) ^ 2)) (-((q ^ 5) ^ 3))
    have hRq0 : Rq ≠ 0 := by
      have h50 : q ^ 5 ≠ 0 := pow_ne_zero 5 hq0
      have h14 := theta_factors (s := -1) (.inr rfl) h50 hq5 1 4 (by decide)
      have h23 := theta_factors (s := -1) (.inr rfl) h50 hq5 2 3 (by decide)
      have hne1 : ramanujanThetaRaw (-(q ^ 5)) (-((q ^ 5) ^ 4)) ≠ 0 := by
        have hp := one_div_f1_cube_f5_two_dissection.U_minus h50 hq5
        have hU : U (-1) (q ^ 5) ≠ 0 := by
          rw [hp]
          exact mul_ne_zero (E_ne hq5 1) (E_ne hq5 5)
        simpa [U] using left_ne_zero_of_mul hU
      have hne2 : ramanujanThetaRaw (-((q ^ 5) ^ 2)) (-((q ^ 5) ^ 3)) ≠ 0 := by
        have hp := one_div_f1_cube_f5_two_dissection.U_minus h50 hq5
        have hU : U (-1) (q ^ 5) ≠ 0 := by
          rw [hp]
          exact mul_ne_zero (E_ne hq5 1) (E_ne hq5 5)
        simpa [U] using right_ne_zero_of_mul hU
      exact div_ne_zero hne1 hne2
    have hdis (j : ℕ) : eulerFunction (z ^ j * q) =
        eulerFunction (q ^ 25) * (Rq⁻¹ - z ^ j * q - z ^ (2 * j) * q ^ 2 * Rq) := by
      have hnorm : ‖z ^ j * q‖ < 1 := by
        rw [norm_mul, norm_pow, hz.norm'_eq_one (by decide), one_pow, one_mul]
        exact hq
      have h5j : (z ^ j * q) ^ 5 = q ^ 5 := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm j 5, pow_mul, hz.pow_eq_one, one_pow, one_mul]
      have h25j : (z ^ j * q) ^ 25 = q ^ 25 := by
        rw [show (25 : ℕ) = 5 * 5 by decide, pow_mul, h5j, ← pow_mul]
      have hd := qPochhammerInf_five_dissection (z ^ j * q) hnorm
      dsimp only at hd
      rw [h5j, h25j] at hd
      have he1 : eulerFunction (z ^ j * q) =
          QPochhammer.qPochhammerInfRaw (z ^ j * q) (z ^ j * q) := by
        rw [eulerFunction_eq_tprod hnorm, QPochhammer.qPochhammerInfRaw]
        congr 1; ext n; rw [pow_succ']
      have he25 : eulerFunction (q ^ 25) =
          QPochhammer.qPochhammerInfRaw (q ^ 25) (q ^ 25) := by
        rw [eulerFunction_eq_tprod (norm_pow_lt hq (by decide)), QPochhammer.qPochhammerInfRaw]
        congr 1; ext n; rw [pow_succ']
      rw [he1, hd, ← he25]
      congr 1
      rw [mul_pow, show (z ^ j) ^ 2 = z ^ (2 * j) by rw [← pow_mul, Nat.mul_comm]]
    have hpull : ∑ i ∈ Finset.range 5,
        z ^ i * ∏ j ∈ (Finset.range 5).erase i, eulerFunction (z ^ j * q) =
        eulerFunction (q ^ 25) ^ 4 *
          ∑ i ∈ Finset.range 5,
            z ^ i * ∏ j ∈ (Finset.range 5).erase i,
              (Rq⁻¹ - z ^ j * q - z ^ (2 * j) * q ^ 2 * Rq) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp_rw [hdis]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem hi,
        Finset.card_range]
      ring
    rw [hpull, euler_five_trace_poly z Rq⁻¹ Rq q hw (inv_mul_cancel₀ hRq0)]
    ring
  have hzero : cuspFunction 1 (0 : ℍ → ℂ) = 0 := by
    simp [cuspFunction, Periodic.cuspFunction_zero]
  have han : AnalyticAt ℂ (cuspFunction 1 (0 : ℍ → ℂ)) 0 := hzero ▸ analyticAt_const
  let c (m : ℕ) : ℂ := L.coeff m - R.coeff m
  have hh := hasFPowerSeriesOnBall_cuspFunction (c := c) one_pos han (fun τ ↦ by
    simpa [c, smul_eq_mul, sub_mul, heval τ] using (hsum_L τ).sub (hsum_R τ))
  rw [hzero] at hh
  have hz0 := hh.hasFPowerSeriesAt.eq_zero_of_eventually (Filter.EventuallyEq.refl _ _)
  apply PowerSeries.ext
  intro n
  have hc := (FormalMultilinearSeries.ofScalars_eq_zero (E := ℂ) (c := c) n).mp
    (congrFun hz0 n)
  simpa [c, sub_eq_zero, L, R] using hc

private lemma fiveCoreCount_five_mul_add_four (n : ℕ) :
    fiveCoreCount (5 * n + 4) = 5 * fiveCoreCount n := by
  open phiFiveCoreAnalog_five_pow_mul (V castSeries normFive norm_euler trace_eq twist_expand
    expand_injective extract map_pentagonal) in
  have hz := Complex.isPrimitiveRoot_exp 5 (by decide)
  set z := Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ))
  let p := pentagonalSeries ℂ
  let f := castSeries (mk fiveCoreCount)
  have hf : f * p = V p ^ 5 := by
    have := congrArg castSeries mk_fiveCoreCount_mul
    simpa [f, p, V, phiFiveCoreAnalog_five_pow_mul.E, castSeries, map_mul, map_pow,
      qEulerProduct_eq_expand 5 (by decide), map_expand, map_pentagonal] using this
  have hnorm : normFive z p * V (V p) = V p ^ 6 := by
    simpa [V, phiFiveCoreAnalog_five_pow_mul.E, ← expand_mul, p] using
      norm_euler z hz 1 (by decide) (by decide)
  have hVp : V p ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    have h0 := coeff_pentagonalSeries_pentagonal (R := ℂ) 0
    simp [pentagonal_def, coeff_zero_eq_constantCoeff_apply] at h0
    simp [V, phiFiveCoreAnalog_five_pow_mul.E, p, h0] at hc
  have htw (i : ℕ) : rescale (z ^ i) (V p) = V p := by
    apply twist_expand
    rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have hprod : normFive z p * ∑ i ∈ Finset.range 5, rescale (z ^ i) (X * f) =
      X * V p ^ 5 * ∑ i ∈ Finset.range 5,
        C (z ^ i) * ∏ j ∈ (Finset.range 5).erase i, rescale (z ^ j) p := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hqi : rescale (z ^ i) f * rescale (z ^ i) p = V p ^ 5 := by
      simpa only [map_mul, map_pow, htw i] using congrArg (rescale (z ^ i)) hf
    rw [normFive, ← Finset.prod_erase_mul (Finset.range 5) (fun j ↦ rescale (z ^ j) p) hi,
      map_mul, rescale_X]
    linear_combination (C (z ^ i) * X *
      ∏ j ∈ (Finset.range 5).erase i, rescale (z ^ j) p) * hqi
  have htr : V p * (5 * V (extract (X * f))) =
      25 * X ^ 5 * V (V p) ^ 5 := by
    rw [← trace_eq z hz]
    apply mul_left_cancel₀ (pow_ne_zero 5 hVp)
    calc
      V p ^ 5 * (V p * ∑ i ∈ Finset.range 5, rescale (z ^ i) (X * f)) =
          (normFive z p * V (V p)) * ∑ i ∈ Finset.range 5, rescale (z ^ i) (X * f) := by
        rw [hnorm]; ring
      _ = V (V p) * (normFive z p * ∑ i ∈ Finset.range 5, rescale (z ^ i) (X * f)) := by ring
      _ = V (V p) * (X * V p ^ 5 * (25 * X ^ 4 * V (V p) ^ 4)) := by
        rw [hprod, euler_five_trace_series z hz]
        simp [V, phiFiveCoreAnalog_five_pow_mul.E, ← expand_mul, p]
      _ = V p ^ 5 * (25 * X ^ 5 * V (V p) ^ 5) := by ring
  have h5 : (5 : ℂ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    norm_num [map_ofNat] at this
  have hex : extract (X * f) = 5 * X * f := by
    apply expand_injective
    apply mul_left_cancel₀ h5
    apply mul_left_cancel₀ hVp
    rw [htr]
    have hVf : V f * V p = V (V p) ^ 5 := by simpa using congrArg V hf
    simp only [map_mul, map_ofNat, expand_X, V, phiFiveCoreAnalog_five_pow_mul.E]
    change 25 * X ^ 5 * V (V p) ^ 5 = V p * (5 * (5 * X ^ 5 * V f))
    linear_combination -25 * X ^ 5 * hVf
  have hc := congrArg (coeff (n + 1)) hex
  apply Int.cast_injective (α := ℂ)
  push_cast
  rw [show 5 * X * f = 5 * (X * f) by ring, coeff_ofNat_mul, coeff_succ_X_mul] at hc
  simpa [extract, f, castSeries, coeff_map, show 5 * (n + 1) = (5 * n + 4) + 1 by omega,
    coeff_succ_X_mul] using hc

end FiveCoreAnalogsComplete

@[expose] public section

/-- **Two identities for the 5-core counts.** Let $f_k = \prod_{m \ge 1} (1 - q^{km})$ and let
$c_5(n)$ be the coefficient of $q^n$ in $f_5^5 / f_1$. For every natural number $n$,
$c_5(4n+1) = c_5(2n)$ and $c_5(5n+4) = 5\, c_5(n)$.

Source: Subhajit Bandyopadhyay and Nayandeep Deka Baruah, *Arithmetic Identities for Some
Analogs of the 5-Core Partition Function*, Journal of Integer Sequences 27 (2024),
Article 24.4.5, Lemma 11 (`jis-2024-24.4.5-lem-11`). -/
public theorem fiveCoreCount_identities (n : ℕ) :
    fiveCoreCount (4 * n + 1) = fiveCoreCount (2 * n) ∧
      fiveCoreCount (5 * n + 4) = 5 * fiveCoreCount n :=
  ⟨FiveCoreAnalogsComplete.fiveCoreCount_four_mul_add_one n,
    FiveCoreAnalogsComplete.fiveCoreCount_five_mul_add_four n⟩

end

namespace FiveCoreAnalogsComplete

private lemma constantCoeff_rescale_neg (F : ℤ⟦X⟧) :
    constantCoeff (rescale (-1 : ℤ) F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply]

private lemma phiFiveCoreAnalog_sub_four_fiveCoreCount :
    mk phiFiveCoreAnalog - 4 * X * mk fiveCoreCount =
      rescale (-1) Φ * expand 5 (by norm_num) (rescale (-1) Φ) ^ 3 := by
  have h9a := congrArg (rescale (-1 : ℤ)) theta_level_five_identities.1
  simp only [map_add, map_mul, map_pow, map_ofNat, rescale_X, map_neg, map_one,
    rescale_neg_expand_odd 5 (by decide) (by decide), rescale_neg_rescale_neg,
    expand_qEulerProduct 5 1 (by decide) (by decide), Nat.reduceMul] at h9a
  rw [← mk_phiFiveCoreAnalog_mul, ← mk_fiveCoreCount_mul_f1] at h9a
  have hne : rescale (-1) Φ * 𝔣 1 ≠ 0 :=
    mul_ne_zero (rescale_neg_ne_zero (constantCoeff_ramanujanThetaPow 1 1))
      (qEulerProduct_ne_zero 1)
  apply mul_right_cancel₀ hne
  linear_combination h9a

private lemma coeff_ramanujanThetaPow_zero_of_not_dvd {i j : ℕ+} {d m : ℕ}
    (hi : d ∣ (i : ℕ)) (hj : d ∣ (j : ℕ)) (hm : ¬ d ∣ m) :
    coeff m (ramanujanThetaPow i j) = 0 := by
  rw [theta_coeff_fiber]
  have hemp : IsEmpty {z : ℤ // thetaDegree i j z = m} := by
    refine ⟨fun ⟨z, hz⟩ ↦ hm ?_⟩
    have hw := twice_thetaDegree i j z
    rw [hz] at hw
    obtain ⟨a, ha⟩ := hi
    obtain ⟨b, hb⟩ := hj
    have h1 := Int.mul_ediv_cancel_of_dvd (even_iff_two_dvd.mp (Int.even_mul_succ_self z))
    have h2 := Int.mul_ediv_cancel_of_dvd (even_iff_two_dvd.mp (Int.even_mul_pred_self z))
    have hd : (d : ℤ) ∣ (m : ℤ) := by
      refine ⟨(a : ℤ) * (z * (z + 1) / 2) + (b : ℤ) * (z * (z - 1) / 2), ?_⟩
      apply (mul_right_inj' (by decide : (2 : ℤ) ≠ 0)).mp
      dsimp [thetaWeight] at hw
      rw [ha, hb] at hw
      push_cast at hw ⊢
      linear_combination hw - (d : ℤ) * ((a : ℤ) * h1 + (b : ℤ) * h2)
    exact Int.ofNat_dvd.mp hd
  simp

private lemma coeff_phi_zero_mod_five (m : ℕ) (hm : m % 5 = 2 ∨ m % 5 = 3) :
    coeff m Φ = 0 := by
  rw [theta_five_dissections.1]
  simp only [map_add]
  have h0 : coeff m (expand 25 (by norm_num) Φ) = 0 :=
    coeff_expand_of_not_dvd _ _ _ (by omega)
  have h1 : coeff m (X * ramanujanThetaPow 15 35) = 0 := by
    cases m with
    | zero => omega
    | succ m =>
      rw [coeff_succ_X_mul]
      exact coeff_ramanujanThetaPow_zero_of_not_dvd (d := 5) (by decide) (by decide) (by omega)
  have h4 : coeff m (X ^ 4 * ramanujanThetaPow 5 45) = 0 := by
    rw [coeff_X_pow_mul']
    split_ifs with h
    · exact coeff_ramanujanThetaPow_zero_of_not_dvd (d := 5) (by decide) (by decide) (by omega)
    · rfl
  rw [show 2 * X * ramanujanThetaPow 15 35 = 2 * (X * ramanujanThetaPow 15 35) by ring,
    show 2 * X ^ 4 * ramanujanThetaPow 5 45 = 2 * (X ^ 4 * ramanujanThetaPow 5 45) by ring,
    coeff_ofNat_mul, coeff_ofNat_mul, h0, h1, h4]
  ring

private lemma coeff_psi_zero_mod_five (m : ℕ) (hm : m % 5 = 2 ∨ m % 5 = 4) :
    coeff m Ψ = 0 := by
  rw [theta_five_dissections.2]
  simp only [map_add]
  have h0 : coeff m (ramanujanThetaPow 10 15) = 0 :=
    coeff_ramanujanThetaPow_zero_of_not_dvd (d := 5) (by decide) (by decide) (by omega)
  have h1 : coeff m (X * ramanujanThetaPow 5 20) = 0 := by
    cases m with
    | zero => omega
    | succ m =>
      rw [coeff_succ_X_mul]
      exact coeff_ramanujanThetaPow_zero_of_not_dvd (d := 5) (by decide) (by decide) (by omega)
  have h3 : coeff m (X ^ 3 * expand 25 (by norm_num) Ψ) = 0 := by
    rw [coeff_X_pow_mul']
    split_ifs with h
    · exact coeff_expand_of_not_dvd _ _ _ (by omega)
    · rfl
  rw [h0, h1, h3]
  ring

private lemma coeff_mul_expand_five_eq_zero {F G : ℤ⟦X⟧} {r : ℕ}
    (hF : ∀ k, k % 5 = r → coeff k F = 0) {m : ℕ} (hm : m % 5 = r) :
    coeff m (F * expand 5 (by norm_num) G) = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have hsum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
  by_cases h5 : 5 ∣ p.2
  · rw [hF p.1 (by omega), zero_mul]
  · rw [coeff_expand_of_not_dvd _ _ _ h5, mul_zero]

private lemma phiFiveCoreAnalog_five_mul_add_two (n : ℕ) :
    phiFiveCoreAnalog (5 * n + 2) = 4 * fiveCoreCount (5 * n + 1) := by
  have hc := congrArg (coeff (5 * n + 2)) phiFiveCoreAnalog_sub_four_fiveCoreCount
  rw [map_sub, coeff_mk, show 4 * X * mk fiveCoreCount = 4 * (X * mk fiveCoreCount) by ring,
    coeff_ofNat_mul, coeff_succ_X_mul, coeff_mk, ← map_pow,
    coeff_mul_expand_five_eq_zero (r := 2) (fun k hk ↦ by
      rw [coeff_rescale, coeff_phi_zero_mod_five k (.inl hk), mul_zero]) (by omega)] at hc
  omega

private lemma phiFiveCoreAnalog_five_mul_add_three (n : ℕ) :
    phiFiveCoreAnalog (5 * n + 3) = 4 * fiveCoreCount (5 * n + 2) := by
  have hc := congrArg (coeff (5 * n + 3)) phiFiveCoreAnalog_sub_four_fiveCoreCount
  rw [map_sub, coeff_mk, show 4 * X * mk fiveCoreCount = 4 * (X * mk fiveCoreCount) by ring,
    coeff_ofNat_mul, coeff_succ_X_mul, coeff_mk, ← map_pow,
    coeff_mul_expand_five_eq_zero (r := 3) (fun k hk ↦ by
      rw [coeff_rescale, coeff_phi_zero_mod_five k (.inr hk), mul_zero]) (by omega)] at hc
  omega

private def phiTwoIndex (p : Fin 3 × ℤ) : ℤ :=
  ![2 * p.2, 4 * p.2 - 1, 1 - 4 * p.2] p.1

private lemma phiTwoIndex_bijective : Function.Bijective phiTwoIndex := by
  constructor
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    have hij : i = j := by
      fin_cases i <;> fin_cases j <;> simp [phiTwoIndex] at h ⊢ <;> omega
    subst j
    congr 1
    fin_cases i <;> simp [phiTwoIndex] at h <;> omega
  · intro z
    have hz : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
    rcases hz with h | h | h | h
    · exact ⟨(0, z / 2), by simp [phiTwoIndex]; omega⟩
    · exact ⟨(2, (1 - z) / 4), by simp [phiTwoIndex]; omega⟩
    · exact ⟨(0, z / 2), by simp [phiTwoIndex]; omega⟩
    · exact ⟨(1, (z + 1) / 4), by simp [phiTwoIndex]; omega⟩

private lemma phi_two_dissection :
    Φ = expand 4 (by norm_num) Φ + 2 * X * expand 8 (by norm_num) Ψ := by
  let p : Fin 3 → ThetaPiece := ![⟨0, 4, 1, 1⟩, ⟨1, 8, 1, 3⟩, ⟨1, 8, 1, 3⟩]
  have h := theta_dissection 1 1 p phiTwoIndex phiTwoIndex_bijective (by
    intro a z
    fin_cases a <;> norm_num [phiTwoIndex, p, thetaWeight] <;> ring)
  conv_lhs => rw [h]
  simp [Fin.sum_univ_succ, p, ThetaPiece.series]
  ring

private lemma phiFiveCoreAnalog_mul_f10 :
    mk phiFiveCoreAnalog * 𝔣 10 ^ 5 = mk fiveCoreCount ^ 2 * 𝔣 2 := by
  have hne : rescale (-1) Φ * 𝔣 1 ^ 2 ≠ 0 :=
    mul_ne_zero (rescale_neg_ne_zero (constantCoeff_ramanujanThetaPow 1 1))
      (pow_ne_zero 2 (qEulerProduct_ne_zero 1))
  apply mul_right_cancel₀ hne
  have hL : mk phiFiveCoreAnalog * 𝔣 10 ^ 5 * (rescale (-1) Φ * 𝔣 1 ^ 2) =
      expand 5 (by norm_num) (rescale (-1) Φ) ^ 5 * 𝔣 10 ^ 5 * 𝔣 1 ^ 2 := by
    linear_combination 𝔣 10 ^ 5 * 𝔣 1 ^ 2 * mk_phiFiveCoreAnalog_mul
  have hR : mk fiveCoreCount ^ 2 * 𝔣 2 * (rescale (-1) Φ * 𝔣 1 ^ 2) =
      𝔣 5 ^ 10 * 𝔣 2 * rescale (-1) Φ := by
    have hsq : mk fiveCoreCount ^ 2 * 𝔣 1 ^ 2 = 𝔣 5 ^ 10 := by
      rw [← mul_pow, mk_fiveCoreCount_mul_f1, ← pow_mul]
    linear_combination 𝔣 2 * rescale (-1) Φ * hsq
  rw [hL, hR]
  have f (k : ℕ) (hk : k ≠ 0 := by decide) := represents_euler k hk
  have hΦneg : Represents (rescale (-1) Φ) (fun q ↦ ramanujanThetaRaw (-q) (-q)) :=
    represents_rescale_neg (by simpa only [PNat.val_ofNat, pow_one] using
      represents_ramanujanThetaPow 1 1)
  have hΦneg5 := represents_expand 5 (by norm_num) hΦneg
  refine (((hΦneg5.pow 5).mul ((f 10).pow 5)).mul ((f 1).pow 2)).eq_of_eval
    ((((f 5).pow 10).mul (f 2)).mul hΦneg) fun q hq h ↦ ?_
  have hphineg {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < 1) :
      ramanujanThetaRaw (-w) (-w) = E w 1 ^ 2 / E w 2 := by
    rw [phi_eval (neg_ne_zero.mpr hw0) (by simpa using hw : ‖-w‖ < 1), euler_neg hw]
    have h2' : E (-w) 2 = E w 2 := by simp [E]
    have h4' : E (-w) 4 = E w 4 := by
      have : (-w) ^ 4 = w ^ 4 := by ring
      simp [E, this]
    rw [h2', h4']
    field_simp [E_ne hw 1, E_ne hw 2, E_ne hw 4]
  have h5 := norm_pow_lt h (by decide : (5 : ℕ) ≠ 0)
  rw [hphineg hq h,
    show ramanujanThetaRaw (-(q ^ 5)) (-(q ^ 5)) = E q 5 ^ 2 / E q 10 by
      simpa [E_pow] using hphineg (pow_ne_zero 5 hq) h5]
  change (E q 5 ^ 2 / E q 10) ^ 5 * E q 10 ^ 5 * E q 1 ^ 2 =
    E q 5 ^ 10 * E q 2 * (E q 1 ^ 2 / E q 2)
  field_simp [E_ne h 2, E_ne h 10]

private lemma even_fiveCore_alg {Y Z : ℂ}
    (hY0 : Y ≠ 0) (h1Y : 1 + 4 * Y ≠ 0) (h1Z : 1 + 4 * Z ≠ 0)
    (hYZ : Y ^ 2 = Z + 4 * Z ^ 2 + 6 * Y * Z + 20 * Y * Z ^ 2) :
    4 * Y * (1 + 5 * Y) / ((1 + 4 * Y) * (1 + 4 * Z) ^ 2) +
        2 * (4 * (1 + 5 * Y) ^ 2 / (1 + 4 * Y) ^ 2) +
        4 * (1 + 5 * Y) ^ 3 * (1 + 4 * Z) ^ 2 / (Y * (1 + 4 * Y) ^ 3) =
      (4 * Y * (1 + 6 * Y) ^ 2 + 4 * (1 + 4 * Y) ^ 3) / (Y * (1 + 4 * Y) ^ 2) := by
  field_simp
  grobner

private lemma even_fiveCoreCount_theta_id :
    2 * 𝔣 4 * 𝔣 10 ^ 3 * (X ^ 2 * expand 2 (by norm_num) Φ * expand 20 (by norm_num) Ψ +
        expand 4 (by norm_num) Ψ * expand 10 (by norm_num) Φ) * 𝔣 1 * rescale (-1) (𝔣 1) =
      𝔣 2 * 𝔣 20 * (𝔣 5 ^ 5 * rescale (-1) (𝔣 1) +
        expand 5 (by norm_num) (rescale (-1) (𝔣 1)) ^ 5 * 𝔣 1) := by
  let L : ℤ⟦X⟧ := 2 * 𝔣 4 * 𝔣 10 ^ 3 *
    (X ^ 2 * expand 2 (by norm_num) Φ * expand 20 (by norm_num) Ψ +
      expand 4 (by norm_num) Ψ * expand 10 (by norm_num) Φ) * 𝔣 1 * rescale (-1) (𝔣 1)
  let R : ℤ⟦X⟧ := 𝔣 2 * 𝔣 20 * (𝔣 5 ^ 5 * rescale (-1) (𝔣 1) +
    expand 5 (by norm_num) (rescale (-1) (𝔣 1)) ^ 5 * 𝔣 1)
  have hsq : L ^ 2 = R ^ 2 := by
    have f (k : ℕ) (hk : k ≠ 0 := by decide) := represents_euler k hk
    have h2 : Represents 2 (fun _ ↦ 2) := by simpa using represents_const 2
    have hX : Represents X (fun q ↦ q) := represents_X
    have hΦ : Represents Φ (fun q ↦ ramanujanThetaRaw q q) := by
      simpa only [PNat.val_ofNat, pow_one] using represents_ramanujanThetaPow 1 1
    have hΨ : Represents Ψ (fun q ↦ ramanujanThetaRaw q (q ^ 3)) := by
      simpa only [PNat.val_ofNat, pow_one] using represents_ramanujanThetaPow 1 3
    have hf1neg := represents_rescale_neg (f 1)
    have hf1neg5 := represents_expand 5 (by norm_num) hf1neg
    have hL : Represents L (fun q ↦ 2 * E q 4 * E q 10 ^ 3 *
        (q ^ 2 * ramanujanThetaRaw (q ^ 2) (q ^ 2) *
          ramanujanThetaRaw (q ^ 20) ((q ^ 20) ^ 3) +
          ramanujanThetaRaw (q ^ 4) ((q ^ 4) ^ 3) *
          ramanujanThetaRaw (q ^ 10) (q ^ 10)) * E q 1 * E (-q) 1) :=
      ((((((h2.mul (f 4)).mul ((f 10).pow 3)).mul
        ((((hX.pow 2).mul (represents_expand 2 (by norm_num) hΦ)).mul
          (represents_expand 20 (by norm_num) hΨ)).add
          ((represents_expand 4 (by norm_num) hΨ).mul
            (represents_expand 10 (by norm_num) hΦ)))).mul (f 1)).mul hf1neg))
    have hR : Represents R (fun q ↦ E q 2 * E q 20 *
        (E q 5 ^ 5 * E (-q) 1 + E (-(q ^ 5)) 1 ^ 5 * E q 1)) :=
      ((f 2).mul (f 20)).mul ((((f 5).pow 5).mul hf1neg).add ((hf1neg5.pow 5).mul (f 1)))
    refine (hL.pow 2).eq_of_eval (hR.pow 2) fun q hq h ↦ ?_
    have hq2 := norm_pow_lt h two_ne_zero
    have hq4 := norm_pow_lt h (by decide : (4 : ℕ) ≠ 0)
    have hq5 := norm_pow_lt h (by decide : (5 : ℕ) ≠ 0)
    have hq10 := norm_pow_lt h (by decide : (10 : ℕ) ≠ 0)
    have hq20 := norm_pow_lt h (by decide : (20 : ℕ) ≠ 0)
    have he1 : E (-q) 1 = E q 2 ^ 3 / (E q 1 * E q 4) := euler_neg h
    have he5 : E (-(q ^ 5)) 1 = E q 10 ^ 3 / (E q 5 * E q 20) := by
      simpa [E, ← pow_mul] using euler_neg hq5
    rw [he1, he5,
      show ramanujanThetaRaw (q ^ 2) (q ^ 2) = E q 4 ^ 5 / (E q 2 ^ 2 * E q 8 ^ 2) by
        simpa [E_pow] using phi_eval (pow_ne_zero 2 hq) hq2,
      show ramanujanThetaRaw (q ^ 10) (q ^ 10) = E q 20 ^ 5 / (E q 10 ^ 2 * E q 40 ^ 2) by
        simpa [E_pow] using phi_eval (pow_ne_zero 10 hq) hq10,
      show ramanujanThetaRaw (q ^ 4) ((q ^ 4) ^ 3) = E q 8 ^ 2 / E q 4 by
        simpa [E_pow] using psi_eval (pow_ne_zero 4 hq) hq4,
      show ramanujanThetaRaw (q ^ 20) ((q ^ 20) ^ 3) = E q 40 ^ 2 / E q 20 by
        simpa [E_pow] using psi_eval (pow_ne_zero 20 hq) hq20]
    have e1 := E_ne h 1; have e2 := E_ne h 2; have e4 := E_ne h 4; have e8 := E_ne h 8
    have e5 := E_ne h 5; have e10 := E_ne h 10; have e20 := E_ne h 20; have e40 := E_ne h 40
    -- Use level_five and dual_level_five at q^2 and level_five at q^4 and -q^2.
    have hL2 := level_five (pow_ne_zero 2 hq) hq2
    have hD2 := dual_level_five (pow_ne_zero 2 hq) hq2
    have hL4 := level_five (pow_ne_zero 4 hq) hq4
    have hm2 := level_five_neg (pow_ne_zero 2 hq) hq2
    simp only [E_pow, Nat.reduceMul] at hL2 hD2 hL4 hm2
    have h9f := analytic_9f hq h
    rw [he1, show E (-q) 5 = E q 10 ^ 3 / (E q 5 * E q 20) by
      have h5' : (-q) ^ 5 = -(q ^ 5) := by ring
      simpa [E, h5', ← pow_mul] using euler_neg hq5] at h9f
    -- Express both sides divided by (E q 2 * E q 20 * E (-q) 1 * E q 1 * q * E q 10 ^ 5 / E q 2)^2
    let Y := q ^ 2 * E q 4 * E q 20 ^ 3 / (E q 2 ^ 3 * E q 10)
    let Z := q ^ 4 * E q 8 * E q 40 ^ 3 / (E q 4 ^ 3 * E q 20)
    have hY0 : Y ≠ 0 := by
      dsimp [Y]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq) e4) (pow_ne_zero 3 e20))
        (mul_ne_zero (pow_ne_zero 3 e2) e10)
    have hZ0 : Z ≠ 0 := by
      dsimp [Z]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hq) e8) (pow_ne_zero 3 e40))
        (mul_ne_zero (pow_ne_zero 3 e4) e20)
    have hY : E q 4 ^ 2 * E q 10 ^ 4 / (E q 2 ^ 4 * E q 20 ^ 2) = 1 + 4 * Y := by
      dsimp [Y]; field_simp; linear_combination hL2
    have hY5 : E q 4 ^ 5 * E q 10 / (E q 2 ^ 5 * E q 20) = 1 + 5 * Y := by
      dsimp [Y]; field_simp; linear_combination hD2
    have hZ : E q 8 ^ 2 * E q 20 ^ 4 / (E q 4 ^ 4 * E q 40 ^ 2) = 1 + 4 * Z := by
      dsimp [Z]; field_simp; linear_combination hL4
    have h1Y : 1 + 4 * Y ≠ 0 := by
      rw [← hY]
      exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 e4) (pow_ne_zero 4 e10))
        (mul_ne_zero (pow_ne_zero 4 e2) (pow_ne_zero 2 e20))
    have h1Z : 1 + 4 * Z ≠ 0 := by
      rw [← hZ]
      exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 e8) (pow_ne_zero 4 e20))
        (mul_ne_zero (pow_ne_zero 4 e4) (pow_ne_zero 2 e40))
    have hYZ : Y ^ 2 = Z + 4 * Z ^ 2 + 6 * Y * Z + 20 * Y * Z ^ 2 := by
      have hLm : (1 + 4 * Y) / (1 + 4 * Z) ^ 2 - 1 = 4 * (1 + 4 * Y) * Z / (Y * (1 + 4 * Z)) := by
        rw [← hY, ← hZ]
        dsimp [Y, Z]
        field_simp
        linear_combination hm2
      field_simp at hLm
      linear_combination (1 / 4 : ℂ) * hLm
    -- Now express the LHS^2 and RHS^2 in terms of Y and Z.
    let A := E q 5 ^ 5 / E q 1
    let Am := (E q 10 ^ 3 / (E q 5 * E q 20)) ^ 5 / (E q 2 ^ 3 / (E q 1 * E q 4))
    let B := E q 10 ^ 5 / E q 2
    let C := E q 20 ^ 5 / E q 4
    have hB0 : B ≠ 0 := div_ne_zero (pow_ne_zero 5 e10) e2
    have hAmul : A * Am = B ^ 3 / C := by dsimp [A, Am, B, C]; field_simp
    have hAsub : A - Am = 2 * q * B + 4 * q ^ 3 * C := by
      dsimp [A, Am, B, C]; field_simp at h9f ⊢; linear_combination h9f
    have hCB : C / B = Y / (q ^ 2 * (1 + 4 * Y)) := by
      rw [← hY]; dsimp [B, C, Y]; field_simp
    have hR_val : ((A + Am) / (q * B)) ^ 2 =
        (4 * Y * (1 + 6 * Y) ^ 2 + 4 * (1 + 4 * Y) ^ 3) / (Y * (1 + 4 * Y) ^ 2) := by
      have hsq' : (A + Am) ^ 2 = (A - Am) ^ 2 + 4 * (A * Am) := by ring
      rw [div_pow, hsq', hAsub, hAmul]
      have h1 : (2 * q * B + 4 * q ^ 3 * C) / (q * B) = 2 + 4 * q ^ 2 * (C / B) := by
        field_simp
      have h2 : (B ^ 3 / C) / (q * B) ^ 2 = 1 / (q ^ 2 * (C / B)) := by
        have hC0 : C ≠ 0 := div_ne_zero (pow_ne_zero 5 e20) e4
        field_simp
      rw [add_div, ← div_pow, h1, mul_div_assoc, h2, hCB]
      field_simp
      ring
    let t1 := 2 * q * E q 4 ^ 6 * E q 40 ^ 2 / (E q 2 ^ 2 * E q 8 ^ 2 * E q 10 ^ 2 * E q 20 ^ 2)
    let t2 := 2 * E q 8 ^ 2 * E q 20 ^ 4 / (q * E q 10 ^ 4 * E q 40 ^ 2)
    have ht1_sq : t1 ^ 2 = 4 * Y * (1 + 5 * Y) / ((1 + 4 * Y) * (1 + 4 * Z) ^ 2) := by
      rw [← hY, ← hY5, ← hZ]
      dsimp [t1, Y]
      field_simp
      ring
    have ht2_sq : t2 ^ 2 = 4 * (1 + 5 * Y) ^ 3 * (1 + 4 * Z) ^ 2 / (Y * (1 + 4 * Y) ^ 3) := by
      rw [← hY, ← hY5, ← hZ]
      dsimp [t2, Y]
      field_simp
      ring
    have ht12 : t1 * t2 = 4 * (1 + 5 * Y) ^ 2 / (1 + 4 * Y) ^ 2 := by
      rw [← hY, ← hY5]
      dsimp [t1, t2]
      field_simp
      ring
    have hL_val : (t1 + t2) ^ 2 = ((A + Am) / (q * B)) ^ 2 := by
      rw [add_sq, ht1_sq, ht2_sq, mul_assoc 2 t1 t2, ht12, hR_val]
      exact even_fiveCore_alg hY0 h1Y h1Z hYZ
    have hL_eq : (2 * E q 4 * E q 10 ^ 3 *
        (q ^ 2 * (E q 4 ^ 5 / (E q 2 ^ 2 * E q 8 ^ 2)) * (E q 40 ^ 2 / E q 20) +
          E q 8 ^ 2 / E q 4 * (E q 20 ^ 5 / (E q 10 ^ 2 * E q 40 ^ 2))) *
        E q 1 * (E q 2 ^ 3 / (E q 1 * E q 4))) =
        (E q 2 * E q 20 * (E q 2 ^ 3 / (E q 1 * E q 4)) * E q 1 * (q * B)) * (t1 + t2) := by
      dsimp [B, t1, t2]
      field_simp
    have hR_eq : E q 2 * E q 20 *
        (E q 5 ^ 5 * (E q 2 ^ 3 / (E q 1 * E q 4)) +
          (E q 10 ^ 3 / (E q 5 * E q 20)) ^ 5 * E q 1) =
        (E q 2 * E q 20 * (E q 2 ^ 3 / (E q 1 * E q 4)) * E q 1 * (q * B)) *
          ((A + Am) / (q * B)) := by
      dsimp [A, Am, B]
      field_simp
    rw [hL_eq, hR_eq, mul_pow, mul_pow, hL_val]
    ring
  have hfac : (L - R) * (L + R) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have hc := congrArg constantCoeff h
    have hL0 : constantCoeff L = 2 := by
      simp only [L, map_mul, map_add, map_pow, map_ofNat, constantCoeff_X, constantCoeff_expand,
        constantCoeff_rescale_neg, constantCoeff_ramanujanThetaPow,
        constantCoeff_qEulerProduct (by decide : 1 ≤ 1),
        constantCoeff_qEulerProduct (by decide : 1 ≤ 4),
        constantCoeff_qEulerProduct (by decide : 1 ≤ 10)]
      norm_num
    have hR0 : constantCoeff R = 2 := by
      simp only [R, map_mul, map_add, map_pow, constantCoeff_expand, constantCoeff_rescale_neg,
        constantCoeff_qEulerProduct (by decide : 1 ≤ 1),
        constantCoeff_qEulerProduct (by decide : 1 ≤ 2),
        constantCoeff_qEulerProduct (by decide : 1 ≤ 5),
        constantCoeff_qEulerProduct (by decide : 1 ≤ 20)]
      norm_num
    rw [map_add, hL0, hR0] at hc
    norm_num at hc

private lemma phiFiveCoreAnalog_odd_sub_two_fiveCoreCount_even (n : ℕ) :
    phiFiveCoreAnalog (2 * n + 1) - 2 * fiveCoreCount (2 * n) =
      coeff n (4 * X ^ 2 * Φ * expand 5 (by norm_num) Φ * expand 10 (by norm_num) Ψ ^ 2 +
        4 * X * expand 2 (by norm_num) Ψ * expand 5 (by norm_num) Φ ^ 2 *
          expand 10 (by norm_num) Ψ) := by
  have ha_neg : rescale (-1) (mk phiFiveCoreAnalog) * 𝔣 10 ^ 5 =
      rescale (-1) (mk fiveCoreCount) ^ 2 * 𝔣 2 := by
    have := congrArg (rescale (-1 : ℤ)) phiFiveCoreAnalog_mul_f10
    simpa only [map_mul, map_pow, qEulerProduct_eq_expand 10 (by decide),
      qEulerProduct_eq_expand 2 (by decide),
      rescale_neg_expand_even 10 (by decide) (by decide),
      rescale_neg_expand_even 2 (by decide) (by decide)] using this
  have hdiff : (mk phiFiveCoreAnalog - rescale (-1) (mk phiFiveCoreAnalog)) * 𝔣 10 ^ 5 =
      (mk fiveCoreCount - rescale (-1) (mk fiveCoreCount)) *
        (mk fiveCoreCount + rescale (-1) (mk fiveCoreCount)) * 𝔣 2 := by
    linear_combination phiFiveCoreAnalog_mul_f10 - ha_neg
  have h2 : expand 2 (by norm_num) (mk fiveCoreCount) * 𝔣 2 = 𝔣 10 ^ 5 := by
    have := congrArg (expand 2 (by norm_num)) mk_fiveCoreCount_mul_f1
    simpa only [map_mul, map_pow, expand_qEulerProduct 2 1 (by decide) (by decide),
      expand_qEulerProduct 2 5 (by decide) (by decide), Nat.reduceMul] using this
  have h4 : expand 4 (by norm_num) (mk fiveCoreCount) * 𝔣 4 = 𝔣 20 ^ 5 := by
    have := congrArg (expand 4 (by norm_num)) mk_fiveCoreCount_mul_f1
    simpa only [map_mul, map_pow, expand_qEulerProduct 4 1 (by decide) (by decide),
      expand_qEulerProduct 4 5 (by decide) (by decide), Nat.reduceMul] using this
  have hstep1 : (mk phiFiveCoreAnalog - rescale (-1) (mk phiFiveCoreAnalog) -
      2 * X * (mk fiveCoreCount + rescale (-1) (mk fiveCoreCount))) * 𝔣 4 * 𝔣 10 ^ 5 =
      4 * X ^ 3 * 𝔣 2 * 𝔣 20 ^ 5 * (mk fiveCoreCount + rescale (-1) (mk fiveCoreCount)) := by
    rw [fiveCoreCount_two_dissection] at hdiff
    linear_combination 𝔣 4 * hdiff +
      2 * X * 𝔣 4 * (mk fiveCoreCount + rescale (-1) (mk fiveCoreCount)) * h2 +
      4 * X ^ 3 * 𝔣 2 * (mk fiveCoreCount + rescale (-1) (mk fiveCoreCount)) * h4
  have hphi_psi : expand 10 (by norm_num) Φ * expand 20 (by norm_num) Ψ * 𝔣 10 ^ 2 = 𝔣 20 ^ 4 := by
    have f (k : ℕ) (hk : k ≠ 0 := by decide) := represents_euler k hk
    have hΦ : Represents Φ (fun q ↦ ramanujanThetaRaw q q) := by
      simpa only [PNat.val_ofNat, pow_one] using represents_ramanujanThetaPow 1 1
    have hΨ : Represents Ψ (fun q ↦ ramanujanThetaRaw q (q ^ 3)) := by
      simpa only [PNat.val_ofNat, pow_one] using represents_ramanujanThetaPow 1 3
    refine (((represents_expand 10 (by norm_num) hΦ).mul
      (represents_expand 20 (by norm_num) hΨ)).mul ((f 10).pow 2)).eq_of_eval
      ((f 20).pow 4) fun q hq h ↦ ?_
    have hq10 := norm_pow_lt h (by decide : (10 : ℕ) ≠ 0)
    have hq20 := norm_pow_lt h (by decide : (20 : ℕ) ≠ 0)
    rw [show ramanujanThetaRaw (q ^ 10) (q ^ 10) = E q 20 ^ 5 / (E q 10 ^ 2 * E q 40 ^ 2) by
        simpa [E_pow] using phi_eval (pow_ne_zero 10 hq) hq10,
      show ramanujanThetaRaw (q ^ 20) ((q ^ 20) ^ 3) = E q 40 ^ 2 / E q 20 by
        simpa [E_pow] using psi_eval (pow_ne_zero 20 hq) hq20]
    field_simp [E_ne h 10, E_ne h 20, E_ne h 40]
  have hsum_c : (mk fiveCoreCount + rescale (-1) (mk fiveCoreCount)) * 𝔣 1 * rescale (-1) (𝔣 1) =
      𝔣 5 ^ 5 * rescale (-1) (𝔣 1) + expand 5 (by norm_num) (rescale (-1) (𝔣 1)) ^ 5 * 𝔣 1 := by
    have h1n : rescale (-1) (mk fiveCoreCount) * rescale (-1) (𝔣 1) =
        expand 5 (by norm_num) (rescale (-1) (𝔣 1)) ^ 5 := by
      have := congrArg (rescale (-1 : ℤ)) mk_fiveCoreCount_mul_f1
      rw [map_mul, map_pow, qEulerProduct_eq_expand 5 (by decide), ← qEulerProduct_one,
        rescale_neg_expand_odd 5 (by decide) (by decide)] at this
      exact this
    linear_combination rescale (-1) (𝔣 1) * mk_fiveCoreCount_mul_f1 + 𝔣 1 * h1n
  have hmain : mk phiFiveCoreAnalog - rescale (-1) (mk phiFiveCoreAnalog) -
      2 * X * (mk fiveCoreCount + rescale (-1) (mk fiveCoreCount)) =
      2 * X * expand 2 (by norm_num)
        (4 * X ^ 2 * Φ * expand 5 (by norm_num) Φ * expand 10 (by norm_num) Ψ ^ 2 +
          4 * X * expand 2 (by norm_num) Ψ * expand 5 (by norm_num) Φ ^ 2 *
            expand 10 (by norm_num) Ψ) := by
    have hne : 𝔣 4 * 𝔣 10 ^ 5 * 𝔣 1 * rescale (-1) (𝔣 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (qEulerProduct_ne_zero 4)
        (pow_ne_zero 5 (qEulerProduct_ne_zero 10))) (qEulerProduct_ne_zero 1))
        (rescale_neg_ne_zero (constantCoeff_qEulerProduct (by decide)))
    apply mul_right_cancel₀ hne
    simp only [map_add, map_mul, map_pow, map_ofNat, expand_X, expand_expand, Nat.reduceMul]
    have hev := even_fiveCoreCount_theta_id
    linear_combination 𝔣 1 * rescale (-1) (𝔣 1) * hstep1 +
      4 * X ^ 3 * 𝔣 2 * 𝔣 20 ^ 5 * hsum_c -
      4 * X ^ 3 * 𝔣 20 ^ 4 * hev -
      8 * X ^ 3 * 𝔣 4 * 𝔣 10 ^ 3 *
        (X ^ 2 * expand 2 (by norm_num) Φ * expand 20 (by norm_num) Ψ +
          expand 4 (by norm_num) Ψ * expand 10 (by norm_num) Φ) *
        𝔣 1 * rescale (-1) (𝔣 1) * hphi_psi
  have hc := congrArg (coeff (2 * n + 1)) hmain
  simp only [map_sub, coeff_mk, coeff_rescale,
    show (-1 : ℤ) ^ (2 * n + 1) = -1 by rw [pow_succ, pow_mul]; norm_num,
    neg_one_mul, sub_neg_eq_add] at hc
  rw [mul_assoc 2 X (mk fiveCoreCount + rescale (-1) (mk fiveCoreCount)),
    mul_assoc 2 X (expand 2 (by norm_num) _),
    coeff_ofNat_mul, coeff_ofNat_mul, coeff_succ_X_mul, coeff_succ_X_mul,
    map_add, coeff_mk, coeff_rescale, coeff_mk,
    show (-1 : ℤ) ^ (2 * n) = 1 by rw [pow_mul]; norm_num, one_mul,
    coeff_expand_mul] at hc
  omega

private lemma phiFiveCoreAnalog_four_mul_add_two (n : ℕ) :
    phiFiveCoreAnalog (4 * n + 2) =
      3 * phiFiveCoreAnalog (2 * n + 1) - 2 * fiveCoreCount (2 * n) := by
  have hneg := phiFiveCoreAnalog_sub_four_fiveCoreCount
  have hpos := congrArg (rescale (-1 : ℤ)) hneg
  simp only [map_sub, map_mul, map_pow, map_ofNat, rescale_X, map_neg, map_one,
    rescale_neg_expand_odd 5 (by decide) (by decide), rescale_neg_rescale_neg] at hpos
  have hsum : mk phiFiveCoreAnalog + rescale (-1) (mk phiFiveCoreAnalog) =
      4 * X * (mk fiveCoreCount - rescale (-1) (mk fiveCoreCount)) +
        (rescale (-1) Φ * expand 5 (by norm_num) (rescale (-1) Φ) ^ 3 +
          Φ * expand 5 (by norm_num) Φ ^ 3) := by
    linear_combination hneg + hpos
  rw [fiveCoreCount_two_dissection] at hsum
  have hphi_neg : rescale (-1) Φ = expand 4 (by norm_num) Φ - 2 * X * expand 8 (by norm_num) Ψ := by
    have := congrArg (rescale (-1 : ℤ)) phi_two_dissection
    simp only [map_add, map_mul, map_ofNat, rescale_X, map_neg, map_one,
      rescale_neg_expand_even 4 (by decide) (by decide),
      rescale_neg_expand_even 8 (by decide) (by decide)] at this
    linear_combination this
  have hphi5 : expand 5 (by norm_num) Φ =
      expand 20 (by norm_num) Φ + 2 * X ^ 5 * expand 40 (by norm_num) Ψ := by
    have := congrArg (expand 5 (by norm_num)) phi_two_dissection
    simpa only [map_add, map_mul, map_ofNat, expand_X, expand_expand, Nat.reduceMul] using this
  have hphi5_neg : expand 5 (by norm_num) (rescale (-1) Φ) =
      expand 20 (by norm_num) Φ - 2 * X ^ 5 * expand 40 (by norm_num) Ψ := by
    have := congrArg (expand 5 (by norm_num)) hphi_neg
    simpa only [map_sub, map_mul, map_ofNat, expand_X, expand_expand, Nat.reduceMul] using this
  let P4 := expand 4 (by norm_num) Φ
  let P20 := expand 20 (by norm_num) Φ
  let Q8 := expand 8 (by norm_num) Ψ
  let Q40 := expand 40 (by norm_num) Ψ
  have htheta_eq : rescale (-1) Φ * expand 5 (by norm_num) (rescale (-1) Φ) ^ 3 +
      Φ * expand 5 (by norm_num) Φ ^ 3 =
      (P4 - 2 * X * Q8) * (P20 - 2 * X ^ 5 * Q40) ^ 3 +
        (P4 + 2 * X * Q8) * (P20 + 2 * X ^ 5 * Q40) ^ 3 := by
    rw [hphi5_neg, hphi5, hphi_neg]
    conv_lhs => rhs; lhs; rw [phi_two_dissection]
  rw [htheta_eq] at hsum
  have hc := congrArg (coeff (4 * n + 2)) hsum
  simp only [map_add, coeff_mk, coeff_rescale,
    show (-1 : ℤ) ^ (4 * n + 2) = 1 by
      rw [show 4 * n + 2 = 2 * (2 * n + 1) by omega, pow_mul]; norm_num,
    one_mul] at hc
  have hc1 : coeff (4 * n + 2) (4 * X * (2 * X * expand 2 (by norm_num) (mk fiveCoreCount) +
      4 * X ^ 3 * expand 4 (by norm_num) (mk fiveCoreCount))) = 8 * fiveCoreCount (2 * n) := by
    rw [show 4 * X * (2 * X * expand 2 (by norm_num) (mk fiveCoreCount) +
        4 * X ^ 3 * expand 4 (by norm_num) (mk fiveCoreCount)) =
        8 * (X ^ 2 * expand 2 (by norm_num) (mk fiveCoreCount)) +
        16 * (X ^ 4 * expand 4 (by norm_num) (mk fiveCoreCount)) by ring,
      map_add, coeff_ofNat_mul, coeff_ofNat_mul, coeff_X_pow_mul', coeff_X_pow_mul']
    split_ifs with h1 h2
    · have h4nd : ¬ 4 ∣ 4 * n + 2 - 4 := by omega
      rw [show 4 * n + 2 - 2 = 2 * (2 * n) by omega, coeff_expand_mul, coeff_mk,
        coeff_expand_of_not_dvd _ _ _ h4nd]
      ring
    · rw [show 4 * n + 2 - 2 = 2 * (2 * n) by omega, coeff_expand_mul, coeff_mk]
      ring
    · omega
    · omega
  -- Simplify the second term on RHS:
  have hexp : (P4 - 2 * X * Q8) * (P20 - 2 * X ^ 5 * Q40) ^ 3 +
      (P4 + 2 * X * Q8) * (P20 + 2 * X ^ 5 * Q40) ^ 3 =
      2 * expand 4 (by norm_num) (Φ * expand 5 (by norm_num) Φ ^ 3 +
        16 * X ^ 4 * expand 2 (by norm_num) Ψ * expand 10 (by norm_num) Ψ ^ 3) +
      2 * X ^ 2 * expand 4 (by norm_num)
        (12 * X ^ 2 * Φ * expand 5 (by norm_num) Φ * expand 10 (by norm_num) Ψ ^ 2 +
          12 * X * expand 2 (by norm_num) Ψ * expand 5 (by norm_num) Φ ^ 2 *
            expand 10 (by norm_num) Ψ) := by
    simp only [map_add, map_mul, map_pow, map_ofNat, expand_X, expand_expand, Nat.reduceMul,
      P4, P20, Q8, Q40]
    ring
  have hc2 : coeff (4 * n + 2) ((P4 - 2 * X * Q8) * (P20 - 2 * X ^ 5 * Q40) ^ 3 +
      (P4 + 2 * X * Q8) * (P20 + 2 * X ^ 5 * Q40) ^ 3) =
      6 * (phiFiveCoreAnalog (2 * n + 1) - 2 * fiveCoreCount (2 * n)) := by
    rw [hexp, map_add, coeff_ofNat_mul, coeff_expand_of_not_dvd _ _ _ (by omega),
      mul_assoc 2 (X ^ 2) (expand 4 (by norm_num) _),
      coeff_ofNat_mul, coeff_X_pow_mul']
    simp only [show 2 ≤ 4 * n + 2 by omega, ↓reduceIte, show 4 * n + 2 - 2 = 4 * n by omega,
      coeff_expand_mul]
    rw [phiFiveCoreAnalog_odd_sub_two_fiveCoreCount_even n]
    rw [show 12 * X ^ 2 * Φ * expand 5 (by norm_num) Φ * expand 10 (by norm_num) Ψ ^ 2 +
        12 * X * expand 2 (by norm_num) Ψ * expand 5 (by norm_num) Φ ^ 2 *
          expand 10 (by norm_num) Ψ =
        3 * (4 * X ^ 2 * Φ * expand 5 (by norm_num) Φ * expand 10 (by norm_num) Ψ ^ 2 +
          4 * X * expand 2 (by norm_num) Ψ * expand 5 (by norm_num) Φ ^ 2 *
            expand 10 (by norm_num) Ψ) by ring, coeff_ofNat_mul]
    ring
  rw [← map_add, hc1, hc2] at hc
  omega

private lemma phiFiveCoreAnalog_odd_zero_mod_five (m : ℕ) (hm : m % 5 = 0 ∨ m % 5 = 4) :
    phiFiveCoreAnalog (2 * m + 1) = 2 * fiveCoreCount (2 * m) := by
  have h := phiFiveCoreAnalog_odd_sub_two_fiveCoreCount_even m
  have h1 : coeff m (4 * X ^ 2 * Φ * expand 5 (by norm_num) Φ * expand 10 (by norm_num) Ψ ^ 2) =
      0 := by
    rw [show 4 * X ^ 2 * Φ * expand 5 (by norm_num) Φ * expand 10 (by norm_num) Ψ ^ 2 =
        4 * ((X ^ 2 * Φ) * expand 5 (by norm_num) (Φ * expand 2 (by norm_num) Ψ ^ 2)) by
          simp only [map_mul, map_pow]
          rw [show expand 5 (by norm_num) (expand 2 (by norm_num) Ψ) = expand 10 (by norm_num) Ψ by
            simpa using (expand_mul 5 (by norm_num) 2 (by norm_num) Ψ).symm]
          ring,
      coeff_ofNat_mul]
    have hz : coeff m ((X ^ 2 * Φ) * expand 5 (by norm_num) (Φ * expand 2 (by norm_num) Ψ ^ 2)) =
        0 := by
      rcases hm with h0 | h4
      · exact coeff_mul_expand_five_eq_zero (r := 0) (fun k hk ↦ by
          rw [coeff_X_pow_mul']
          split_ifs with hle
          · exact coeff_phi_zero_mod_five (k - 2) (.inr (by omega))
          · rfl) h0
      · exact coeff_mul_expand_five_eq_zero (r := 4) (fun k hk ↦ by
          rw [coeff_X_pow_mul']
          split_ifs with hle
          · exact coeff_phi_zero_mod_five (k - 2) (.inl (by omega))
          · rfl) h4
    rw [hz, mul_zero]
  have h2 : coeff m (4 * X * expand 2 (by norm_num) Ψ * expand 5 (by norm_num) Φ ^ 2 *
      expand 10 (by norm_num) Ψ) = 0 := by
    rw [show 4 * X * expand 2 (by norm_num) Ψ * expand 5 (by norm_num) Φ ^ 2 *
        expand 10 (by norm_num) Ψ =
        4 * ((X * expand 2 (by norm_num) Ψ) *
          expand 5 (by norm_num) (Φ ^ 2 * expand 2 (by norm_num) Ψ)) by
          simp only [map_mul, map_pow]
          rw [show expand 5 (by norm_num) (expand 2 (by norm_num) Ψ) = expand 10 (by norm_num) Ψ by
            simpa using (expand_mul 5 (by norm_num) 2 (by norm_num) Ψ).symm]
          ring,
      coeff_ofNat_mul]
    have hz : coeff m ((X * expand 2 (by norm_num) Ψ) *
        expand 5 (by norm_num) (Φ ^ 2 * expand 2 (by norm_num) Ψ)) = 0 := by
      rcases hm with h0 | h4
      · exact coeff_mul_expand_five_eq_zero (r := 0) (fun k hk ↦ by
          cases k with
          | zero => exact coeff_zero_X_mul _
          | succ k =>
            rw [coeff_succ_X_mul]
            by_cases h2k : 2 ∣ k
            · obtain ⟨j, rfl⟩ := h2k
              rw [coeff_expand_mul]
              exact coeff_psi_zero_mod_five j (.inl (by omega))
            · exact coeff_expand_of_not_dvd _ _ _ h2k) h0
      · exact coeff_mul_expand_five_eq_zero (r := 4) (fun k hk ↦ by
          cases k with
          | zero => omega
          | succ k =>
            rw [coeff_succ_X_mul]
            by_cases h2k : 2 ∣ k
            · obtain ⟨j, rfl⟩ := h2k
              rw [coeff_expand_mul]
              exact coeff_psi_zero_mod_five j (.inr (by omega))
            · exact coeff_expand_of_not_dvd _ _ _ h2k) h4
    rw [hz, mul_zero]
  rw [map_add, h1, h2, add_zero] at h
  omega

end FiveCoreAnalogsComplete

@[expose] public section

/-- **The $\varphi$-analog of the 5-core counts in terms of the 5-core counts.** Let
$f_k = \prod_{m \ge 1} (1 - q^{km})$, let $c_5(n)$ be the coefficient of $q^n$ in $f_5^5 / f_1$,
let $\varphi(q) = \sum_{n \in \mathbb{Z}} q^{n^2}$ and let $\bar a_5(n)$ be the coefficient of
$q^n$ in $\varphi(-q^5)^5 / \varphi(-q)$. For every natural number $n$,
$\bar a_5(5n+2) = 4\, c_5(5n+1)$, $\bar a_5(5n+3) = 4\, c_5(5n+2)$,
$\bar a_5(10n+1) = 2\, c_5(10n)$, $\bar a_5(10n+9) = 2\, c_5(10n+8)$,
$\bar a_5(20n+6) = 10\, c_5(10n+2)$ and $\bar a_5(20n+14) = 10\, c_5(10n+6)$.

Source: Subhajit Bandyopadhyay and Nayandeep Deka Baruah, *Arithmetic Identities for Some
Analogs of the 5-Core Partition Function*, Journal of Integer Sequences 27 (2024),
Article 24.4.5, Theorem 2 (`jis-2024-24.4.5-thm-2`). -/
public theorem phiFiveCoreAnalog_eq_fiveCoreCount (n : ℕ) :
    phiFiveCoreAnalog (5 * n + 2) = 4 * fiveCoreCount (5 * n + 1) ∧
      phiFiveCoreAnalog (5 * n + 3) = 4 * fiveCoreCount (5 * n + 2) ∧
      phiFiveCoreAnalog (10 * n + 1) = 2 * fiveCoreCount (10 * n) ∧
      phiFiveCoreAnalog (10 * n + 9) = 2 * fiveCoreCount (10 * n + 8) ∧
      phiFiveCoreAnalog (20 * n + 6) = 10 * fiveCoreCount (10 * n + 2) ∧
      phiFiveCoreAnalog (20 * n + 14) = 10 * fiveCoreCount (10 * n + 6) := by
  refine ⟨FiveCoreAnalogsComplete.phiFiveCoreAnalog_five_mul_add_two n,
    FiveCoreAnalogsComplete.phiFiveCoreAnalog_five_mul_add_three n, ?_, ?_, ?_, ?_⟩
  · simpa [show 2 * (5 * n) + 1 = 10 * n + 1 by omega, show 2 * (5 * n) = 10 * n by omega] using
      FiveCoreAnalogsComplete.phiFiveCoreAnalog_odd_zero_mod_five (5 * n) (.inl (by omega))
  · simpa [show 2 * (5 * n + 4) + 1 = 10 * n + 9 by omega,
        show 2 * (5 * n + 4) = 10 * n + 8 by omega] using
      FiveCoreAnalogsComplete.phiFiveCoreAnalog_odd_zero_mod_five (5 * n + 4) (.inr (by omega))
  · have h4 := FiveCoreAnalogsComplete.phiFiveCoreAnalog_four_mul_add_two (5 * n + 1)
    have h3 := FiveCoreAnalogsComplete.phiFiveCoreAnalog_five_mul_add_three (2 * n)
    rw [show 4 * (5 * n + 1) + 2 = 20 * n + 6 by omega,
      show 2 * (5 * n + 1) + 1 = 5 * (2 * n) + 3 by omega,
      show 2 * (5 * n + 1) = 10 * n + 2 by omega] at h4
    rw [show 5 * (2 * n) + 2 = 10 * n + 2 by omega] at h3
    omega
  · have h4 := FiveCoreAnalogsComplete.phiFiveCoreAnalog_four_mul_add_two (5 * n + 3)
    have h2 := FiveCoreAnalogsComplete.phiFiveCoreAnalog_five_mul_add_two (2 * n + 1)
    rw [show 4 * (5 * n + 3) + 2 = 20 * n + 14 by omega,
      show 2 * (5 * n + 3) + 1 = 5 * (2 * n + 1) + 2 by omega,
      show 2 * (5 * n + 3) = 10 * n + 6 by omega] at h4
    rw [show 5 * (2 * n + 1) + 1 = 10 * n + 6 by omega] at h2
    omega

/-- **Congruences for the $\varphi$-analog of the 5-core counts.** Let
$\varphi(q) = \sum_{n \in \mathbb{Z}} q^{n^2}$ and let $\bar a_5(n)$ be the coefficient of $q^n$
in $\varphi(-q^5)^5 / \varphi(-q)$. For every natural number $k \ge 2$ and every natural number
$n$, $\bar a_5(20n+6) \equiv 0 \pmod{10}$, $\bar a_5(20n+14) \equiv 0 \pmod{10}$ and
$4\, \bar a_5(5^k n) \equiv 5\, \bar a_5(n) - \bar a_5(5n) \pmod{5^k}$.

Source: Subhajit Bandyopadhyay and Nayandeep Deka Baruah, *Arithmetic Identities for Some
Analogs of the 5-Core Partition Function*, Journal of Integer Sequences 27 (2024),
Article 24.4.5, Corollary 3 (`jis-2024-24.4.5-cor-3`). -/
public theorem phiFiveCoreAnalog_congruences {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    phiFiveCoreAnalog (20 * n + 6) ≡ 0 [ZMOD 10] ∧
      phiFiveCoreAnalog (20 * n + 14) ≡ 0 [ZMOD 10] ∧
      4 * phiFiveCoreAnalog (5 ^ k * n) ≡ 5 * phiFiveCoreAnalog n - phiFiveCoreAnalog (5 * n)
        [ZMOD 5 ^ k] := by
  obtain ⟨_, _, _, _, h6, h14⟩ := phiFiveCoreAnalog_eq_fiveCoreCount n
  refine ⟨?_, ?_, ?_⟩
  · rw [Int.modEq_zero_iff_dvd, h6]
    exact dvd_mul_right 10 _
  · rw [Int.modEq_zero_iff_dvd, h14]
    exact dvd_mul_right 10 _
  · have hrec := phiFiveCoreAnalog_five_pow_mul hk n
    obtain ⟨m, hm⟩ : (4 : ℤ) ∣ 5 ^ k - 1 := sub_one_dvd_pow_sub_one (5 : ℤ) k
    have h4 : 4 * phiFiveCoreAnalog (5 ^ k * n) -
        (5 * phiFiveCoreAnalog n - phiFiveCoreAnalog (5 * n)) =
        5 ^ k * (phiFiveCoreAnalog (5 * n) - phiFiveCoreAnalog n) := by
      rw [hrec, show ((5 : ℤ) ^ k - 1) / 4 = m by omega,
        show ((5 : ℤ) ^ k - 5) / 4 = m - 1 by omega]
      linear_combination (phiFiveCoreAnalog (5 * n) - phiFiveCoreAnalog n) * (-hm)
    exact Int.modEq_iff_dvd.mpr ⟨-(phiFiveCoreAnalog (5 * n) - phiFiveCoreAnalog n), by
      linear_combination -h4⟩

end

namespace FiveCoreAnalogsComplete

private lemma psiFiveCoreAnalog_two_dissection :
    mk psiFiveCoreAnalog - rescale (-1) (mk psiFiveCoreAnalog) =
      4 * X ^ 3 * expand 2 (by norm_num) (rescale (-1) (mk psiFiveCoreAnalog)) +
        2 * X * expand 4 (by norm_num) (mk fiveCoreCount) := by
  have h9c := theta_level_five_identities.2.2.1
  have h1 : expand 5 (by norm_num) (rescale (-1) Ψ) ^ 5 =
      mk psiFiveCoreAnalog * rescale (-1) Ψ := mk_psiFiveCoreAnalog_mul.symm
  have h1n : expand 5 (by norm_num) Ψ ^ 5 =
      rescale (-1) (mk psiFiveCoreAnalog) * Ψ := by
    have := congrArg (rescale (-1 : ℤ)) mk_psiFiveCoreAnalog_mul
    simpa only [map_mul, map_pow, rescale_neg_expand_odd 5 (by decide) (by decide),
      rescale_neg_rescale_neg] using this.symm
  have h2 : expand 10 (by norm_num) Ψ ^ 5 =
      expand 2 (by norm_num) (rescale (-1) (mk psiFiveCoreAnalog)) * expand 2 (by norm_num) Ψ := by
    have := congrArg (expand 2 (by norm_num)) h1n
    simpa only [map_mul, map_pow, expand_expand, Nat.reduceMul] using this
  have h4 : 𝔣 20 ^ 5 = expand 4 (by norm_num) (mk fiveCoreCount) * 𝔣 4 := by
    have := congrArg (expand 4 (by norm_num)) mk_fiveCoreCount_mul_f1
    simpa only [map_mul, map_pow, expand_qEulerProduct 4 1 (by decide) (by decide),
      expand_qEulerProduct 4 5 (by decide) (by decide), Nat.reduceMul] using this.symm
  rw [h1, h1n, h2, h4] at h9c
  have hΨne : Ψ ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    rw [constantCoeff_ramanujanThetaPow] at this
    norm_num at this
  have hΨ2ne : expand 2 (by norm_num) Ψ ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    rw [constantCoeff_expand, constantCoeff_ramanujanThetaPow] at this
    norm_num at this
  have hne : rescale (-1) Ψ * Ψ * expand 2 (by norm_num) Ψ * 𝔣 4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero
      (rescale_neg_ne_zero (constantCoeff_ramanujanThetaPow 1 3)) hΨne) hΨ2ne)
      (qEulerProduct_ne_zero 4)
  apply mul_right_cancel₀ hne
  linear_combination h9c

private lemma psiFiveCoreAnalog_four_mul_add_three_aux (n : ℕ) :
    psiFiveCoreAnalog (4 * n + 3) = 2 * psiFiveCoreAnalog (2 * n) := by
  have hc := congrArg (coeff (4 * n + 3)) psiFiveCoreAnalog_two_dissection
  simp only [map_sub, map_add, coeff_mk, coeff_rescale,
    show (-1 : ℤ) ^ (4 * n + 3) = -1 by
      rw [show 4 * n + 3 = 2 * (2 * n + 1) + 1 by omega, pow_succ, pow_mul]; norm_num,
    neg_one_mul, sub_neg_eq_add] at hc
  rw [mul_assoc 4 (X ^ 3), mul_assoc 2 X, coeff_ofNat_mul, coeff_ofNat_mul,
    coeff_X_pow_mul', coeff_succ_X_mul] at hc
  simp only [show 3 ≤ 4 * n + 3 by omega, ↓reduceIte, show 4 * n + 3 - 3 = 2 * (2 * n) by omega,
    coeff_expand_mul, coeff_rescale, coeff_mk,
    show (-1 : ℤ) ^ (2 * n) = 1 by rw [pow_mul]; norm_num, one_mul,
    coeff_expand_of_not_dvd _ _ _ (show ¬ 4 ∣ 4 * n + 2 by omega)] at hc
  omega

private lemma psiFiveCoreAnalog_four_mul_add_one_aux (n : ℕ) :
    psiFiveCoreAnalog (4 * n + 1) =
      fiveCoreCount n - 2 * (if n = 0 then 0 else psiFiveCoreAnalog (2 * n - 1)) := by
  have hc := congrArg (coeff (4 * n + 1)) psiFiveCoreAnalog_two_dissection
  simp only [map_sub, map_add, coeff_mk, coeff_rescale,
    show (-1 : ℤ) ^ (4 * n + 1) = -1 by
      rw [show 4 * n + 1 = 2 * (2 * n) + 1 by omega, pow_succ, pow_mul]; norm_num,
    neg_one_mul, sub_neg_eq_add] at hc
  rw [mul_assoc 4 (X ^ 3), mul_assoc 2 X, coeff_ofNat_mul, coeff_ofNat_mul,
    coeff_X_pow_mul', coeff_succ_X_mul, coeff_expand_mul, coeff_mk] at hc
  split_ifs at hc with hle
  · have hn0 : n ≠ 0 := by omega
    rw [show 4 * n + 1 - 3 = 2 * (2 * n - 1) by omega, coeff_expand_mul, coeff_rescale, coeff_mk,
      show (-1 : ℤ) ^ (2 * n - 1) = -1 by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, pow_succ, pow_mul]; norm_num] at hc
    simp only [hn0, ↓reduceIte]
    omega
  · have hn0 : n = 0 := by omega
    subst hn0
    simp only [↓reduceIte]
    omega

private lemma psi_signed_euler :
    rescale (-1) Ψ * 𝔣 2 = 𝔣 1 * 𝔣 4 := by
  have f (k : ℕ) (hk : k ≠ 0 := by decide) := represents_euler k hk
  have hΨneg : Represents (rescale (-1) Ψ) (fun q ↦ ramanujanThetaRaw (-q) ((-q) ^ 3)) :=
    represents_rescale_neg (by simpa only [PNat.val_ofNat, pow_one] using
      represents_ramanujanThetaPow 1 3)
  refine (hΨneg.mul (f 2)).eq_of_eval ((f 1).mul (f 4)) fun q hq h ↦ ?_
  rw [psi_eval (neg_ne_zero.mpr hq) (by simpa using h : ‖-q‖ < 1), euler_neg h,
    show E (-q) 2 = E q 2 by simp [E]]
  change (E q 2 ^ 2 / (E q 2 ^ 3 / (E q 1 * E q 4))) * E q 2 = E q 1 * E q 4
  field_simp [E_ne h 1, E_ne h 2, E_ne h 4]

private lemma psi_extract_recurrence
    {z : ℂ} (hz : IsPrimitiveRoot z 5) (u f b c : ℂ⟦X⟧)
    (hs : phiFiveCoreAnalog_five_pow_mul.V u ≠ 0)
    (hf : f * u = phiFiveCoreAnalog_five_pow_mul.V u ^ 5)
    (hn : phiFiveCoreAnalog_five_pow_mul.normFive z u *
        phiFiveCoreAnalog_five_pow_mul.V (phiFiveCoreAnalog_five_pow_mul.V u) =
      phiFiveCoreAnalog_five_pow_mul.V u ^ 6)
    (hbc : phiFiveCoreAnalog_five_pow_mul.V (phiFiveCoreAnalog_five_pow_mul.V u) ^ 2 + b * c =
      -phiFiveCoreAnalog_five_pow_mul.V u ^ 2)
    (hu : ∀ i < 5, rescale (z ^ i) u =
      -phiFiveCoreAnalog_five_pow_mul.V (phiFiveCoreAnalog_five_pow_mul.V u) +
        C z ^ i * b + C z ^ ((4 * i) % 5) * c) :
    phiFiveCoreAnalog_five_pow_mul.extract (phiFiveCoreAnalog_five_pow_mul.extract f) =
      6 * phiFiveCoreAnalog_five_pow_mul.extract f - 5 * f := by
  open phiFiveCoreAnalog_five_pow_mul in
  let s := V u
  let a := -V s
  have hva : V s = -a := (neg_neg _).symm
  let H := u * s ^ 3
  let J := s * u ^ 3
  have hw : 1 + C z + C z ^ 2 + C z ^ 3 + C z ^ 4 = (0 : ℂ⟦X⟧) := by
    simpa [Finset.sum_range_succ] using
      congrArg (C (R := ℂ)) (hz.geom_sum_eq_zero (by decide : 1 < 5))
  obtain ⟨h₁, h₃, h₄⟩ := conjugate_sums a b c (C z) hw _ hu
  have hsub : b * c = -s ^ 2 - a ^ 2 := by
    dsimp [s, a]
    linear_combination hbc
  have h5 : (5 : ℂ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    norm_num [map_ofNat] at this
  have hV : V f * s = (-a) ^ 5 := by
    have := congrArg V hf
    simpa [s, hva] using this
  have hF : extract f = 5 * f + 5 * H + J := by
    apply expand_injective
    apply mul_left_cancel₀ h5
    apply mul_left_cancel₀ hs
    rw [trace_quotient z hz u f hs hf hn, h₄, hsub]
    simp only [H, J, map_add, map_ofNat, map_mul, map_pow]
    change V s * _ = s * (5 * (5 * V f + 5 * (s * V s ^ 3) + V s * s ^ 3))
    rw [hva]
    linear_combination -25 * hV
  have htws (i : ℕ) : rescale (z ^ i) s = s := by
    apply twist_expand
    rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have hH : extract H = -J := by
    apply expand_injective
    apply mul_left_cancel₀ h5
    rw [← trace_eq z hz]
    simp only [H, J, map_mul, map_pow, map_neg, htws, ← Finset.sum_mul, h₁]
    change 5 * a * s ^ 3 = 5 * -(V s * s ^ 3)
    rw [hva]
    ring
  have hJ : extract J = 5 * H + 6 * J := by
    apply expand_injective
    apply mul_left_cancel₀ h5
    rw [← trace_eq z hz]
    simp only [J, H, map_mul, map_pow, map_add, map_ofNat, htws, ← Finset.mul_sum, h₃, hsub]
    change s * (5 * (a ^ 3 + 6 * a * (-s ^ 2 - a ^ 2))) =
      5 * (5 * (s * V s ^ 3) + 6 * (V s * s ^ 3))
    rw [hva]
    ring
  have hlin : extract (5 * f + 5 * H + J) = 5 * extract f + 5 * extract H + extract J := by
    ext n
    simp [extract]
  calc
    extract (extract f) = 5 * extract f + 5 * extract H + extract J :=
      (congrArg extract hF).trans hlin
    _ = 6 * extract f - 5 * f := by rw [hH, hJ]; linear_combination -hF

private lemma expand_ramanujanThetaPow (d i j : ℕ+) :
    expand (d : ℕ) d.ne_zero (ramanujanThetaPow i j) = ramanujanThetaPow (d * i) (d * j) := by
  let p : Unit → ThetaPiece := fun _ ↦ ⟨0, d, i, j⟩
  have h := theta_dissection (d * i) (d * j) p Prod.snd
    (Equiv.punitProd ℤ).bijective (fun _ z ↦ by
      dsimp [p, thetaWeight]
      ring)
  simpa [p, ThetaPiece.series] using h.symm

private lemma psi_base_recurrence (n : ℕ) :
    psiFiveCoreAnalog (25 * (n + 3) - 3) =
      6 * psiFiveCoreAnalog (5 * (n + 3) - 3) - 5 * psiFiveCoreAnalog n := by
  open phiFiveCoreAnalog_five_pow_mul (V castSeries signed normFive norm_euler trace_eq
    twist_expand signed_expand expand_injective extract map_pentagonal) in
  let E_c := phiFiveCoreAnalog_five_pow_mul.E
  have hz := Complex.isPrimitiveRoot_exp 5 (by decide)
  set z := Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ))
  let ψn : ℂ⟦X⟧ := signed Ψ
  let u : ℂ⟦X⟧ := X * E_c 8 (by decide) ψn
  let f : ℂ⟦X⟧ := X ^ 24 * E_c 8 (by decide) (castSeries (mk psiFiveCoreAnalog))
  have hV8 (g : ℂ⟦X⟧) : V (E_c 8 (by decide) g) = E_c 8 (by decide) (V g) := by
    simp only [V, E_c, phiFiveCoreAnalog_five_pow_mul.E, ← expand_mul]
  have hf : f * u = V u ^ 5 := by
    have hmul : castSeries (mk psiFiveCoreAnalog) * ψn = V ψn ^ 5 := by
      simpa only [ψn, signed, RingHom.comp_apply, castSeries, map_mul, map_pow, map_expand, V,
        phiFiveCoreAnalog_five_pow_mul.E] using congrArg castSeries mk_psiFiveCoreAnalog_mul
    have h8 := congrArg (E_c 8 (by decide)) hmul
    simp only [map_mul, map_pow, ← hV8] at h8
    dsimp [f, u]
    rw [map_mul, expand_X]
    linear_combination X ^ 25 * h8
  have hVu_ne : V u ≠ 0 := by
    intro h
    have hc := congrArg (coeff 5) h
    simp only [u, map_mul, expand_X, coeff_X_pow_mul', le_refl, ↓reduceIte, tsub_self, V, E_c,
      phiFiveCoreAnalog_five_pow_mul.E, coeff_expand, dvd_zero, Nat.zero_div, map_zero] at hc
    have h0 : coeff 0 ψn = 1 := by
      simp [ψn, castSeries, coeff_map, coeff_rescale, coeff_zero_eq_constantCoeff_apply,
        constantCoeff_ramanujanThetaPow]
    simp [h0] at hc
  have hnorm : normFive z u * V (V u) = V u ^ 6 := by
    have hψe : ψn * E_c 2 (by decide) (pentagonalSeries ℂ) =
        pentagonalSeries ℂ * E_c 4 (by decide) (pentagonalSeries ℂ) := by
      have := congrArg castSeries psi_signed_euler
      simpa only [ψn, signed, RingHom.comp_apply, castSeries, map_mul, qEulerProduct_one,
        qEulerProduct_eq_expand 2 (by decide), qEulerProduct_eq_expand 4 (by decide),
        map_expand, map_pentagonal, E_c, phiFiveCoreAnalog_five_pow_mul.E] using this
    have hψe8 : E_c 8 (by decide) ψn * E_c 16 (by decide) (pentagonalSeries ℂ) =
        E_c 8 (by decide) (pentagonalSeries ℂ) * E_c 32 (by decide) (pentagonalSeries ℂ) := by
      have := congrArg (E_c 8 (by decide)) hψe
      simpa only [map_mul, E_c, phiFiveCoreAnalog_five_pow_mul.E, ← expand_mul, Nat.reduceMul]
        using this
    have hn8 : normFive z (E_c 8 (by decide) (pentagonalSeries ℂ)) *
        V (V (E_c 8 (by decide) (pentagonalSeries ℂ))) =
        V (E_c 8 (by decide) (pentagonalSeries ℂ)) ^ 6 := by
      simpa only [V, E_c, phiFiveCoreAnalog_five_pow_mul.E, ← expand_mul, Nat.reduceMul] using
        norm_euler z hz 8 (by decide) (by decide)
    have hn16 : normFive z (E_c 16 (by decide) (pentagonalSeries ℂ)) *
        V (V (E_c 16 (by decide) (pentagonalSeries ℂ))) =
        V (E_c 16 (by decide) (pentagonalSeries ℂ)) ^ 6 := by
      simpa only [V, E_c, phiFiveCoreAnalog_five_pow_mul.E, ← expand_mul, Nat.reduceMul] using
        norm_euler z hz 16 (by decide) (by decide)
    have hn32 : normFive z (E_c 32 (by decide) (pentagonalSeries ℂ)) *
        V (V (E_c 32 (by decide) (pentagonalSeries ℂ))) =
        V (E_c 32 (by decide) (pentagonalSeries ℂ)) ^ 6 := by
      simpa only [V, E_c, phiFiveCoreAnalog_five_pow_mul.E, ← expand_mul, Nat.reduceMul] using
        norm_euler z hz 32 (by decide) (by decide)
    have hd16 : V (E_c 16 (by decide) (pentagonalSeries ℂ)) ≠ 0 := by
      intro h0
      have hc := congrArg constantCoeff h0
      have hp0 := coeff_pentagonalSeries_pentagonal (R := ℂ) 0
      simp [pentagonal_def, coeff_zero_eq_constantCoeff_apply] at hp0
      simp [V, E_c, phiFiveCoreAnalog_five_pow_mul.E, hp0] at hc
    have hnorm_ψ8 : normFive z (E_c 8 (by decide) ψn) * V (V (E_c 8 (by decide) ψn)) =
        V (E_c 8 (by decide) ψn) ^ 6 := by
      have hnm : normFive z (E_c 8 (by decide) ψn) *
          normFive z (E_c 16 (by decide) (pentagonalSeries ℂ)) =
          normFive z (E_c 8 (by decide) (pentagonalSeries ℂ)) *
          normFive z (E_c 32 (by decide) (pentagonalSeries ℂ)) := by
        simpa only [phiFiveCoreAnalog_five_pow_mul.norm_mul] using congrArg (normFive z) hψe8
      have hV1 : V (E_c 8 (by decide) ψn) * V (E_c 16 (by decide) (pentagonalSeries ℂ)) =
          V (E_c 8 (by decide) (pentagonalSeries ℂ)) *
          V (E_c 32 (by decide) (pentagonalSeries ℂ)) := by
        simpa only [map_mul] using congrArg V hψe8
      have hV2 : V (V (E_c 8 (by decide) ψn)) * V (V (E_c 16 (by decide) (pentagonalSeries ℂ))) =
          V (V (E_c 8 (by decide) (pentagonalSeries ℂ))) *
          V (V (E_c 32 (by decide) (pentagonalSeries ℂ))) := by
        simpa only [map_mul] using congrArg V hV1
      apply mul_right_cancel₀ (pow_ne_zero 6 hd16)
      calc
        normFive z (E_c 8 (by decide) ψn) * V (V (E_c 8 (by decide) ψn)) *
            V (E_c 16 (by decide) (pentagonalSeries ℂ)) ^ 6 =
            (normFive z (E_c 8 (by decide) ψn) *
              normFive z (E_c 16 (by decide) (pentagonalSeries ℂ))) *
            (V (V (E_c 8 (by decide) ψn)) * V (V (E_c 16 (by decide) (pentagonalSeries ℂ)))) := by
          rw [← hn16]; ring
        _ = (normFive z (E_c 8 (by decide) (pentagonalSeries ℂ)) *
              V (V (E_c 8 (by decide) (pentagonalSeries ℂ)))) *
            (normFive z (E_c 32 (by decide) (pentagonalSeries ℂ)) *
              V (V (E_c 32 (by decide) (pentagonalSeries ℂ)))) := by
          rw [hnm, hV2]; ring
        _ = (V (E_c 8 (by decide) ψn) * V (E_c 16 (by decide) (pentagonalSeries ℂ))) ^ 6 := by
          rw [hn8, hn32, ← mul_pow, ← hV1]
        _ = V (E_c 8 (by decide) ψn) ^ 6 * V (E_c 16 (by decide) (pentagonalSeries ℂ)) ^ 6 :=
          mul_pow _ _ _
    have hnormX : normFive z (X : ℂ⟦X⟧) = X ^ 5 := by
      simp only [normFive, rescale_X, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, ← map_prod]
      have hz10 : ∏ i ∈ Finset.range 5, z ^ i = 1 := by
        simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, pow_one]
        rw [show z * z ^ 2 * z ^ 3 * z ^ 4 = (z ^ 5) ^ 2 by ring, hz.pow_eq_one, one_pow]
      rw [hz10, map_one, one_mul]
    dsimp [u]
    rw [phiFiveCoreAnalog_five_pow_mul.norm_mul, hnormX]
    simp only [map_mul, map_pow, V, phiFiveCoreAnalog_five_pow_mul.E, expand_X]
    calc
      X ^ 5 * normFive z (E_c 8 (by decide) ψn) *
          ((X ^ 5) ^ 5 * V (V (E_c 8 (by decide) ψn))) =
          X ^ 30 * (normFive z (E_c 8 (by decide) ψn) * V (V (E_c 8 (by decide) ψn))) := by ring
      _ = X ^ 30 * V (E_c 8 (by decide) ψn) ^ 6 := by rw [hnorm_ψ8]
      _ = (X ^ 5 * V (E_c 8 (by decide) ψn)) ^ 6 := by ring
  let b : ℂ⟦X⟧ := X * E_c 8 (by decide) (signed (ramanujanThetaPow 10 15))
  let c : ℂ⟦X⟧ := -X ^ 9 * E_c 8 (by decide) (signed (ramanujanThetaPow 5 20))
  have h25_eq : E_c 8 (by decide) (signed (expand 25 (by norm_num) Ψ)) =
      V (V (E_c 8 (by decide) ψn)) := by
    rw [signed_expand Ψ 25 (by decide) (by decide)]
    change E_c 8 (by decide) (E_c 25 (by decide) ψn) = V (V (E_c 8 (by decide) ψn))
    simp only [V, E_c, phiFiveCoreAnalog_five_pow_mul.E, ← expand_mul]
  have h5_eq : E_c 8 (by decide) (signed (expand 5 (by norm_num) Ψ)) =
      V (E_c 8 (by decide) ψn) := by
    rw [signed_expand Ψ 5 (by decide) (by decide), hV8]
  have hu_decomp : u = -V (V u) + b + c := by
    have h5 := congrArg (fun g ↦ X * E_c 8 (by decide) (signed g)) theta_five_dissections.2
    simp only [map_add, map_mul, map_pow] at h5
    rw [h25_eq] at h5
    have hX1 : E_c 8 (by decide) (signed X) = -X ^ 8 := by
      simp [signed, castSeries, rescale_X, E_c, phiFiveCoreAnalog_five_pow_mul.E]
    rw [hX1] at h5
    have hVV : V (V u) = X ^ 25 * V (V (E_c 8 (by decide) ψn)) := by
      dsimp [u]
      simp only [V, E_c, phiFiveCoreAnalog_five_pow_mul.E, map_mul, map_pow, expand_X]
      ring
    dsimp [u, b, c] at hVV ⊢
    linear_combination h5 + hVV
  have hbc : V (V u) ^ 2 + b * c = -V u ^ 2 := by
    have h9e := theta_level_five_identities.2.2.2.2.1
    have h14 : expand 5 (by norm_num) (ramanujanThetaPow 1 4) = ramanujanThetaPow 5 20 :=
      expand_ramanujanThetaPow 5 1 4
    have h23 : expand 5 (by norm_num) (ramanujanThetaPow 2 3) = ramanujanThetaPow 10 15 :=
      expand_ramanujanThetaPow 5 2 3
    have h9e5 := congrArg (fun g ↦ E_c 8 (by decide) (signed (expand 5 (by norm_num) g))) h9e
    simp only [map_sub, map_mul, map_pow, expand_X, expand_expand, Nat.reduceMul, h14, h23] at h9e5
    rw [h5_eq, h25_eq] at h9e5
    have hX1 : E_c 8 (by decide) (signed X) = -X ^ 8 := by
      simp [signed, castSeries, rescale_X, E_c, phiFiveCoreAnalog_five_pow_mul.E]
    rw [hX1] at h9e5
    have hVu : V u = X ^ 5 * V (E_c 8 (by decide) ψn) := by
      dsimp [u]; simp only [V, E_c, phiFiveCoreAnalog_five_pow_mul.E, map_mul, expand_X]
    have hVVu : V (V u) = X ^ 25 * V (V (E_c 8 (by decide) ψn)) := by
      rw [hVu]; simp only [V, E_c, phiFiveCoreAnalog_five_pow_mul.E, map_mul, map_pow, expand_X]
      ring
    rw [hVVu, hVu]
    dsimp [b, c]
    linear_combination X ^ 10 * h9e5
  have htw_u (i : ℕ) (_ : i < 5) :
      rescale (z ^ i) u = -V (V u) + C z ^ i * b + C z ^ ((4 * i) % 5) * c := by
    have ht : (z ^ i) ^ 5 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    have hb_tw : rescale (z ^ i) b = C z ^ i * b := by
      dsimp [b]
      rw [map_mul, rescale_X, ← C.map_pow, mul_assoc]
      congr 1
      congr 1
      ext m
      rw [coeff_rescale]
      by_cases h : coeff m (E_c 8 (by decide) (signed (ramanujanThetaPow 10 15))) = 0
      · dsimp only [signed, RingHom.comp_apply] at h; simp [h]
      · have h5m : 5 ∣ m := by
          by_contra hnd
          apply h
          by_cases h8 : 8 ∣ m
          · obtain ⟨k, rfl⟩ := h8
            dsimp only [E_c, phiFiveCoreAnalog_five_pow_mul.E]
            rw [coeff_expand_mul]
            have h5k : ¬ 5 ∣ k := fun hk ↦ hnd (dvd_mul_of_dvd_right hk 8)
            simp [signed, castSeries, coeff_map, coeff_rescale,
              coeff_ramanujanThetaPow_zero_of_not_dvd (i := 10) (j := 15) (d := 5)
                (by decide) (by decide) h5k]
          · exact coeff_expand_of_not_dvd _ _ _ h8
        obtain ⟨k, rfl⟩ := h5m
        rw [pow_mul, ht, one_pow, one_mul]
    have hc_tw : rescale (z ^ i) c = C z ^ ((4 * i) % 5) * c := by
      dsimp [c]
      rw [map_mul, map_neg, map_pow, rescale_X, mul_pow, ← C.map_pow, ← pow_mul]
      have h9i : z ^ (i * 9) = z ^ ((4 * i) % 5) := by
        rw [Nat.mul_comm i 9, pow_eq_pow_mod _ hz.pow_eq_one,
          show 9 * i % 5 = 4 * i % 5 by omega]
      rw [h9i, C.map_pow]
      have hE : rescale (z ^ i) (E_c 8 (by decide) (signed (ramanujanThetaPow 5 20))) =
          E_c 8 (by decide) (signed (ramanujanThetaPow 5 20)) := by
        ext m
        rw [coeff_rescale]
        by_cases h : coeff m (E_c 8 (by decide) (signed (ramanujanThetaPow 5 20))) = 0
        · dsimp only [signed, RingHom.comp_apply] at h; simp [h]
        · have h5m : 5 ∣ m := by
            by_contra hnd
            apply h
            by_cases h8 : 8 ∣ m
            · obtain ⟨k, rfl⟩ := h8
              dsimp only [E_c, phiFiveCoreAnalog_five_pow_mul.E]
              rw [coeff_expand_mul]
              have h5k : ¬ 5 ∣ k := fun hk ↦ hnd (dvd_mul_of_dvd_right hk 8)
              simp [signed, castSeries, coeff_map, coeff_rescale,
                coeff_ramanujanThetaPow_zero_of_not_dvd (i := 5) (j := 20) (d := 5)
                  (by decide) (by decide) h5k]
            · exact coeff_expand_of_not_dvd _ _ _ h8
          obtain ⟨k, rfl⟩ := h5m
          rw [pow_mul, ht, one_pow, one_mul]
      dsimp only [signed, RingHom.comp_apply] at hE
      rw [hE]
      ring
    conv_lhs => rw [hu_decomp]
    rw [map_add, map_add, map_neg, twist_expand _ ht, hb_tw, hc_tw]
  have hrec := psi_extract_recurrence hz u f b c hVu_ne hf hnorm hbc htw_u
  have hc := congrArg (coeff (8 * (n + 3))) hrec
  apply Int.cast_injective (α := ℂ)
  push_cast
  simp only [extract, coeff_mk, map_sub, coeff_ofNat_mul, f, coeff_X_pow_mul'] at hc
  have h1 : 24 ≤ 5 * (5 * (8 * (n + 3))) := by omega
  have h2 : 24 ≤ 5 * (8 * (n + 3)) := by omega
  have h3 : 24 ≤ 8 * (n + 3) := by omega
  simp only [h1, h2, h3, ↓reduceIte] at hc
  dsimp only [E_c, phiFiveCoreAnalog_five_pow_mul.E] at hc
  rw [show 5 * (5 * (8 * (n + 3))) - 24 = 8 * (25 * (n + 3) - 3) by omega,
    show 5 * (8 * (n + 3)) - 24 = 8 * (5 * (n + 3) - 3) by omega,
    show 8 * (n + 3) - 24 = 8 * n by omega,
    coeff_expand_mul, coeff_expand_mul, coeff_expand_mul] at hc
  simpa [castSeries, coeff_map] using hc

end FiveCoreAnalogsComplete

@[expose] public section

/-- **A doubling identity for the ψ-analog of the 5-core partition function.** Let
$\bar b_5(n)$ be the coefficient of $q^n$ in $\psi^5(-q^5)/\psi(-q)$, where
$\psi(q) = \sum_{n \ge 0} q^{n(n+1)/2}$. For every natural number $n$,
$\bar b_5(4n+3) = 2 \bar b_5(2n)$.

Source: Subhajit Bandyopadhyay and Nayandeep Deka Baruah, *Arithmetic Identities for Some
Analogs of the 5-Core Partition Function*, Journal of Integer Sequences 27 (2024),
Article 24.4.5, Theorem 4 (`jis-2024-24.4.5-thm-4`). -/
public theorem psiFiveCoreAnalog_four_mul_add_three (n : ℕ) :
    psiFiveCoreAnalog (4 * n + 3) = 2 * psiFiveCoreAnalog (2 * n) :=
  FiveCoreAnalogsComplete.psiFiveCoreAnalog_four_mul_add_three_aux n

/-- **A recurrence for the ψ-analog of the 5-core partition function along powers of 5.** Let
$\bar b_5(n)$ be the coefficient of $q^n$ in $\psi^5(-q^5)/\psi(-q)$, where
$\psi(q) = \sum_{n \ge 0} q^{n(n+1)/2}$. For every integer $k \ge 2$ and every natural number
$n$, $\bar b_5(5^k(n+3) - 3) = \frac{5^k - 1}{4} \bar b_5(5n+12) - \frac{5^k - 5}{4} \bar b_5(n)$;
both quotients are integers.

Source: Subhajit Bandyopadhyay and Nayandeep Deka Baruah, *Arithmetic Identities for Some
Analogs of the 5-Core Partition Function*, Journal of Integer Sequences 27 (2024),
Article 24.4.5, Theorem 4 (`jis-2024-24.4.5-thm-4`). -/
public theorem psiFiveCoreAnalog_five_pow_mul {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    psiFiveCoreAnalog (5 ^ k * (n + 3) - 3) =
      ((5 ^ k - 1) / 4 : ℤ) * psiFiveCoreAnalog (5 * n + 12) -
        ((5 ^ k - 5) / 4 : ℤ) * psiFiveCoreAnalog n := by
  induction k, hk using Nat.le_induction generalizing n with
  | base =>
    have h := FiveCoreAnalogsComplete.psi_base_recurrence n
    rw [show 5 * (n + 3) - 3 = 5 * n + 12 by omega] at h
    simpa using h
  | succ k hk ih =>
    obtain ⟨m, hm⟩ : (4 : ℤ) ∣ 5 ^ k - 1 := sub_one_dvd_pow_sub_one (5 : ℤ) k
    have hstep := ih (5 * n + 12)
    have harg1 : 5 ^ k * (5 * n + 12 + 3) - 3 = 5 ^ (k + 1) * (n + 3) - 3 := by
      rw [pow_succ]; ring_nf
    have harg2 : 5 * (5 * n + 12) + 12 = 25 * (n + 3) - 3 := by omega
    rw [harg1, harg2, FiveCoreAnalogsComplete.psi_base_recurrence n,
      show 5 * (n + 3) - 3 = 5 * n + 12 by omega] at hstep
    rw [hstep, pow_succ,
      show ((5 : ℤ) ^ k - 1) / 4 = m by omega,
      show ((5 : ℤ) ^ k - 5) / 4 = m - 1 by omega,
      show ((5 : ℤ) ^ k * 5 - 1) / 4 = 5 * m + 1 by omega,
      show ((5 : ℤ) ^ k * 5 - 5) / 4 = 5 * m by omega]
    ring

end

namespace FiveCoreAnalogsComplete

private lemma X_mul_psiFiveCoreAnalog_eq :
    X * mk psiFiveCoreAnalog =
      expand 2 (by norm_num) (mk fiveCoreCount) -
        rescale (-1) Ψ * expand 5 (by norm_num) (rescale (-1) Ψ) ^ 3 := by
  have hne : rescale (-1) Ψ * 𝔣 2 ≠ 0 :=
    mul_ne_zero (rescale_neg_ne_zero (constantCoeff_ramanujanThetaPow 1 3))
      (qEulerProduct_ne_zero 2)
  apply mul_right_cancel₀ hne
  have h2 : expand 2 (by norm_num) (mk fiveCoreCount) * 𝔣 2 = 𝔣 10 ^ 5 := by
    have := congrArg (expand 2 (by norm_num)) mk_fiveCoreCount_mul_f1
    simpa only [map_mul, map_pow, expand_qEulerProduct 2 1 (by decide) (by decide),
      expand_qEulerProduct 2 5 (by decide) (by decide), Nat.reduceMul] using this
  have hL : X * mk psiFiveCoreAnalog * (rescale (-1) Ψ * 𝔣 2) =
      X * expand 5 (by norm_num) (rescale (-1) Ψ) ^ 5 * 𝔣 2 := by
    linear_combination X * 𝔣 2 * mk_psiFiveCoreAnalog_mul
  have hR : (expand 2 (by norm_num) (mk fiveCoreCount) -
      rescale (-1) Ψ * expand 5 (by norm_num) (rescale (-1) Ψ) ^ 3) *
      (rescale (-1) Ψ * 𝔣 2) =
      𝔣 10 ^ 5 * rescale (-1) Ψ -
        rescale (-1) Ψ ^ 2 * expand 5 (by norm_num) (rescale (-1) Ψ) ^ 3 * 𝔣 2 := by
    linear_combination rescale (-1) Ψ * h2
  rw [hL, hR]
  have f (k : ℕ) (hk : k ≠ 0 := by decide) := represents_euler k hk
  have hX : Represents X (fun q ↦ q) := represents_X
  have hΨ : Represents Ψ (fun q ↦ ramanujanThetaRaw q (q ^ 3)) := by
    simpa only [PNat.val_ofNat, pow_one] using represents_ramanujanThetaPow 1 3
  have hΨneg := represents_rescale_neg hΨ
  have hΨneg5 := represents_expand 5 (by norm_num) hΨneg
  refine ((hX.mul (hΨneg5.pow 5)).mul (f 2)).eq_of_eval
    (represents_sub (((f 10).pow 5).mul hΨneg)
      (((hΨneg.pow 2).mul (hΨneg5.pow 3)).mul (f 2))) fun q hq h ↦ ?_
  have hq5 := norm_pow_lt h (by decide : (5 : ℕ) ≠ 0)
  have hpsineg {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < 1) :
      ramanujanThetaRaw (-w) ((-w) ^ 3) = E w 1 * E w 4 / E w 2 := by
    rw [psi_eval (neg_ne_zero.mpr hw0) (by simpa using hw : ‖-w‖ < 1), euler_neg hw,
      show E (-w) 2 = E w 2 by simp [E]]
    field_simp [E_ne hw 1, E_ne hw 2, E_ne hw 4]
  rw [hpsineg hq h,
    show ramanujanThetaRaw (-(q ^ 5)) ((-(q ^ 5)) ^ 3) = E q 5 * E q 20 / E q 10 by
      simpa [E_pow] using hpsineg (pow_ne_zero 5 hq) hq5]
  change q * (E q 5 * E q 20 / E q 10) ^ 5 * E q 2 =
    E q 10 ^ 5 * (E q 1 * E q 4 / E q 2) -
      (E q 1 * E q 4 / E q 2) ^ 2 * (E q 5 * E q 20 / E q 10) ^ 3 * E q 2
  have hl := level_five (neg_ne_zero.mpr hq) (by simpa using h : ‖-q‖ < 1)
  have hd := dual_level_five (neg_ne_zero.mpr hq) (by simpa using h : ‖-q‖ < 1)
  have he1 : E (-q) 1 = E q 2 ^ 3 / (E q 1 * E q 4) := euler_neg h
  have he2 : E (-q) 2 = E q 2 := by simp [E]
  have he5 : E (-q) 5 = E q 10 ^ 3 / (E q 5 * E q 20) := by
    have h5 : (-q) ^ 5 = -(q ^ 5) := by ring
    simpa [E, h5, ← pow_mul] using euler_neg hq5
  have he10 : E (-q) 10 = E q 10 := by
    have h10 : (-q) ^ 10 = q ^ 10 := by ring
    simp [E, h10]
  rw [he1, he2, he5, he10] at hl hd
  have e1 := E_ne h 1; have e2 := E_ne h 2; have e4 := E_ne h 4
  have e5 := E_ne h 5; have e10 := E_ne h 10; have e20 := E_ne h 20
  field_simp at hl hd ⊢
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 e1) (pow_ne_zero 3 e4))
  linear_combination E q 5 ^ 3 * E q 20 ^ 3 * hd - hl

private lemma psiFiveCoreAnalog_ten_mul_add_one (n : ℕ) :
    psiFiveCoreAnalog (10 * n + 1) = fiveCoreCount (5 * n + 1) := by
  have hc := congrArg (coeff (10 * n + 2)) X_mul_psiFiveCoreAnalog_eq
  rw [coeff_succ_X_mul, coeff_mk, map_sub, show 10 * n + 2 = 2 * (5 * n + 1) by omega,
    coeff_expand_mul, coeff_mk, ← map_pow,
    coeff_mul_expand_five_eq_zero (r := 2) (fun k hk ↦ by
      rw [coeff_rescale, coeff_psi_zero_mod_five k (.inl hk), mul_zero]) (by omega),
    sub_zero] at hc
  exact hc

private lemma psiFiveCoreAnalog_ten_mul_add_three (n : ℕ) :
    psiFiveCoreAnalog (10 * n + 3) = fiveCoreCount (5 * n + 2) := by
  have hc := congrArg (coeff (10 * n + 4)) X_mul_psiFiveCoreAnalog_eq
  rw [coeff_succ_X_mul, coeff_mk, map_sub, show 10 * n + 4 = 2 * (5 * n + 2) by omega,
    coeff_expand_mul, coeff_mk, ← map_pow,
    coeff_mul_expand_five_eq_zero (r := 4) (fun k hk ↦ by
      rw [coeff_rescale, coeff_psi_zero_mod_five k (.inr hk), mul_zero]) (by omega),
    sub_zero] at hc
  exact hc

private lemma psiFiveCoreAnalog_ten_mul_add_six (n : ℕ) :
    psiFiveCoreAnalog (10 * n + 6) = 0 := by
  have hc := congrArg (coeff (10 * n + 7)) X_mul_psiFiveCoreAnalog_eq
  rw [coeff_succ_X_mul, coeff_mk, map_sub,
    coeff_expand_of_not_dvd _ _ _ (by omega), ← map_pow,
    coeff_mul_expand_five_eq_zero (r := 2) (fun k hk ↦ by
      rw [coeff_rescale, coeff_psi_zero_mod_five k (.inl hk), mul_zero]) (by omega),
    sub_zero] at hc
  exact hc

private lemma psiFiveCoreAnalog_ten_mul_add_eight (n : ℕ) :
    psiFiveCoreAnalog (10 * n + 8) = 0 := by
  have hc := congrArg (coeff (10 * n + 9)) X_mul_psiFiveCoreAnalog_eq
  rw [coeff_succ_X_mul, coeff_mk, map_sub,
    coeff_expand_of_not_dvd _ _ _ (by omega), ← map_pow,
    coeff_mul_expand_five_eq_zero (r := 4) (fun k hk ↦ by
      rw [coeff_rescale, coeff_psi_zero_mod_five k (.inr hk), mul_zero]) (by omega),
    sub_zero] at hc
  exact hc

private lemma psiFiveCoreAnalog_ten_mul_add_two_coeff (n : ℕ) :
    psiFiveCoreAnalog (10 * n + 2) =
      coeff (2 * n) (expand 5 (by norm_num) (rescale (-1) Ψ) * rescale (-1) Ψ ^ 3) := by
  have hc := congrArg (coeff (10 * n + 3)) X_mul_psiFiveCoreAnalog_eq
  rw [coeff_succ_X_mul, coeff_mk, map_sub,
    coeff_expand_of_not_dvd _ _ _ (by omega), zero_sub] at hc
  have h5 := congrArg (rescale (-1 : ℤ)) theta_five_dissections.2
  simp only [map_add, map_mul, map_pow, rescale_X, map_neg, map_one,
    rescale_neg_expand_odd 25 (by decide) (by decide)] at h5
  rw [show rescale (-1) Ψ * expand 5 (by norm_num) (rescale (-1) Ψ) ^ 3 =
      (rescale (-1) (ramanujanThetaPow 10 15) + -1 * X * rescale (-1) (ramanujanThetaPow 5 20) +
        (-1 * X) ^ 3 * expand 25 (by norm_num) (rescale (-1) Ψ)) *
      expand 5 (by norm_num) (rescale (-1) Ψ) ^ 3 by congr 1,
    add_mul, add_mul, map_add, map_add] at hc
  have h1 : coeff (10 * n + 3) (rescale (-1) (ramanujanThetaPow 10 15) *
      expand 5 (by norm_num) (rescale (-1) Ψ) ^ 3) = 0 := by
    rw [← map_pow]
    exact coeff_mul_expand_five_eq_zero (r := 3) (fun k hk ↦ by
      rw [coeff_rescale,
        coeff_ramanujanThetaPow_zero_of_not_dvd (d := 5) (by decide) (by decide) (by omega),
        mul_zero]) (by omega)
  have h2 : coeff (10 * n + 3) (-1 * X * rescale (-1) (ramanujanThetaPow 5 20) *
      expand 5 (by norm_num) (rescale (-1) Ψ) ^ 3) = 0 := by
    rw [← map_pow]
    exact coeff_mul_expand_five_eq_zero (r := 3) (fun k hk ↦ by
      cases k with
      | zero => omega
      | succ k =>
        rw [show -1 * X * rescale (-1) (ramanujanThetaPow 5 20) =
            -(X * rescale (-1) (ramanujanThetaPow 5 20)) by ring,
          map_neg, coeff_succ_X_mul, coeff_rescale,
          coeff_ramanujanThetaPow_zero_of_not_dvd (d := 5) (by decide) (by decide) (by omega),
          mul_zero, neg_zero]) (by omega)
  have h3 : coeff (10 * n + 3) ((-1 * X) ^ 3 * expand 25 (by norm_num) (rescale (-1) Ψ) *
      expand 5 (by norm_num) (rescale (-1) Ψ) ^ 3) =
      -coeff (2 * n) (expand 5 (by norm_num) (rescale (-1) Ψ) * rescale (-1) Ψ ^ 3) := by
    rw [show (-1 * X) ^ 3 * expand 25 (by norm_num) (rescale (-1) Ψ) *
        expand 5 (by norm_num) (rescale (-1) Ψ) ^ 3 =
        -(X ^ 3 * expand 5 (by norm_num)
          (expand 5 (by norm_num) (rescale (-1) Ψ) * rescale (-1) Ψ ^ 3)) by
          simp only [map_mul, map_pow, expand_expand, Nat.reduceMul]; ring,
      map_neg, coeff_X_pow_mul']
    simp only [show 3 ≤ 10 * n + 3 by omega, ↓reduceIte,
      show 10 * n + 3 - 3 = 5 * (2 * n) by omega, coeff_expand_mul]
  rw [h1, h2, h3] at hc
  omega

private lemma psi_cube_alg {X Y : ℂ}
    (hX0 : X ≠ 0) (hY0 : Y ≠ 0) (h1X : 1 + 4 * X ≠ 0) (h1Y : 1 + 4 * Y ≠ 0)
    (hXY : X ^ 2 = Y + 4 * Y ^ 2 + 6 * X * Y + 20 * X * Y ^ 2) :
    let Xm := (2 * Y + 4 * Y ^ 2 - X) / (1 + 4 * X)
    (1 + 4 * X) ^ 2 / X ^ 2 - X ^ 2 * (1 + 4 * Y) ^ 2 / (Y ^ 2 * (1 + 4 * X) ^ 2) +
        2 * ((1 + 4 * X) / X + X * (1 + 4 * Y) / (Y * (1 + 4 * X))) =
      4 * (((1 + 5 * X) / (1 + 4 * X)) ^ 2 * ((1 + 4 * X) / X) +
        ((1 + 5 * Xm) / (1 + 4 * Xm)) ^ 2 * (X * (1 + 4 * Y) / (Y * (1 + 4 * X)))) := by
  intro Xm
  have h1Xm : 1 + 4 * Xm = (1 + 4 * Y) ^ 2 / (1 + 4 * X) := by
    dsimp [Xm]; field_simp; ring
  have h1Xm0 : 1 + 4 * Xm ≠ 0 := by
    rw [h1Xm]; exact div_ne_zero (pow_ne_zero 2 h1Y) h1X
  rw [h1Xm]
  dsimp [Xm]
  field_simp
  grobner

private lemma phi_fiveCore_psi_cube_id :
    mk phiFiveCoreAnalog - rescale (-1) (mk phiFiveCoreAnalog) +
        2 * X * (mk fiveCoreCount + rescale (-1) (mk fiveCoreCount)) =
      4 * X * (expand 5 (by norm_num) (rescale (-1) Ψ) * rescale (-1) Ψ ^ 3 +
        expand 5 (by norm_num) Ψ * Ψ ^ 3) := by
  have hne : rescale (-1) Φ * Φ * 𝔣 1 * rescale (-1) (𝔣 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero
      (rescale_neg_ne_zero (constantCoeff_ramanujanThetaPow 1 1))
      (by intro h; have := congrArg constantCoeff h; rw [constantCoeff_ramanujanThetaPow] at this
          norm_num at this))
      (qEulerProduct_ne_zero 1))
      (rescale_neg_ne_zero (constantCoeff_qEulerProduct (by decide)))
  apply mul_right_cancel₀ hne
  have ha_neg : rescale (-1) (mk phiFiveCoreAnalog) * Φ = expand 5 (by norm_num) Φ ^ 5 := by
    have := congrArg (rescale (-1 : ℤ)) mk_phiFiveCoreAnalog_mul
    simpa only [map_mul, map_pow, rescale_neg_expand_odd 5 (by decide) (by decide),
      rescale_neg_rescale_neg] using this
  have hc_neg : rescale (-1) (mk fiveCoreCount) * rescale (-1) (𝔣 1) =
      expand 5 (by norm_num) (rescale (-1) (𝔣 1)) ^ 5 := by
    have := congrArg (rescale (-1 : ℤ)) mk_fiveCoreCount_mul_f1
    rw [map_mul, map_pow, qEulerProduct_eq_expand 5 (by decide), ← qEulerProduct_one,
      rescale_neg_expand_odd 5 (by decide) (by decide)] at this
    exact this
  have hL : (mk phiFiveCoreAnalog - rescale (-1) (mk phiFiveCoreAnalog) +
      2 * X * (mk fiveCoreCount + rescale (-1) (mk fiveCoreCount))) *
      (rescale (-1) Φ * Φ * 𝔣 1 * rescale (-1) (𝔣 1)) =
      (expand 5 (by norm_num) (rescale (-1) Φ) ^ 5 * Φ -
        expand 5 (by norm_num) Φ ^ 5 * rescale (-1) Φ) * 𝔣 1 * rescale (-1) (𝔣 1) +
      2 * X * (𝔣 5 ^ 5 * rescale (-1) (𝔣 1) +
        expand 5 (by norm_num) (rescale (-1) (𝔣 1)) ^ 5 * 𝔣 1) *
        rescale (-1) Φ * Φ := by
    linear_combination Φ * 𝔣 1 * rescale (-1) (𝔣 1) * mk_phiFiveCoreAnalog_mul -
      rescale (-1) Φ * 𝔣 1 * rescale (-1) (𝔣 1) * ha_neg +
      2 * X * rescale (-1) Φ * Φ * rescale (-1) (𝔣 1) * mk_fiveCoreCount_mul_f1 +
      2 * X * rescale (-1) Φ * Φ * 𝔣 1 * hc_neg
  rw [hL]
  have f (k : ℕ) (hk : k ≠ 0 := by decide) := represents_euler k hk
  have h2 : Represents 2 (fun _ ↦ 2) := by simpa using represents_const 2
  have h4 : Represents 4 (fun _ ↦ 4) := by simpa using represents_const 4
  have hX : Represents X (fun q ↦ q) := represents_X
  have hΦ : Represents Φ (fun q ↦ ramanujanThetaRaw q q) := by
    simpa only [PNat.val_ofNat, pow_one] using represents_ramanujanThetaPow 1 1
  have hΨ : Represents Ψ (fun q ↦ ramanujanThetaRaw q (q ^ 3)) := by
    simpa only [PNat.val_ofNat, pow_one] using represents_ramanujanThetaPow 1 3
  have hΦneg := represents_rescale_neg hΦ
  have hΦ5 := represents_expand 5 (by norm_num) hΦ
  have hΦneg5 := represents_expand 5 (by norm_num) hΦneg
  have hΨneg := represents_rescale_neg hΨ
  have hΨ5 := represents_expand 5 (by norm_num) hΨ
  have hΨneg5 := represents_expand 5 (by norm_num) hΨneg
  have hf1neg : Represents (rescale (-1) (𝔣 1)) (fun q ↦ E (-q) 1) :=
    represents_rescale_neg (f 1)
  have hf1neg5 := represents_expand 5 (by norm_num) hf1neg
  refine (((represents_sub ((hΦneg5.pow 5).mul hΦ) ((hΦ5.pow 5).mul hΦneg)).mul (f 1)).mul
      hf1neg |>.add
      ((((((h2.mul hX).mul ((((f 5).pow 5).mul hf1neg).add ((hf1neg5.pow 5).mul (f 1)))).mul
        hΦneg).mul hΦ)))).eq_of_eval
    ((((h4.mul hX).mul ((hΨneg5.mul (hΨneg.pow 3)).add (hΨ5.mul (hΨ.pow 3)))).mul
      (((hΦneg.mul hΦ).mul (f 1)).mul hf1neg))) fun q hq h ↦ ?_
  have hq2 := norm_pow_lt h two_ne_zero
  have hq5 := norm_pow_lt h (by decide : (5 : ℕ) ≠ 0)
  have he1 : E (-q) 1 = E q 2 ^ 3 / (E q 1 * E q 4) := euler_neg h
  have he5 : E (-(q ^ 5)) 1 = E q 10 ^ 3 / (E q 5 * E q 20) := by
    simpa [E, ← pow_mul] using euler_neg hq5
  have hphineg {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < 1) :
      ramanujanThetaRaw (-w) (-w) = E w 1 ^ 2 / E w 2 := by
    rw [phi_eval (neg_ne_zero.mpr hw0) (by simpa using hw : ‖-w‖ < 1), euler_neg hw,
      show E (-w) 2 = E w 2 by simp [E],
      show E (-w) 4 = E w 4 by simp [E, show (-w) ^ 4 = w ^ 4 by ring]]
    field_simp [E_ne hw 1, E_ne hw 2, E_ne hw 4]
  have hpsineg {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < 1) :
      ramanujanThetaRaw (-w) ((-w) ^ 3) = E w 1 * E w 4 / E w 2 := by
    rw [psi_eval (neg_ne_zero.mpr hw0) (by simpa using hw : ‖-w‖ < 1), euler_neg hw,
      show E (-w) 2 = E w 2 by simp [E]]
    field_simp [E_ne hw 1, E_ne hw 2, E_ne hw 4]
  rw [phi_eval hq h, hphineg hq h, psi_eval hq h, hpsineg hq h, he1, he5,
    show ramanujanThetaRaw (q ^ 5) (q ^ 5) = E q 10 ^ 5 / (E q 5 ^ 2 * E q 20 ^ 2) by
      simpa [E_pow] using phi_eval (pow_ne_zero 5 hq) hq5,
    show ramanujanThetaRaw (-(q ^ 5)) (-(q ^ 5)) = E q 5 ^ 2 / E q 10 by
      simpa [E_pow] using hphineg (pow_ne_zero 5 hq) hq5,
    show ramanujanThetaRaw (q ^ 5) ((q ^ 5) ^ 3) = E q 10 ^ 2 / E q 5 by
      simpa [E_pow] using psi_eval (pow_ne_zero 5 hq) hq5,
    show ramanujanThetaRaw (-(q ^ 5)) ((-(q ^ 5)) ^ 3) = E q 5 * E q 20 / E q 10 by
      simpa [E_pow] using hpsineg (pow_ne_zero 5 hq) hq5]
  have e1 := E_ne h 1; have e2 := E_ne h 2; have e4 := E_ne h 4
  have e5 := E_ne h 5; have e10 := E_ne h 10; have e20 := E_ne h 20
  have hL1 := level_five hq h
  have hD1 := dual_level_five hq h
  have hL2 := level_five (pow_ne_zero 2 hq) hq2
  simp only [E_pow, Nat.reduceMul] at hL2
  have hm := level_five_neg hq h
  let X := q * E q 2 * E q 10 ^ 3 / (E q 1 ^ 3 * E q 5)
  let Y := q ^ 2 * E q 4 * E q 20 ^ 3 / (E q 2 ^ 3 * E q 10)
  have hX0 : X ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hq e2) (pow_ne_zero 3 e10))
    (mul_ne_zero (pow_ne_zero 3 e1) e5)
  have hY0 : Y ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq) e4) (pow_ne_zero 3 e20))
    (mul_ne_zero (pow_ne_zero 3 e2) e10)
  have hX_eq : E q 2 ^ 2 * E q 5 ^ 4 / (E q 1 ^ 4 * E q 10 ^ 2) = 1 + 4 * X := by
    dsimp [X]; field_simp; linear_combination hL1
  have hX5_eq : E q 2 ^ 5 * E q 5 / (E q 1 ^ 5 * E q 10) = 1 + 5 * X := by
    dsimp [X]; field_simp; linear_combination hD1
  have hY_eq : E q 4 ^ 2 * E q 10 ^ 4 / (E q 2 ^ 4 * E q 20 ^ 2) = 1 + 4 * Y := by
    dsimp [Y]; field_simp; linear_combination hL2
  have h1X : 1 + 4 * X ≠ 0 := by
    rw [← hX_eq]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 e2) (pow_ne_zero 4 e5))
      (mul_ne_zero (pow_ne_zero 4 e1) (pow_ne_zero 2 e10))
  have h1Y : 1 + 4 * Y ≠ 0 := by
    rw [← hY_eq]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 e4) (pow_ne_zero 4 e10))
      (mul_ne_zero (pow_ne_zero 4 e2) (pow_ne_zero 2 e20))
  have hXY : X ^ 2 = Y + 4 * Y ^ 2 + 6 * X * Y + 20 * X * Y ^ 2 := by
    have hL : (1 + 4 * X) / (1 + 4 * Y) ^ 2 - 1 = 4 * (1 + 4 * X) * Y / (X * (1 + 4 * Y)) := by
      rw [← hX_eq, ← hY_eq]; dsimp [X, Y]; field_simp; linear_combination hm
    field_simp at hL
    linear_combination (1 / 4 : ℂ) * hL
  let Xm := (2 * Y + 4 * Y ^ 2 - X) / (1 + 4 * X)
  have h1Xm : 1 + 4 * Xm = (1 + 4 * Y) ^ 2 / (1 + 4 * X) := by
    dsimp [Xm]; field_simp; ring
  have h1Xm0 : 1 + 4 * Xm ≠ 0 := by
    rw [h1Xm]; exact div_ne_zero (pow_ne_zero 2 h1Y) h1X
  have hXm_eq : -q * E q 2 * E q 10 ^ 3 /
      ((E q 2 ^ 3 / (E q 1 * E q 4)) ^ 3 * (E q 10 ^ 3 / (E q 5 * E q 20))) = Xm := by
    have h4Xm : 1 + 4 * (-q * E q 2 * E q 10 ^ 3 /
        ((E q 2 ^ 3 / (E q 1 * E q 4)) ^ 3 * (E q 10 ^ 3 / (E q 5 * E q 20)))) =
        (1 + 4 * Y) ^ 2 / (1 + 4 * X) := by
      rw [← hX_eq, ← hY_eq]
      field_simp
      linear_combination hm
    linear_combination (1 / 4 : ℂ) * (h4Xm - h1Xm)
  have hD1m := dual_level_five (neg_ne_zero.mpr hq) (by simpa using h : ‖-q‖ < 1)
  rw [he1, show E (-q) 2 = E q 2 by simp [E],
    show E (-q) 5 = E q 10 ^ 3 / (E q 5 * E q 20) by
      have h5' : (-q) ^ 5 = -(q ^ 5) := by ring
      simpa [E, h5', ← pow_mul] using euler_neg hq5,
    show E (-q) 10 = E q 10 by
      have h10' : (-q) ^ 10 = q ^ 10 := by ring
      simp [E, h10']] at hD1m
  have hXm5_eq : E q 2 ^ 5 * (E q 10 ^ 3 / (E q 5 * E q 20)) /
      ((E q 2 ^ 3 / (E q 1 * E q 4)) ^ 5 * E q 10) = 1 + 5 * Xm := by
    rw [← hXm_eq]
    field_simp at hD1m ⊢
    linear_combination hD1m
  let B := E q 10 ^ 5 / E q 2
  let cp := E q 5 ^ 5 / E q 1
  let cm := (E q 10 ^ 3 / (E q 5 * E q 20)) ^ 5 / (E q 2 ^ 3 / (E q 1 * E q 4))
  have hcp : cp / (q * B) = (1 + 4 * X) / X := by
    rw [← hX_eq]; dsimp [cp, B, X]; field_simp
  have hcm : cm / (q * B) = X * (1 + 4 * Y) / (Y * (1 + 4 * X)) := by
    rw [← hX_eq, ← hY_eq]; dsimp [cm, B, X, Y]; field_simp
  have hp1 : (E q 10 ^ 2 / E q 5) * (E q 2 ^ 2 / E q 1) ^ 3 / cp =
      ((1 + 5 * X) / (1 + 4 * X)) ^ 2 := by
    rw [← hX_eq, ← hX5_eq]; dsimp [cp]; field_simp
  have hp2 : (E q 5 * E q 20 / E q 10) * (E q 1 * E q 4 / E q 2) ^ 3 / cm =
      ((1 + 5 * Xm) / (1 + 4 * Xm)) ^ 2 := by
    rw [← hXm5_eq, h1Xm, ← hX_eq, ← hY_eq]; dsimp [cm]; field_simp
  have halg : (1 + 4 * X) ^ 2 / X ^ 2 - X ^ 2 * (1 + 4 * Y) ^ 2 / (Y ^ 2 * (1 + 4 * X) ^ 2) +
      2 * ((1 + 4 * X) / X + X * (1 + 4 * Y) / (Y * (1 + 4 * X))) =
      4 * (((1 + 5 * X) / (1 + 4 * X)) ^ 2 * ((1 + 4 * X) / X) +
        ((1 + 5 * Xm) / (1 + 4 * Xm)) ^ 2 * (X * (1 + 4 * Y) / (Y * (1 + 4 * X)))) :=
    psi_cube_alg hX0 hY0 h1X h1Y hXY
  -- Now multiply halg by q^2 * B * (E q 1^2/E q 2) * (E q 2^5/(E q 1^2 E q 4^2)) * E q 1 * E(-q) 1
  have hB0 : B ≠ 0 := div_ne_zero (pow_ne_zero 5 e10) e2
  have hcp0 : cp ≠ 0 := div_ne_zero (pow_ne_zero 5 e5) e1
  have hcm0 : cm ≠ 0 := div_ne_zero (pow_ne_zero 5 (div_ne_zero (pow_ne_zero 3 e10)
    (mul_ne_zero e5 e20))) (div_ne_zero (pow_ne_zero 3 e2) (mul_ne_zero e1 e4))
  have ha1 : (E q 5 ^ 2 / E q 10) ^ 5 / (E q 1 ^ 2 / E q 2) =
      q ^ 2 * B * ((1 + 4 * X) ^ 2 / X ^ 2) := by
    have : (E q 5 ^ 2 / E q 10) ^ 5 / (E q 1 ^ 2 / E q 2) = cp ^ 2 / B := by
      dsimp [cp, B]; field_simp
    rw [this, show cp = q * B * ((1 + 4 * X) / X) by rw [← hcp]; field_simp]
    field_simp
  have ha2 : (E q 10 ^ 5 / (E q 5 ^ 2 * E q 20 ^ 2)) ^ 5 / (E q 2 ^ 5 / (E q 1 ^ 2 * E q 4 ^ 2)) =
      q ^ 2 * B * (X ^ 2 * (1 + 4 * Y) ^ 2 / (Y ^ 2 * (1 + 4 * X) ^ 2)) := by
    have : (E q 10 ^ 5 / (E q 5 ^ 2 * E q 20 ^ 2)) ^ 5 / (E q 2 ^ 5 / (E q 1 ^ 2 * E q 4 ^ 2)) =
        cm ^ 2 / B := by dsimp [cm, B]; field_simp
    rw [this, show cm = q * B * (X * (1 + 4 * Y) / (Y * (1 + 4 * X))) by rw [← hcm]; field_simp]
    field_simp
  have hc1' : cp = q * B * ((1 + 4 * X) / X) := by rw [← hcp]; field_simp
  have hc2' : cm = q * B * (X * (1 + 4 * Y) / (Y * (1 + 4 * X))) := by rw [← hcm]; field_simp
  have hψ1 : (E q 10 ^ 2 / E q 5) * (E q 2 ^ 2 / E q 1) ^ 3 =
      q * B * (((1 + 5 * X) / (1 + 4 * X)) ^ 2 * ((1 + 4 * X) / X)) := by
    have : (E q 10 ^ 2 / E q 5) * (E q 2 ^ 2 / E q 1) ^ 3 =
        ((1 + 5 * X) / (1 + 4 * X)) ^ 2 * cp := by rw [← hp1]; field_simp
    rw [this, hc1']; ring
  have hψ2 : (E q 5 * E q 20 / E q 10) * (E q 1 * E q 4 / E q 2) ^ 3 =
      q * B * (((1 + 5 * Xm) / (1 + 4 * Xm)) ^ 2 * (X * (1 + 4 * Y) / (Y * (1 + 4 * X)))) := by
    have : (E q 5 * E q 20 / E q 10) * (E q 1 * E q 4 / E q 2) ^ 3 =
        ((1 + 5 * Xm) / (1 + 4 * Xm)) ^ 2 * cm := by rw [← hp2]; field_simp
    rw [this, hc2']; ring
  have hscaled : (E q 5 ^ 2 / E q 10) ^ 5 / (E q 1 ^ 2 / E q 2) -
      (E q 10 ^ 5 / (E q 5 ^ 2 * E q 20 ^ 2)) ^ 5 / (E q 2 ^ 5 / (E q 1 ^ 2 * E q 4 ^ 2)) +
      2 * q * (cp + cm) =
      4 * q * ((E q 5 * E q 20 / E q 10) * (E q 1 * E q 4 / E q 2) ^ 3 +
        (E q 10 ^ 2 / E q 5) * (E q 2 ^ 2 / E q 1) ^ 3) := by
    rw [ha1, ha2, hc1', hc2', hψ1, hψ2]
    linear_combination q ^ 2 * B * halg
  dsimp [cp, cm] at hscaled
  change ((E q 5 ^ 2 / E q 10) ^ 5 * (E q 2 ^ 5 / (E q 1 ^ 2 * E q 4 ^ 2)) -
      (E q 10 ^ 5 / (E q 5 ^ 2 * E q 20 ^ 2)) ^ 5 * (E q 1 ^ 2 / E q 2)) *
      E q 1 * (E q 2 ^ 3 / (E q 1 * E q 4)) +
    2 * q * (E q 5 ^ 5 * (E q 2 ^ 3 / (E q 1 * E q 4)) +
      (E q 10 ^ 3 / (E q 5 * E q 20)) ^ 5 * E q 1) *
      (E q 1 ^ 2 / E q 2) * (E q 2 ^ 5 / (E q 1 ^ 2 * E q 4 ^ 2)) =
    4 * q * ((E q 5 * E q 20 / E q 10) * (E q 1 * E q 4 / E q 2) ^ 3 +
      (E q 10 ^ 2 / E q 5) * (E q 2 ^ 2 / E q 1) ^ 3) *
      ((E q 1 ^ 2 / E q 2) * (E q 2 ^ 5 / (E q 1 ^ 2 * E q 4 ^ 2)) *
        E q 1 * (E q 2 ^ 3 / (E q 1 * E q 4)))
  linear_combination (norm := (field_simp; ring))
    ((E q 1 ^ 2 / E q 2) * (E q 2 ^ 5 / (E q 1 ^ 2 * E q 4 ^ 2)) *
      E q 1 * (E q 2 ^ 3 / (E q 1 * E q 4))) * hscaled

private lemma psiFiveCoreAnalog_ten_mul_add_two (n : ℕ) :
    4 * psiFiveCoreAnalog (10 * n + 2) =
      phiFiveCoreAnalog (2 * n + 1) + 2 * fiveCoreCount (2 * n) := by
  have hc := congrArg (coeff (2 * n + 1)) phi_fiveCore_psi_cube_id
  simp only [map_add, map_sub, coeff_mk, coeff_rescale,
    show (-1 : ℤ) ^ (2 * n + 1) = -1 by rw [pow_succ, pow_mul]; norm_num,
    neg_one_mul, sub_neg_eq_add] at hc
  rw [mul_assoc 2 X, mul_assoc 4 X, coeff_ofNat_mul, coeff_ofNat_mul,
    coeff_succ_X_mul, coeff_succ_X_mul, map_add, map_add, coeff_mk, coeff_rescale, coeff_mk,
    show (-1 : ℤ) ^ (2 * n) = 1 by rw [pow_mul]; norm_num, one_mul] at hc
  have hsym : coeff (2 * n) (expand 5 (by norm_num) Ψ * Ψ ^ 3) =
      coeff (2 * n) (expand 5 (by norm_num) (rescale (-1) Ψ) * rescale (-1) Ψ ^ 3) := by
    have hres : rescale (-1 : ℤ) (expand 5 (by norm_num) (rescale (-1) Ψ) * rescale (-1) Ψ ^ 3) =
        expand 5 (by norm_num) Ψ * Ψ ^ 3 := by
      simp only [map_mul, map_pow, rescale_neg_expand_odd 5 (by decide) (by decide),
        rescale_neg_rescale_neg]
    rw [← hres, coeff_rescale, show (-1 : ℤ) ^ (2 * n) = 1 by rw [pow_mul]; norm_num, one_mul]
  rw [hsym, ← psiFiveCoreAnalog_ten_mul_add_two_coeff n] at hc
  omega

end FiveCoreAnalogsComplete

@[expose] public section

/-- **Identities relating the ψ-analog to the 5-core counts and the φ-analog.** Let
$f_k = \prod_{m \ge 1} (1 - q^{km})$, $\varphi(q) = \sum_{n \in \mathbb{Z}} q^{n^2}$ and
$\psi(q) = \sum_{n \ge 0} q^{n(n+1)/2}$, and let $c_5(n)$, $\bar a_5(n)$ and $\bar b_5(n)$ be the
coefficients of $q^n$ in $f_5^5/f_1$, $\varphi^5(-q^5)/\varphi(-q)$ and $\psi^5(-q^5)/\psi(-q)$.
Then for every natural number $n$:
$\bar b_5(4n+1) = c_5(n) - 2 \bar b_5(2n-1)$, where the last term is read as $0$ for $n = 0$;
$2 \bar b_5(10n) = c_5(10n+2)$; $\bar b_5(10n+1) = c_5(5n+1)$;
$4 \bar b_5(10n+2) = \bar a_5(2n+1) + 2 c_5(2n)$; $\bar b_5(10n+3) = c_5(5n+2)$;
$2 \bar b_5(10n+4) = c_5(10n+6)$; $\bar b_5(10n+6) = \bar b_5(10n+8) = 0$;
$\bar b_5(20n+5) = -c_5(5n+1)$; $2 \bar b_5(20n+7) = \bar a_5(2n+1) + 2 c_5(2n)$;
$\bar b_5(20n+9) = -c_5(5n+2)$; and $\bar b_5(20n+15) = \bar b_5(20n+19) = 0$.

Source: Subhajit Bandyopadhyay and Nayandeep Deka Baruah, *Arithmetic Identities for Some
Analogs of the 5-Core Partition Function*, Journal of Integer Sequences 27 (2024),
Article 24.4.5, Theorem 5 (`jis-2024-24.4.5-thm-5`). -/
public theorem psiFiveCoreAnalog_identities (n : ℕ) :
    psiFiveCoreAnalog (4 * n + 1) =
        fiveCoreCount n - 2 * (if n = 0 then 0 else psiFiveCoreAnalog (2 * n - 1)) ∧
      2 * psiFiveCoreAnalog (10 * n) = fiveCoreCount (10 * n + 2) ∧
      psiFiveCoreAnalog (10 * n + 1) = fiveCoreCount (5 * n + 1) ∧
      4 * psiFiveCoreAnalog (10 * n + 2) =
        phiFiveCoreAnalog (2 * n + 1) + 2 * fiveCoreCount (2 * n) ∧
      psiFiveCoreAnalog (10 * n + 3) = fiveCoreCount (5 * n + 2) ∧
      2 * psiFiveCoreAnalog (10 * n + 4) = fiveCoreCount (10 * n + 6) ∧
      psiFiveCoreAnalog (10 * n + 6) = 0 ∧
      psiFiveCoreAnalog (10 * n + 8) = 0 ∧
      psiFiveCoreAnalog (20 * n + 5) = -fiveCoreCount (5 * n + 1) ∧
      2 * psiFiveCoreAnalog (20 * n + 7) =
        phiFiveCoreAnalog (2 * n + 1) + 2 * fiveCoreCount (2 * n) ∧
      psiFiveCoreAnalog (20 * n + 9) = -fiveCoreCount (5 * n + 2) ∧
      psiFiveCoreAnalog (20 * n + 15) = 0 ∧
      psiFiveCoreAnalog (20 * n + 19) = 0 := by
  have h41 := FiveCoreAnalogsComplete.psiFiveCoreAnalog_four_mul_add_one_aux
  have h101 := FiveCoreAnalogsComplete.psiFiveCoreAnalog_ten_mul_add_one
  have h102 := FiveCoreAnalogsComplete.psiFiveCoreAnalog_ten_mul_add_two
  have h103 := FiveCoreAnalogsComplete.psiFiveCoreAnalog_ten_mul_add_three
  have h106 := FiveCoreAnalogsComplete.psiFiveCoreAnalog_ten_mul_add_six
  have h108 := FiveCoreAnalogsComplete.psiFiveCoreAnalog_ten_mul_add_eight
  refine ⟨h41 n, ?_, h101 n, h102 n, h103 n, ?_, h106 n, h108 n, ?_, ?_, ?_, ?_, ?_⟩
  · have hd := psiFiveCoreAnalog_four_mul_add_three (5 * n)
    have h3 := h103 (2 * n)
    rw [show 4 * (5 * n) + 3 = 10 * (2 * n) + 3 by omega,
      show 2 * (5 * n) = 10 * n by omega] at hd
    rw [show 5 * (2 * n) + 2 = 10 * n + 2 by omega] at h3
    omega
  · have hd := psiFiveCoreAnalog_four_mul_add_three (5 * n + 2)
    have h1 := h101 (2 * n + 1)
    rw [show 4 * (5 * n + 2) + 3 = 10 * (2 * n + 1) + 1 by omega,
      show 2 * (5 * n + 2) = 10 * n + 4 by omega] at hd
    rw [show 5 * (2 * n + 1) + 1 = 10 * n + 6 by omega] at h1
    omega
  · have h := h41 (5 * n + 1)
    simp only [show 5 * n + 1 ≠ 0 by omega, ↓reduceIte] at h
    rw [show 4 * (5 * n + 1) + 1 = 20 * n + 5 by omega,
      show 2 * (5 * n + 1) - 1 = 10 * n + 1 by omega, h101 n] at h
    omega
  · have hd := psiFiveCoreAnalog_four_mul_add_three (5 * n + 1)
    rw [show 4 * (5 * n + 1) + 3 = 20 * n + 7 by omega,
      show 2 * (5 * n + 1) = 10 * n + 2 by omega] at hd
    have h2 := h102 n
    omega
  · have h := h41 (5 * n + 2)
    simp only [show 5 * n + 2 ≠ 0 by omega, ↓reduceIte] at h
    rw [show 4 * (5 * n + 2) + 1 = 20 * n + 9 by omega,
      show 2 * (5 * n + 2) - 1 = 10 * n + 3 by omega, h103 n] at h
    omega
  · have hd := psiFiveCoreAnalog_four_mul_add_three (5 * n + 3)
    rw [show 4 * (5 * n + 3) + 3 = 20 * n + 15 by omega,
      show 2 * (5 * n + 3) = 10 * n + 6 by omega, h106 n] at hd
    omega
  · have hd := psiFiveCoreAnalog_four_mul_add_three (5 * n + 4)
    rw [show 4 * (5 * n + 4) + 3 = 20 * n + 19 by omega,
      show 2 * (5 * n + 4) = 10 * n + 8 by omega, h108 n] at hd
    omega

/-- **The $\varphi$-analog in terms of the $\psi$-analog of the 5-core counts.** Let
$\varphi(q) = \sum_{n \in \mathbb{Z}} q^{n^2}$ and $\psi(q) = \sum_{n \in \mathbb{Z}} q^{n(2n-1)}$,
and let $\bar a_5(n)$ and $\bar b_5(n)$ be the coefficients of $q^n$ in
$\varphi(-q^5)^5 / \varphi(-q)$ and $\psi(-q^5)^5 / \psi(-q)$ respectively. For every natural
number $n$, $\bar a_5(20n+6) = 20\, \bar b_5(10n)$ and
$\bar a_5(20n+14) = 20\, \bar b_5(10n+4)$.

Source: Subhajit Bandyopadhyay and Nayandeep Deka Baruah, *Arithmetic Identities for Some
Analogs of the 5-Core Partition Function*, Journal of Integer Sequences 27 (2024),
Article 24.4.5, Corollary 7 (`jis-2024-24.4.5-cor-7`). -/
public theorem phiFiveCoreAnalog_eq_twenty_mul_psiFiveCoreAnalog (n : ℕ) :
    phiFiveCoreAnalog (20 * n + 6) = 20 * psiFiveCoreAnalog (10 * n) ∧
      phiFiveCoreAnalog (20 * n + 14) = 20 * psiFiveCoreAnalog (10 * n + 4) := by
  obtain ⟨_, _, _, _, h6, h14⟩ := phiFiveCoreAnalog_eq_fiveCoreCount n
  obtain ⟨_, h0, _, _, _, h4, _⟩ := psiFiveCoreAnalog_identities n
  omega

/-- **Congruences for the ψ-analog of the 5-core partition function.** Let
$\bar b_5(n)$ be the coefficient of $q^n$ in $\psi^5(-q^5)/\psi(-q)$, where
$\psi(q) = \sum_{n \ge 0} q^{n(n+1)/2}$. For every integer $k \ge 2$ and every natural number
$n$, $4 \bar b_5(5^k(n+3) - 3) \equiv 5 \bar b_5(n) - \bar b_5(5n+12) \pmod{5^k}$, and both
$\bar b_5(5^k(20n+18) - 3)$ and $\bar b_5(5^k(20n+22) - 3)$ are divisible by $(5^k - 1)/4$.

Source: Subhajit Bandyopadhyay and Nayandeep Deka Baruah, *Arithmetic Identities for Some
Analogs of the 5-Core Partition Function*, Journal of Integer Sequences 27 (2024),
Article 24.4.5, Corollary 8 (`jis-2024-24.4.5-cor-8`). -/
public theorem psiFiveCoreAnalog_congruences {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    4 * psiFiveCoreAnalog (5 ^ k * (n + 3) - 3) ≡
        5 * psiFiveCoreAnalog n - psiFiveCoreAnalog (5 * n + 12) [ZMOD 5 ^ k] ∧
      psiFiveCoreAnalog (5 ^ k * (20 * n + 18) - 3) ≡ 0 [ZMOD (5 ^ k - 1) / 4] ∧
      psiFiveCoreAnalog (5 ^ k * (20 * n + 22) - 3) ≡ 0 [ZMOD (5 ^ k - 1) / 4] := by
  refine ⟨?_, ?_, ?_⟩
  · have hrec := psiFiveCoreAnalog_five_pow_mul hk n
    obtain ⟨m, hm⟩ : (4 : ℤ) ∣ 5 ^ k - 1 := sub_one_dvd_pow_sub_one (5 : ℤ) k
    have h4 : 4 * psiFiveCoreAnalog (5 ^ k * (n + 3) - 3) -
        (5 * psiFiveCoreAnalog n - psiFiveCoreAnalog (5 * n + 12)) =
        5 ^ k * (psiFiveCoreAnalog (5 * n + 12) - psiFiveCoreAnalog n) := by
      rw [hrec, show ((5 : ℤ) ^ k - 1) / 4 = m by omega,
        show ((5 : ℤ) ^ k - 5) / 4 = m - 1 by omega]
      linear_combination (psiFiveCoreAnalog (5 * n + 12) - psiFiveCoreAnalog n) * (-hm)
    exact Int.modEq_iff_dvd.mpr ⟨-(psiFiveCoreAnalog (5 * n + 12) - psiFiveCoreAnalog n), by
      linear_combination -h4⟩
  · have hrec := psiFiveCoreAnalog_five_pow_mul hk (20 * n + 15)
    have h0 := (psiFiveCoreAnalog_identities n).2.2.2.2.2.2.2.2.2.2.2.1
    rw [show 20 * n + 15 + 3 = 20 * n + 18 by omega, h0, mul_zero, sub_zero] at hrec
    rw [Int.modEq_zero_iff_dvd, hrec]
    exact dvd_mul_right _ _
  · have hrec := psiFiveCoreAnalog_five_pow_mul hk (20 * n + 19)
    have h0 := (psiFiveCoreAnalog_identities n).2.2.2.2.2.2.2.2.2.2.2.2
    rw [show 20 * n + 19 + 3 = 20 * n + 22 by omega, h0, mul_zero, sub_zero] at hrec
    rw [Int.modEq_zero_iff_dvd, hrec]
    exact dvd_mul_right _ _

end

namespace FiveCoreAnalogsComplete

private def fiveCoreQuad (v : Fin 5 → ℤ) : ℤ :=
  (5 * ∑ i : Fin 5, v i ^ 2 + 2 * ∑ i : Fin 5, (i.val : ℤ) * v i) / 2

private lemma two_mul_fiveCoreQuad {v : Fin 5 → ℤ} (hv : ∑ i : Fin 5, v i = 0) :
    2 * fiveCoreQuad v = 5 * ∑ i : Fin 5, v i ^ 2 + 2 * ∑ i : Fin 5, (i.val : ℤ) * v i := by
  have heven : Even (∑ i : Fin 5, v i ^ 2) := by
    have hsub : ∑ i : Fin 5, (v i ^ 2 - v i) = (∑ i : Fin 5, v i ^ 2) - ∑ i : Fin 5, v i :=
      Finset.sum_sub_distrib _ _
    rw [hv, sub_zero] at hsub
    rw [← hsub]
    refine Finset.even_sum _ fun i _ ↦ ?_
    have := Int.even_mul_pred_self (v i)
    rwa [show v i * (v i - 1) = v i ^ 2 - v i by ring] at this
  obtain ⟨k, hk⟩ := heven
  unfold fiveCoreQuad
  omega

private lemma ten_mul_fiveCoreQuad_add_one {v : Fin 5 → ℤ} (hv : ∑ i : Fin 5, v i = 0) :
    10 * (fiveCoreQuad v + 1) = ∑ i : Fin 5, (5 * v i + (i.val : ℤ) - 2) ^ 2 := by
  have h2 := two_mul_fiveCoreQuad hv
  have hsum : ∑ i : Fin 5, (5 * v i + (i.val : ℤ) - 2) ^ 2 =
      25 * (∑ i : Fin 5, v i ^ 2) + 10 * (∑ i : Fin 5, (i.val : ℤ) * v i) -
        20 * (∑ i : Fin 5, v i) + ∑ i : Fin 5, ((i.val : ℤ) - 2) ^ 2 := by
    simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    ring
  have hc : ∑ i : Fin 5, ((i.val : ℤ) - 2) ^ 2 = 10 := by
    simp [Fin.sum_univ_five]
  rw [hsum, hv, hc]
  linarith

private lemma fiveCoreQuad_nonneg {v : Fin 5 → ℤ} (hv : ∑ i : Fin 5, v i = 0) :
    0 ≤ fiveCoreQuad v := by
  have h10 := ten_mul_fiveCoreQuad_add_one hv
  have hge (i : Fin 5) : ((i.val : ℤ) - 2) ^ 2 ≤ (5 * v i + (i.val : ℤ) - 2) ^ 2 := by
    have hcases : v i ≤ -1 ∨ v i = 0 ∨ 1 ≤ v i := by omega
    have hi0 : (0 : ℤ) ≤ i.val := Nat.cast_nonneg _
    have hi4 : (i.val : ℤ) ≤ 4 := by omega
    rcases hcases with h | h | h <;> nlinarith
  have hsum : (10 : ℤ) ≤ ∑ i : Fin 5, (5 * v i + (i.val : ℤ) - 2) ^ 2 := by
    calc
      (10 : ℤ) = ∑ i : Fin 5, ((i.val : ℤ) - 2) ^ 2 := by simp [Fin.sum_univ_five]
      _ ≤ ∑ i : Fin 5, (5 * v i + (i.val : ℤ) - 2) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hge i
  linarith

private lemma fiveCoreQuad_bound {v : Fin 5 → ℤ} (hv : ∑ i : Fin 5, v i = 0) {n : ℕ}
    (hn : fiveCoreQuad v = n) (i : Fin 5) : |v i| ≤ n + 2 := by
  have h10 := ten_mul_fiveCoreQuad_add_one hv
  rw [hn] at h10
  have hle : (5 * v i + (i.val : ℤ) - 2) ^ 2 ≤ 10 * ((n : ℤ) + 1) := by
    rw [h10]
    exact Finset.single_le_sum (f := fun j : Fin 5 ↦ (5 * v j + (j.val : ℤ) - 2) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hi : (i.val : ℤ) ≤ 4 := by omega
  have hi0 : (0 : ℤ) ≤ i.val := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> nlinarith

private lemma finite_fiveCoreQuad_fiber (n : ℕ) :
    Finite {v : Fin 5 → ℤ // (∑ i : Fin 5, v i = 0) ∧ fiveCoreQuad v = n} := by
  let S : Finset (Fin 5 → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-((n : ℤ) + 2)) (n + 2)
  refine Finite.of_injective (fun v : {v : Fin 5 → ℤ // (∑ i, v i = 0) ∧ fiveCoreQuad v = n} ↦
      (⟨v.1, by
        rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_Icc]
        exact abs_le.mp (fiveCoreQuad_bound v.2.1 v.2.2 i)⟩ : S)) ?_
  intro a b h
  exact Subtype.ext (Subtype.mk.inj h)

private lemma summable_int_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℤ ↦ r ^ k.natAbs) := by
  have hnat : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr0 hr1
  rw [← summable_subtype_and_compl (s := {k : ℤ | 0 ≤ k})]
  constructor
  · let e : ℕ ≃ {k : ℤ | 0 ≤ k} :=
      { toFun := fun n ↦ ⟨(n : ℤ), Set.mem_ofPred_eq.mpr (Nat.cast_nonneg n)⟩
        invFun := fun k ↦ k.1.toNat
        left_inv := fun n ↦ Int.toNat_natCast n
        right_inv := fun ⟨k, hk⟩ ↦ Subtype.ext (Int.toNat_of_nonneg (Set.mem_ofPred_eq.mp hk)) }
    rw [← e.summable_iff]
    refine hnat.congr fun n ↦ ?_
    simp [e]
  · let e : ℕ ≃ ({k : ℤ | 0 ≤ k}ᶜ : Set ℤ) :=
      { toFun := fun n ↦ ⟨-((n + 1 : ℕ) : ℤ), by simp; omega⟩
        invFun := fun k ↦ k.1.natAbs - 1
        left_inv := fun n ↦ by dsimp; omega
        right_inv := fun ⟨k, hk⟩ ↦ by
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hk
          exact Subtype.ext (by dsimp; omega) }
    rw [← e.summable_iff]
    have hshift : Summable (fun n : ℕ ↦ r ^ (n + 1)) :=
      hnat.comp_injective (add_left_injective 1)
    refine hshift.congr fun n ↦ ?_
    simp only [Function.comp_apply, e, Equiv.coe_fn_mk, Int.natAbs_neg, Int.natAbs_natCast]

private lemma summable_fin_prod_nonneg :
    ∀ {n : ℕ} {f : Fin n → ℤ → ℝ}, (∀ i k, 0 ≤ f i k) → (∀ i, Summable (f i)) →
      Summable (fun v : Fin n → ℤ ↦ ∏ i : Fin n, f i (v i))
  | 0, _, _, _ => (hasSum_fintype _).summable
  | n + 1, f, h0, hf => by
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℤ)).summable_iff]
    have ih := summable_fin_prod_nonneg (f := fun i ↦ f i.succ) (fun i k ↦ h0 i.succ k)
      (fun i ↦ hf i.succ)
    have hmul := (hf 0).mul_of_nonneg ih (h0 0) (fun v ↦ Finset.prod_nonneg fun i _ ↦ h0 _ _)
    refine hmul.congr fun ⟨a, v⟩ ↦ ?_
    simp [Fin.prod_univ_succ]

private lemma tsum_fin_prod :
    ∀ {n : ℕ} {f : Fin n → ℤ → ℂ}, (∀ i, Summable (fun k ↦ ‖f i k‖)) →
      (∏ i : Fin n, ∑' k : ℤ, f i k) = ∑' v : Fin n → ℤ, ∏ i : Fin n, f i (v i)
  | 0, _, _ => by simp [tsum_fintype]
  | n + 1, f, hf => by
    rw [Fin.prod_univ_succ, tsum_fin_prod (fun i ↦ hf i.succ)]
    have hnorm : Summable (fun v : Fin n → ℤ ↦ ‖∏ i : Fin n, f i.succ (v i)‖) := by
      simp_rw [norm_prod]
      exact summable_fin_prod_nonneg (fun _ _ ↦ norm_nonneg _) (fun i ↦ hf i.succ)
    rw [tsum_mul_tsum_of_summable_norm (hf 0) hnorm]
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℤ)).tsum_eq]
    refine tsum_congr fun ⟨a, v⟩ ↦ ?_
    simp [Fin.prod_univ_succ]

private noncomputable def fiveCoreQuadSeries : ℤ⟦X⟧ :=
  mk fun n ↦ (Nat.card {v : Fin 5 → ℤ // (∑ i : Fin 5, v i = 0) ∧ fiveCoreQuad v = n} : ℤ)

private lemma represents_fiveCoreQuadSeries :
    Represents fiveCoreQuadSeries
      (fun q ↦ ∑' v : {v : Fin 5 → ℤ // ∑ i : Fin 5, v i = 0},
        q ^ (fiveCoreQuad v.1).toNat) := by
  intro τ
  set q := Function.Periodic.qParam 1 τ
  have hq : ‖q‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have hsumm_all : Summable (fun v : Fin 5 → ℤ ↦
      ∏ i : Fin 5, ‖q‖ ^ ((5 * (v i * (v i - 1) / 2) + (i.val : ℤ) * v i).toNat)) := by
    have h1 (i : Fin 5) : Summable (fun k : ℤ ↦
        ‖q‖ ^ ((5 * (k * (k - 1) / 2) + (i.val : ℤ) * k).toNat)) := by
      have hi : (i.val : ℤ) ≤ 4 := by omega
      have hgeom : Summable (fun k : ℤ ↦ ‖q‖ ^ k.natAbs) :=
        summable_int_geom (norm_nonneg _) hq
      refine Summable.of_nonneg_of_le (fun _ ↦ pow_nonneg (norm_nonneg _) _) (fun k ↦ ?_)
        (hgeom.mul_left (1 / ‖q‖ ^ 2))
      have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr (Function.Periodic.qParam_ne_zero _)
      have hexp : (k.natAbs : ℤ) - 2 ≤ 5 * (k * (k - 1) / 2) + (i.val : ℤ) * k := by
        have he := Int.mul_ediv_cancel_of_dvd (even_iff_two_dvd.mp (Int.even_mul_pred_self k))
        have hi0 : (0 : ℤ) ≤ i.val := Nat.cast_nonneg _
        have hcases : k ≤ -1 ∨ k = 0 ∨ 1 ≤ k := by omega
        rcases hcases with hk | rfl | hk
        · have habs : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos (by omega)
          nlinarith
        · simp
        · have habs : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg (by omega)
          nlinarith
      have hle : k.natAbs ≤ (5 * (k * (k - 1) / 2) + (i.val : ℤ) * k).toNat + 2 := by omega
      calc
        ‖q‖ ^ (5 * (k * (k - 1) / 2) + (i.val : ℤ) * k).toNat =
            (1 / ‖q‖ ^ 2) * ‖q‖ ^ ((5 * (k * (k - 1) / 2) + (i.val : ℤ) * k).toNat + 2) := by
          rw [pow_add]; field_simp
        _ ≤ (1 / ‖q‖ ^ 2) * ‖q‖ ^ k.natAbs :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hq.le hle)
            (by positivity)
    exact summable_fin_prod_nonneg
      (f := fun i k ↦ ‖q‖ ^ ((5 * (k * (k - 1) / 2) + (i.val : ℤ) * k).toNat))
      (fun _ _ ↦ pow_nonneg (norm_nonneg _) _) h1
  have hsumm_sub : Summable (fun v : {v : Fin 5 → ℤ // ∑ i : Fin 5, v i = 0} ↦
      q ^ (fiveCoreQuad v.1).toNat) := by
    refine Summable.of_norm ?_
    have hsub := hsumm_all.subtype (fun v : Fin 5 → ℤ ↦ ∑ i : Fin 5, v i = 0)
    refine hsub.congr fun ⟨v, hv⟩ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [norm_pow, Finset.prod_pow_eq_pow_sum]
    congr 1
    have hsum_eq : ∑ i : Fin 5, (5 * (v i * (v i - 1) / 2) + (i.val : ℤ) * v i) =
        fiveCoreQuad v := by
      have h2 := two_mul_fiveCoreQuad hv
      have he (i : Fin 5) :=
        Int.mul_ediv_cancel_of_dvd (even_iff_two_dvd.mp (Int.even_mul_pred_self (v i)))
      have hsum2 : 2 * ∑ i : Fin 5, (5 * (v i * (v i - 1) / 2) + (i.val : ℤ) * v i) =
          5 * ∑ i : Fin 5, v i ^ 2 + 2 * ∑ i : Fin 5, (i.val : ℤ) * v i := by
        rw [Finset.mul_sum]
        have hterm (i : Fin 5) :
            2 * (5 * (v i * (v i - 1) / 2) + (i.val : ℤ) * v i) =
            5 * v i ^ 2 - 5 * v i + 2 * ((i.val : ℤ) * v i) := by
          linear_combination 5 * he i
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hv,
          mul_zero, sub_zero]
      omega
    have hnonneg (i : Fin 5) : 0 ≤ 5 * (v i * (v i - 1) / 2) + (i.val : ℤ) * v i := by
      have he := Int.mul_ediv_cancel_of_dvd (even_iff_two_dvd.mp (Int.even_mul_pred_self (v i)))
      have hi0 : (0 : ℤ) ≤ i.val := Nat.cast_nonneg _
      have hi4 : (i.val : ℤ) ≤ 4 := by omega
      have hcases : v i ≤ -1 ∨ v i = 0 ∨ 1 ≤ v i := by omega
      rcases hcases with h | h | h <;> nlinarith
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_sum, Int.toNat_of_nonneg (fiveCoreQuad_nonneg hv), ← hsum_eq]
    exact Finset.sum_congr rfl fun i _ ↦ Int.toNat_of_nonneg (hnonneg i)
  let deg (v : {v : Fin 5 → ℤ // ∑ i : Fin 5, v i = 0}) : ℕ := (fiveCoreQuad v.1).toNat
  have hfib := (Equiv.sigmaFiberEquiv deg).hasSum_iff.mpr hsumm_sub.hasSum
  have hinner (m : ℕ) :
      HasSum (fun v : {v : {v : Fin 5 → ℤ // ∑ i : Fin 5, v i = 0} // deg v = m} ↦
          q ^ deg v.1)
        ((fiveCoreQuadSeries.coeff m : ℂ) * q ^ m) := by
    have heq : {v : {v : Fin 5 → ℤ // ∑ i : Fin 5, v i = 0} // deg v = m} ≃
        {v : Fin 5 → ℤ // (∑ i : Fin 5, v i = 0) ∧ fiveCoreQuad v = m} :=
      { toFun := fun ⟨⟨v, hv⟩, hd⟩ ↦ ⟨v, hv, by
          dsimp [deg] at hd
          have := Int.toNat_of_nonneg (fiveCoreQuad_nonneg hv)
          omega⟩
        invFun := fun ⟨v, hv, hm⟩ ↦ ⟨⟨v, hv⟩, by dsimp [deg]; omega⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    have : Finite {v : Fin 5 → ℤ // (∑ i : Fin 5, v i = 0) ∧ fiveCoreQuad v = m} :=
      finite_fiveCoreQuad_fiber m
    have : Finite {v : {v : Fin 5 → ℤ // ∑ i : Fin 5, v i = 0} // deg v = m} :=
      Finite.of_equiv _ heq.symm
    let : Fintype {v : {v : Fin 5 → ℤ // ∑ i : Fin 5, v i = 0} // deg v = m} :=
      Fintype.ofFinite _
    rw [fiveCoreQuadSeries, coeff_mk, ← Nat.card_congr heq, Nat.card_eq_fintype_card]
    convert hasSum_fintype
      (fun v : {v : {v : Fin 5 → ℤ // ∑ i : Fin 5, v i = 0} // deg v = m} ↦ q ^ deg v.1)
      using 1
    rw [Finset.sum_congr rfl fun v _ ↦ congrArg (q ^ ·) v.2]
    simp
  exact hfib.sigma hinner

private lemma jtp_fiveCore_prod {q z : ℂ} (hq : q ≠ 0) (h : ‖q‖ < 1) (hz : ‖z‖ = 1) :
    (∏ i : Fin 5, ∑' n : ℤ, z ^ n * q ^ (5 * (n * (n - 1) / 2) + (i.val : ℤ) * n).toNat) *
        E q 1 =
      E q 5 ^ 5 * (∑' k : ℤ, z ^ k * q ^ (k * (k - 1) / 2).toNat) := by
  open Analysis.SpecialFunctions.JacobiTripleProduct in
  have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; norm_num at hz
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt h (by decide)
  have hfi (i : Fin 5) :
      HasSum (fun n : ℤ ↦ z ^ n * q ^ (5 * (n * (n - 1) / 2) + (i.val : ℤ) * n).toNat)
        (E q 5 * (∏' m : ℕ, (1 + z * q ^ (5 * m + i.val))) *
          (∏' m : ℕ, (1 + z⁻¹ * q ^ (5 * (m + 1) - i.val)))) := by
    have hj := jtpHub_hasSum (q ^ 5) (-z * q ^ i.val) (pow_ne_zero 5 hq)
      (mul_ne_zero (neg_ne_zero.mpr hz0) (pow_ne_zero _ hq)) hq5
    have hterm (n : ℤ) : z ^ n * q ^ (5 * (n * (n - 1) / 2) + (i.val : ℤ) * n).toNat =
        jtpTheta (q ^ 5) (-z * q ^ i.val) n := by
      have hnonneg : 0 ≤ 5 * (n * (n - 1) / 2) + (i.val : ℤ) * n := by
        have he := Int.mul_ediv_cancel_of_dvd (even_iff_two_dvd.mp (Int.even_mul_pred_self n))
        have hi0 : (0 : ℤ) ≤ i.val := Nat.cast_nonneg _
        have hi4 : (i.val : ℤ) ≤ 4 := by omega
        have hcases : n ≤ -1 ∨ n = 0 ∨ 1 ≤ n := by omega
        rcases hcases with hn | hn | hn <;> nlinarith
      symm
      dsimp [jtpTheta, jtpTri]
      rw [show -z * q ^ i.val = (-1) * (z * q ^ i.val) by ring, mul_zpow (-1), mul_zpow z,
        mul_right_comm ((-1 : ℂ) ^ n), ← mul_assoc, ← mul_zpow (-1) (-1),
        show (-1 : ℂ) * -1 = 1 by norm_num, one_zpow, one_mul,
        ← zpow_natCast q (i.val), ← zpow_mul, ← zpow_natCast q 5, ← zpow_mul,
        mul_assoc (z ^ n), ← zpow_add₀ hq, ← zpow_natCast q, Int.toNat_of_nonneg hnonneg]
      congr 2; push_cast; ring
    have hmp1 : HasProd (fun m : ℕ ↦ 1 - (q ^ 5) ^ (m + 1)) (E q 5) :=
      hasProd_eulerFunction hq5
    have hmp2 : HasProd (fun m : ℕ ↦ 1 + z * q ^ (5 * m + i.val))
        (∏' m : ℕ, (1 + z * q ^ (5 * m + i.val))) :=
      (oddDistincts_pentagonal_recurrence.multipliable_one_add_pow_lin h z hz.le 5 i.val
        (by decide)).hasProd
    have hmp3 : HasProd (fun m : ℕ ↦ 1 + z⁻¹ * q ^ (5 * (m + 1) - i.val))
        (∏' m : ℕ, (1 + z⁻¹ * q ^ (5 * (m + 1) - i.val))) := by
      have hinv : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv, hz, inv_one]
      have hm := (oddDistincts_pentagonal_recurrence.multipliable_one_add_pow_lin h z⁻¹ hinv 5
        (5 - i.val) (by decide)).hasProd
      have hcongr : (fun m : ℕ ↦ 1 + z⁻¹ * q ^ (5 * m + (5 - i.val))) =
          (fun m : ℕ ↦ 1 + z⁻¹ * q ^ (5 * (m + 1) - i.val)) := by
        ext m; congr 3; omega
      rw [hcongr] at hm
      exact hm.tprod_eq ▸ hm
    have hprod_eq : (∏' m : ℕ, jtpHub (q ^ 5) (-z * q ^ i.val) m) =
        E q 5 * (∏' m : ℕ, (1 + z * q ^ (5 * m + i.val))) *
          (∏' m : ℕ, (1 + z⁻¹ * q ^ (5 * (m + 1) - i.val))) := by
      have hcongr : ∀ m : ℕ, jtpHub (q ^ 5) (-z * q ^ i.val) m =
          (1 - (q ^ 5) ^ (m + 1)) * (1 + z * q ^ (5 * m + i.val)) *
            (1 + z⁻¹ * q ^ (5 * (m + 1) - i.val)) := by
        intro m
        dsimp [jtpHub]
        rw [mul_inv, inv_neg, ← pow_mul, ← pow_mul]
        have hsub : 5 * (m + 1) = (5 * (m + 1) - i.val) + i.val := by omega
        have hqpow : (q ^ i.val)⁻¹ * q ^ (5 * (m + 1)) = q ^ (5 * (m + 1) - i.val) := by
          conv_lhs => rw [hsub, pow_add]
          field_simp [pow_ne_zero _ hq]
        rw [show (-z * q ^ i.val) * q ^ (5 * m) = -(z * q ^ (5 * m + i.val)) by
            rw [pow_add]; ring,
          show -z⁻¹ * (q ^ i.val)⁻¹ * q ^ (5 * (m + 1)) = -(z⁻¹ * q ^ (5 * (m + 1) - i.val)) by
            rw [← hqpow]; ring]
        ring
      exact (((hmp1.mul hmp2).mul hmp3).congr_fun hcongr).tprod_eq
    rw [← hprod_eq]
    exact hj.congr_fun hterm
  have hf1 : HasSum (fun k : ℤ ↦ z ^ k * q ^ (k * (k - 1) / 2).toNat)
      (E q 1 * (∏' m : ℕ, (1 + z * q ^ m)) * (∏' m : ℕ, (1 + z⁻¹ * q ^ (m + 1)))) := by
    have hj := jtpHub_hasSum q (-z) hq (neg_ne_zero.mpr hz0) h
    have hterm (k : ℤ) : z ^ k * q ^ (k * (k - 1) / 2).toNat = jtpTheta q (-z) k := by
      have hnonneg : 0 ≤ k * (k - 1) / 2 := by
        have he := Int.mul_ediv_cancel_of_dvd (even_iff_two_dvd.mp (Int.even_mul_pred_self k))
        have hcases : k ≤ -1 ∨ k = 0 ∨ 1 ≤ k := by omega
        rcases hcases with hk | hk | hk <;> nlinarith
      symm
      dsimp [jtpTheta, jtpTri]
      rw [show -z = (-1) * z by ring, mul_zpow (-1), mul_right_comm ((-1 : ℂ) ^ k), ← mul_assoc,
        ← mul_zpow (-1) (-1), show (-1 : ℂ) * -1 = 1 by norm_num, one_zpow, one_mul,
        ← zpow_natCast q, Int.toNat_of_nonneg hnonneg, mul_comm]
    have hmp1 : HasProd (fun m : ℕ ↦ 1 - q ^ (m + 1)) (E q 1) := by
      simpa [E, pow_one] using hasProd_eulerFunction h
    have hmp2 : HasProd (fun m : ℕ ↦ 1 + z * q ^ m) (∏' m : ℕ, (1 + z * q ^ m)) := by
      have hm := (oddDistincts_pentagonal_recurrence.multipliable_one_add_pow_lin h z hz.le 1 0
        one_ne_zero).hasProd
      simpa using hm
    have hmp3 : HasProd (fun m : ℕ ↦ 1 + z⁻¹ * q ^ (m + 1))
        (∏' m : ℕ, (1 + z⁻¹ * q ^ (m + 1))) := by
      have hinv : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv, hz, inv_one]
      have hm := (oddDistincts_pentagonal_recurrence.multipliable_one_add_pow_lin h z⁻¹ hinv 1 1
        one_ne_zero).hasProd
      simpa using hm
    have hprod_eq : (∏' m : ℕ, jtpHub q (-z) m) =
        E q 1 * (∏' m : ℕ, (1 + z * q ^ m)) * (∏' m : ℕ, (1 + z⁻¹ * q ^ (m + 1))) := by
      have hcongr : ∀ m : ℕ, jtpHub q (-z) m =
          (1 - q ^ (m + 1)) * (1 + z * q ^ m) * (1 + z⁻¹ * q ^ (m + 1)) := by
        intro m; dsimp [jtpHub]; ring
      exact (((hmp1.mul hmp2).mul hmp3).congr_fun hcongr).tprod_eq
    rw [← hprod_eq]
    exact hj.congr_fun hterm
  have hsplit1 : (∏ i : Fin 5, ∏' m : ℕ, (1 + z * q ^ (5 * m + i.val))) =
      ∏' m : ℕ, (1 + z * q ^ m) := by
    have hs := one_div_f1_cube_f5_two_dissection.factors_split (s := z) hz.le h 1 0 one_ne_zero
    simpa [one_div_f1_cube_f5_two_dissection.factors] using hs.symm
  have hsplit2 : (∏ i : Fin 5, ∏' m : ℕ, (1 + z⁻¹ * q ^ (5 * (m + 1) - i.val))) =
      ∏' m : ℕ, (1 + z⁻¹ * q ^ (m + 1)) := by
    have hinv : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv, hz, inv_one]
    have hs := one_div_f1_cube_f5_two_dissection.factors_split (s := z⁻¹) hinv h 1 1 one_ne_zero
    have hperm : (∏ i : Fin 5, ∏' m : ℕ, (1 + z⁻¹ * q ^ (5 * (m + 1) - i.val))) =
        ∏ i : Fin 5, ∏' m : ℕ, (1 + z⁻¹ * q ^ (5 * m + (i.val + 1))) := by
      rw [Fin.prod_univ_five, Fin.prod_univ_five]
      have h0 : (fun m : ℕ ↦ 1 + z⁻¹ * q ^ (5 * (m + 1) - 0)) =
          (fun m : ℕ ↦ 1 + z⁻¹ * q ^ (5 * m + (4 + 1))) := by ext m; congr 3
      have h1 : (fun m : ℕ ↦ 1 + z⁻¹ * q ^ (5 * (m + 1) - 1)) =
          (fun m : ℕ ↦ 1 + z⁻¹ * q ^ (5 * m + (3 + 1))) := by ext m; congr 3
      have h2 : (fun m : ℕ ↦ 1 + z⁻¹ * q ^ (5 * (m + 1) - 2)) =
          (fun m : ℕ ↦ 1 + z⁻¹ * q ^ (5 * m + (2 + 1))) := by ext m; congr 3
      have h3 : (fun m : ℕ ↦ 1 + z⁻¹ * q ^ (5 * (m + 1) - 3)) =
          (fun m : ℕ ↦ 1 + z⁻¹ * q ^ (5 * m + (1 + 1))) := by ext m; congr 3
      have h4 : (fun m : ℕ ↦ 1 + z⁻¹ * q ^ (5 * (m + 1) - 4)) =
          (fun m : ℕ ↦ 1 + z⁻¹ * q ^ (5 * m + (0 + 1))) := by ext m; congr 3
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      change (∏' m : ℕ, (1 + z⁻¹ * q ^ (5 * (m + 1) - 0))) *
          (∏' m : ℕ, (1 + z⁻¹ * q ^ (5 * (m + 1) - 1))) *
          (∏' m : ℕ, (1 + z⁻¹ * q ^ (5 * (m + 1) - 2))) *
          (∏' m : ℕ, (1 + z⁻¹ * q ^ (5 * (m + 1) - 3))) *
          (∏' m : ℕ, (1 + z⁻¹ * q ^ (5 * (m + 1) - 4))) =
          (∏' m : ℕ, (1 + z⁻¹ * q ^ (5 * m + (0 + 1)))) *
          (∏' m : ℕ, (1 + z⁻¹ * q ^ (5 * m + (1 + 1)))) *
          (∏' m : ℕ, (1 + z⁻¹ * q ^ (5 * m + (2 + 1)))) *
          (∏' m : ℕ, (1 + z⁻¹ * q ^ (5 * m + (3 + 1)))) *
          (∏' m : ℕ, (1 + z⁻¹ * q ^ (5 * m + (4 + 1))))
      rw [h0, h1, h2, h3, h4]
      ring
    rw [hperm]
    simpa [one_div_f1_cube_f5_two_dissection.factors, add_comm] using hs.symm
  rw [show (∏ i : Fin 5, ∑' n : ℤ, z ^ n * q ^ (5 * (n * (n - 1) / 2) + (i.val : ℤ) * n).toNat) =
      ∏ i : Fin 5, (E q 5 * (∏' m : ℕ, (1 + z * q ^ (5 * m + i.val))) *
        (∏' m : ℕ, (1 + z⁻¹ * q ^ (5 * (m + 1) - i.val)))) from
    Finset.prod_congr rfl fun i _ ↦ (hfi i).tsum_eq]
  rw [hf1.tsum_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, hsplit1, hsplit2]
  ring

private lemma fiveCoreQuadSeries_mul_f1 : fiveCoreQuadSeries * 𝔣 1 = 𝔣 5 ^ 5 := by
  refine (represents_fiveCoreQuadSeries.mul (represents_euler 1 one_ne_zero)).eq_of_eval
    ((represents_euler 5 (by decide)).pow 5) fun q hq h ↦ ?_
  have hjtp_prod (z : ℂ) (hz : ‖z‖ = 1) := jtp_fiveCore_prod hq h hz
  -- Average over M-th roots of unity and take M → ∞ via dominated convergence!
  let avg (M : ℕ) (s : ℤ) : ℂ :=
    ((M : ℂ)⁻¹) * ∑ r ∈ Finset.range M,
      (Complex.exp (2 * Real.pi * Complex.I / (M : ℕ)) ^ r) ^ s
  have havg_norm (M : ℕ) (hM : 0 < M) (s : ℤ) : ‖avg M s‖ ≤ 1 := by
    dsimp [avg]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc
      ((M : ℝ)⁻¹) * ‖∑ r ∈ Finset.range M,
          (Complex.exp (2 * Real.pi * Complex.I / (M : ℕ)) ^ r) ^ s‖ ≤
          ((M : ℝ)⁻¹) * ∑ r ∈ Finset.range M,
            ‖(Complex.exp (2 * Real.pi * Complex.I / (M : ℕ)) ^ r) ^ s‖ := by
        gcongr; exact norm_sum_le _ _
      _ = ((M : ℝ)⁻¹) * (M : ℝ) := by
        congr 1
        have h1 (r : ℕ) : ‖(Complex.exp (2 * Real.pi * Complex.I / (M : ℕ)) ^ r) ^ s‖ = 1 := by
          rw [norm_zpow, norm_pow,
            (Complex.isPrimitiveRoot_exp M hM.ne').norm'_eq_one hM.ne', one_pow, one_zpow]
        simp [h1]
      _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM.ne')
  have havg_tendsto (s : ℤ) :
      Filter.Tendsto (fun M : ℕ ↦ avg M s) Filter.atTop (nhds (if s = 0 then 1 else 0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (s.natAbs + 1)] with M hM
    have hM0 : M ≠ 0 := by omega
    have hζ := Complex.isPrimitiveRoot_exp M hM0
    split_ifs with hs
    · subst hs
      symm
      simp [avg, inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℂ).mpr hM0)]
    · symm
      dsimp [avg]
      have hsum : ∑ r ∈ Finset.range M,
          (Complex.exp (2 * Real.pi * Complex.I / (M : ℕ)) ^ r) ^ s = 0 := by
        have hne : Complex.exp (2 * Real.pi * Complex.I / (M : ℕ)) ^ s ≠ 1 := by
          intro h1
          have hd : (M : ℤ) ∣ s := hζ.zpow_eq_one_iff_dvd s |>.mp h1
          have hle : M ≤ s.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hs) (Int.natCast_dvd.mp hd)
          omega
        have hrew : ∑ r ∈ Finset.range M,
            (Complex.exp (2 * Real.pi * Complex.I / (M : ℕ)) ^ r) ^ s =
            ∑ r ∈ Finset.range M,
              (Complex.exp (2 * Real.pi * Complex.I / (M : ℕ)) ^ s) ^ r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, mul_comm (r : ℤ) s]
        rw [hrew, geom_sum_eq hne, ← zpow_natCast, ← zpow_mul, mul_comm s M, zpow_mul,
          zpow_natCast, hζ.pow_eq_one, one_zpow, sub_self, zero_div]
      rw [hsum, mul_zero]
  -- Summability of the full 5-fold product and the 1-fold RHS sum:
  have hsumm_i (i : Fin 5) :
      Summable (fun n : ℤ ↦ ‖q ^ (5 * (n * (n - 1) / 2) + (i.val : ℤ) * n).toNat‖) := by
    have hgeom : Summable (fun k : ℤ ↦ ‖q‖ ^ k.natAbs) :=
      summable_int_geom (norm_nonneg _) h
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hgeom.mul_left (1 / ‖q‖ ^ 2))
    rw [norm_pow]
    have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr hq
    have hexp : (k.natAbs : ℤ) - 2 ≤ 5 * (k * (k - 1) / 2) + (i.val : ℤ) * k := by
      have he := Int.mul_ediv_cancel_of_dvd (even_iff_two_dvd.mp (Int.even_mul_pred_self k))
      have hi0 : (0 : ℤ) ≤ i.val := Nat.cast_nonneg _
      have hi4 : (i.val : ℤ) ≤ 4 := by omega
      have hcases : k ≤ -1 ∨ k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
      rcases hcases with hk | rfl | rfl | hk
      · have habs : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos (by omega); nlinarith
      · simp
      · simp
      · have habs : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg (by omega); nlinarith
    have hle : k.natAbs ≤ (5 * (k * (k - 1) / 2) + (i.val : ℤ) * k).toNat + 2 := by omega
    calc
      ‖q‖ ^ (5 * (k * (k - 1) / 2) + (i.val : ℤ) * k).toNat =
          (1 / ‖q‖ ^ 2) * ‖q‖ ^ ((5 * (k * (k - 1) / 2) + (i.val : ℤ) * k).toNat + 2) := by
        rw [pow_add]; field_simp
      _ ≤ (1 / ‖q‖ ^ 2) * ‖q‖ ^ k.natAbs :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) h.le hle) (by positivity)
  have hsumm_5 : Summable (fun v : Fin 5 → ℤ ↦
      ‖∏ i : Fin 5, q ^ (5 * (v i * (v i - 1) / 2) + (i.val : ℤ) * v i).toNat‖) := by
    simp_rw [norm_prod]
    exact summable_fin_prod_nonneg
      (f := fun i k ↦ ‖q ^ (5 * (k * (k - 1) / 2) + (i.val : ℤ) * k).toNat‖)
      (fun _ _ ↦ norm_nonneg _) hsumm_i
  have hsumm_1 : Summable (fun k : ℤ ↦ ‖q ^ (k * (k - 1) / 2).toNat‖) := by
    have hgeom : Summable (fun k : ℤ ↦ ‖q‖ ^ k.natAbs) :=
      summable_int_geom (norm_nonneg _) h
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hgeom.mul_left (1 / ‖q‖))
    rw [norm_pow]
    have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr hq
    have hexp : (k.natAbs : ℤ) - 1 ≤ k * (k - 1) / 2 := by
      have he := Int.mul_ediv_cancel_of_dvd (even_iff_two_dvd.mp (Int.even_mul_pred_self k))
      have hcases : k ≤ -1 ∨ k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
      rcases hcases with hk | rfl | rfl | hk
      · have habs : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos (by omega); nlinarith
      · simp
      · simp
      · have habs : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg (by omega); nlinarith
    have hle : k.natAbs ≤ (k * (k - 1) / 2).toNat + 1 := by omega
    calc
      ‖q‖ ^ (k * (k - 1) / 2).toNat = (1 / ‖q‖) * ‖q‖ ^ ((k * (k - 1) / 2).toNat + 1) := by
        rw [pow_succ]; field_simp
      _ ≤ (1 / ‖q‖) * ‖q‖ ^ k.natAbs :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) h.le hle) (by positivity)
  -- For each M ≥ 1, the average of LHS equals the average of RHS:
  have havg_eq (M : ℕ) (hM : 0 < M) :
      (∑' v : Fin 5 → ℤ, avg M (∑ i : Fin 5, v i) *
          ∏ i : Fin 5, q ^ (5 * (v i * (v i - 1) / 2) + (i.val : ℤ) * v i).toNat) * E q 1 =
        E q 5 ^ 5 * (∑' k : ℤ, avg M k * q ^ (k * (k - 1) / 2).toNat) := by
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℕ))
    have hζ1 (r : ℕ) : ‖ζ ^ r‖ = 1 := by
      rw [norm_pow, (Complex.isPrimitiveRoot_exp M hM.ne').norm'_eq_one hM.ne', one_pow]
    have hζne (r : ℕ) : ζ ^ r ≠ 0 := by
      intro h0; have := hζ1 r; rw [h0, norm_zero] at this; norm_num at this
    have hterm_L (r : ℕ) :
        (∏ i : Fin 5, ∑' n : ℤ,
            (ζ ^ r) ^ n * q ^ (5 * (n * (n - 1) / 2) + (i.val : ℤ) * n).toNat) =
        ∑' v : Fin 5 → ℤ,
          (ζ ^ r) ^ (∑ i : Fin 5, v i) *
            ∏ i : Fin 5, q ^ (5 * (v i * (v i - 1) / 2) + (i.val : ℤ) * v i).toNat := by
      rw [tsum_fin_prod (fun i ↦ (hsumm_i i).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
        rw [norm_mul, norm_zpow, hζ1 r, one_zpow, one_mul]))]
      refine tsum_congr fun v ↦ ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [Fin.prod_univ_five, Fin.sum_univ_five, ← zpow_add₀ (hζne r), ← zpow_add₀ (hζne r),
        ← zpow_add₀ (hζne r), ← zpow_add₀ (hζne r)]
    have hL_sum : (∑' v : Fin 5 → ℤ, avg M (∑ i : Fin 5, v i) *
        ∏ i : Fin 5, q ^ (5 * (v i * (v i - 1) / 2) + (i.val : ℤ) * v i).toNat) =
        ((M : ℂ)⁻¹) * ∑ r ∈ Finset.range M,
          ∏ i : Fin 5, ∑' n : ℤ,
            (ζ ^ r) ^ n * q ^ (5 * (n * (n - 1) / 2) + (i.val : ℤ) * n).toNat := by
      have havg_def (s : ℤ) : avg M s = ((M : ℂ)⁻¹) * ∑ r ∈ Finset.range M, (ζ ^ r) ^ s := rfl
      simp_rw [hterm_L, havg_def, mul_assoc, Finset.sum_mul, tsum_mul_left]
      congr 1
      rw [Summable.tsum_finsetSum fun r _ ↦ hsumm_5.of_norm_bounded fun v ↦ by
        rw [norm_mul, norm_zpow, hζ1 r, one_zpow, one_mul]]
    have hR_sum : (∑' k : ℤ, avg M k * q ^ (k * (k - 1) / 2).toNat) =
        ((M : ℂ)⁻¹) * ∑ r ∈ Finset.range M,
          ∑' k : ℤ, (ζ ^ r) ^ k * q ^ (k * (k - 1) / 2).toNat := by
      have havg_def (s : ℤ) : avg M s = ((M : ℂ)⁻¹) * ∑ r ∈ Finset.range M, (ζ ^ r) ^ s := rfl
      simp_rw [havg_def, mul_assoc, Finset.sum_mul, tsum_mul_left]
      congr 1
      rw [Summable.tsum_finsetSum fun r _ ↦ hsumm_1.of_norm_bounded fun k ↦ by
        rw [norm_mul, norm_zpow, hζ1 r, one_zpow, one_mul]]
    rw [hL_sum, hR_sum, mul_assoc, mul_left_comm (E q 5 ^ 5)]
    congr 1
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ hjtp_prod (ζ ^ r) (hζ1 r)
  -- Take M → ∞ on both sides using dominated convergence:
  have htL : Filter.Tendsto (fun M : ℕ ↦
      (∑' v : Fin 5 → ℤ, avg M (∑ i : Fin 5, v i) *
        ∏ i : Fin 5, q ^ (5 * (v i * (v i - 1) / 2) + (i.val : ℤ) * v i).toNat) * E q 1)
      Filter.atTop
      (nhds ((∑' v : Fin 5 → ℤ, (if ∑ i : Fin 5, v i = 0 then (1 : ℂ) else 0) *
        ∏ i : Fin 5, q ^ (5 * (v i * (v i - 1) / 2) + (i.val : ℤ) * v i).toNat) * E q 1)) := by
    refine Filter.Tendsto.mul_const (E q 1) ?_
    refine tendsto_tsum_of_dominated_convergence hsumm_5
      (fun v ↦ (havg_tendsto _).mul_const _) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM v
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (havg_norm M hM _)
  have htR : Filter.Tendsto (fun M : ℕ ↦
      E q 5 ^ 5 * (∑' k : ℤ, avg M k * q ^ (k * (k - 1) / 2).toNat))
      Filter.atTop
      (nhds (E q 5 ^ 5 * (∑' k : ℤ, (if k = 0 then (1 : ℂ) else 0) *
        q ^ (k * (k - 1) / 2).toNat))) := by
    refine Filter.Tendsto.const_mul (E q 5 ^ 5) ?_
    refine tendsto_tsum_of_dominated_convergence hsumm_1
      (fun k ↦ (havg_tendsto k).mul_const _) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM k
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (havg_norm M hM _)
  have hlim : (∑' v : Fin 5 → ℤ, (if ∑ i : Fin 5, v i = 0 then (1 : ℂ) else 0) *
      ∏ i : Fin 5, q ^ (5 * (v i * (v i - 1) / 2) + (i.val : ℤ) * v i).toNat) * E q 1 =
      E q 5 ^ 5 * (∑' k : ℤ, (if k = 0 then (1 : ℂ) else 0) * q ^ (k * (k - 1) / 2).toNat) :=
    tendsto_nhds_unique (htL.congr' (by
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      exact havg_eq M hM)) htR
  have hR_simp : (∑' k : ℤ, (if k = 0 then (1 : ℂ) else 0) * q ^ (k * (k - 1) / 2).toNat) = 1 := by
    rw [tsum_eq_single (0 : ℤ)]
    · simp
    · intro k hk; simp [hk]
  have hL_simp : (∑' v : Fin 5 → ℤ, (if ∑ i : Fin 5, v i = 0 then (1 : ℂ) else 0) *
      ∏ i : Fin 5, q ^ (5 * (v i * (v i - 1) / 2) + (i.val : ℤ) * v i).toNat) =
      ∑' v : {v : Fin 5 → ℤ // ∑ i : Fin 5, v i = 0}, q ^ (fiveCoreQuad v.1).toNat := by
    rw [← tsum_subtype_eq_of_support_subset (s := {v : Fin 5 → ℤ | ∑ i : Fin 5, v i = 0})]
    · refine tsum_congr fun ⟨v, hv⟩ ↦ ?_
      simp only [Set.mem_ofPred_eq] at hv
      simp only [hv, ↓reduceIte, one_mul]
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      have h2 := two_mul_fiveCoreQuad hv
      have he (i : Fin 5) :=
        Int.mul_ediv_cancel_of_dvd (even_iff_two_dvd.mp (Int.even_mul_pred_self (v i)))
      have hsum2 : 2 * ∑ i : Fin 5, (5 * (v i * (v i - 1) / 2) + (i.val : ℤ) * v i) =
          5 * ∑ i : Fin 5, v i ^ 2 + 2 * ∑ i : Fin 5, (i.val : ℤ) * v i := by
        rw [Finset.mul_sum]
        have hterm (i : Fin 5) :
            2 * (5 * (v i * (v i - 1) / 2) + (i.val : ℤ) * v i) =
            5 * v i ^ 2 - 5 * v i + 2 * ((i.val : ℤ) * v i) := by
          linear_combination 5 * he i
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hv,
          mul_zero, sub_zero]
      have hnonneg (i : Fin 5) : 0 ≤ 5 * (v i * (v i - 1) / 2) + (i.val : ℤ) * v i := by
        have he' := he i
        have hi0 : (0 : ℤ) ≤ i.val := Nat.cast_nonneg _
        have hi4 : (i.val : ℤ) ≤ 4 := by omega
        have hcases : v i ≤ -1 ∨ v i = 0 ∨ 1 ≤ v i := by omega
        rcases hcases with h | h | h <;> nlinarith
      apply Nat.cast_injective (R := ℤ)
      rw [Nat.cast_sum, Int.toNat_of_nonneg (fiveCoreQuad_nonneg hv)]
      have hsum_eq : ∑ i : Fin 5, (5 * (v i * (v i - 1) / 2) + (i.val : ℤ) * v i) =
          fiveCoreQuad v := by omega
      rw [← hsum_eq]
      exact Finset.sum_congr rfl fun i _ ↦ Int.toNat_of_nonneg (hnonneg i)
    · intro v hv
      simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hv ⊢
      by_contra h0
      exact hv (by simp [h0])
  rw [hR_simp, mul_one, hL_simp] at hlim
  exact hlim

private lemma fiveCoreCount_eq_card (n : ℕ) :
    fiveCoreCount n =
      (Nat.card {v : Fin 5 → ℤ // (∑ i : Fin 5, v i = 0) ∧ fiveCoreQuad v = n} : ℤ) := by
  have h : fiveCoreQuadSeries = mk fiveCoreCount :=
    mul_right_cancel₀ (qEulerProduct_ne_zero 1)
      (fiveCoreQuadSeries_mul_f1.trans mk_fiveCoreCount_mul_f1.symm)
  have hc := congrArg (coeff n) h
  simpa [fiveCoreQuadSeries] using hc.symm

private lemma exists_fiveCoreQuad_of_not_dvd {n : ℕ} (hn3 : 3 ≤ n) (h5 : ¬ 5 ∣ n + 1) :
    ∃ v : Fin 5 → ℤ, (∑ i : Fin 5, v i = 0) ∧ fiveCoreQuad v = n := by
  let M : ℕ := 40 * (n + 1) - 125
  have hM3 : M % 8 = 3 := by omega
  have hnot : ¬ ∃ a b : ℕ, M = 4 ^ a * (8 * b + 7) := by
    rintro ⟨a, b, hab⟩
    cases a with
    | zero => simp at hab; omega
    | succ a =>
      have : 4 ∣ M := ⟨4 ^ a * (8 * b + 7), by rw [hab, pow_succ']; ring⟩
      omega
  obtain ⟨x0, y0, z0, hxyz0⟩ :=
    Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven M hnot
  have hxyz_int : (x0 : ℤ) ^ 2 + (y0 : ℤ) ^ 2 + (z0 : ℤ) ^ 2 = 40 * ((n : ℤ) + 1) - 125 := by
    have hM_int : (M : ℤ) = 40 * ((n : ℤ) + 1) - 125 := by dsimp [M]; omega
    have hcast : ((x0 : ℤ) ^ 2 + (y0 : ℤ) ^ 2 + (z0 : ℤ) ^ 2) = (M : ℤ) := by
      have := congrArg (Nat.cast : ℕ → ℤ) hxyz0
      simp only [Nat.cast_add, Nat.cast_pow] at this
      exact this
    omega
  have h25 : ¬ (25 : ℤ) ∣ (x0 : ℤ) ^ 2 + (y0 : ℤ) ^ 2 + (z0 : ℤ) ^ 2 := by
    rw [hxyz_int]
    intro ⟨k, hk⟩
    apply h5
    have : (5 : ℤ) ∣ (n : ℤ) + 1 := ⟨k + 5 - 3 * ((n : ℤ) + 1) / 5, by omega⟩
    omega
  -- Permute (x0, y0, z0) so that z1 % 5 = 0, x1^2 % 5 = 1, y1^2 % 5 = 4:
  have hperm : ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = 40 * ((n : ℤ) + 1) - 125 ∧
      x % 5 = 4 ∧ y % 5 = 3 ∧ z % 5 = 0 := by
    have hsq5 (a : ℤ) : a ^ 2 % 5 = 0 ∨ a ^ 2 % 5 = 1 ∨ a ^ 2 % 5 = 4 := by
      have : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
      rcases this with h | h | h | h | h <;>
        [left; right; right; right; right] <;>
        (rw [sq, Int.mul_emod, h]; norm_num)
    have hmod0 : ((x0 : ℤ) ^ 2 + (y0 : ℤ) ^ 2 + (z0 : ℤ) ^ 2) % 5 = 0 := by
      rw [hxyz_int]; omega
    have hnot000 : ¬ ((x0 : ℤ) ^ 2 % 5 = 0 ∧ (y0 : ℤ) ^ 2 % 5 = 0 ∧ (z0 : ℤ) ^ 2 % 5 = 0) := by
      rintro ⟨hx, hy, hz⟩
      have h5x : (5 : ℤ) ∣ x0 := by
        have : (x0 : ℤ) % 5 = 0 := by
          have : (x0 : ℤ) % 5 = 0 ∨ (x0 : ℤ) % 5 = 1 ∨ (x0 : ℤ) % 5 = 2 ∨
              (x0 : ℤ) % 5 = 3 ∨ (x0 : ℤ) % 5 = 4 := by omega
          rcases this with h | h | h | h | h
          · exact h
          all_goals (rw [sq, Int.mul_emod, h] at hx; norm_num at hx)
        omega
      have h5y : (5 : ℤ) ∣ y0 := by
        have : (y0 : ℤ) % 5 = 0 := by
          have : (y0 : ℤ) % 5 = 0 ∨ (y0 : ℤ) % 5 = 1 ∨ (y0 : ℤ) % 5 = 2 ∨
              (y0 : ℤ) % 5 = 3 ∨ (y0 : ℤ) % 5 = 4 := by omega
          rcases this with h | h | h | h | h
          · exact h
          all_goals (rw [sq, Int.mul_emod, h] at hy; norm_num at hy)
        omega
      have h5z : (5 : ℤ) ∣ z0 := by
        have : (z0 : ℤ) % 5 = 0 := by
          have : (z0 : ℤ) % 5 = 0 ∨ (z0 : ℤ) % 5 = 1 ∨ (z0 : ℤ) % 5 = 2 ∨
              (z0 : ℤ) % 5 = 3 ∨ (z0 : ℤ) % 5 = 4 := by omega
          rcases this with h | h | h | h | h
          · exact h
          all_goals (rw [sq, Int.mul_emod, h] at hz; norm_num at hz)
        omega
      obtain ⟨a, ha⟩ := h5x; obtain ⟨b, hb⟩ := h5y; obtain ⟨c, hc⟩ := h5z
      exact h25 ⟨a ^ 2 + b ^ 2 + c ^ 2, by rw [ha, hb, hc]; ring⟩
    have hsign : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = 40 * ((n : ℤ) + 1) - 125 →
        a ^ 2 % 5 = 1 → b ^ 2 % 5 = 4 → c ^ 2 % 5 = 0 →
        ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = 40 * ((n : ℤ) + 1) - 125 ∧
          x % 5 = 4 ∧ y % 5 = 3 ∧ z % 5 = 0 := by
      intro a b c habc ha hb hc
      have ha' : a % 5 = 1 ∨ a % 5 = 4 := by
        have : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
        rcases this with h | h | h | h | h
        · rw [sq, Int.mul_emod, h] at ha; norm_num at ha
        · left; exact h
        · rw [sq, Int.mul_emod, h] at ha; norm_num at ha
        · rw [sq, Int.mul_emod, h] at ha; norm_num at ha
        · right; exact h
      have hb' : b % 5 = 2 ∨ b % 5 = 3 := by
        have : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
        rcases this with h | h | h | h | h
        · rw [sq, Int.mul_emod, h] at hb; norm_num at hb
        · rw [sq, Int.mul_emod, h] at hb; norm_num at hb
        · left; exact h
        · right; exact h
        · rw [sq, Int.mul_emod, h] at hb; norm_num at hb
      have hc' : c % 5 = 0 := by
        have : c % 5 = 0 ∨ c % 5 = 1 ∨ c % 5 = 2 ∨ c % 5 = 3 ∨ c % 5 = 4 := by omega
        rcases this with h | h | h | h | h
        · exact h
        all_goals (rw [sq, Int.mul_emod, h] at hc; norm_num at hc)
      rcases ha' with ha1 | ha4 <;> rcases hb' with hb2 | hb3
      · exact ⟨-a, -b, c, by linear_combination habc, by omega, by omega, hc'⟩
      · exact ⟨-a, b, c, by linear_combination habc, by omega, hb3, hc'⟩
      · exact ⟨a, -b, c, by linear_combination habc, ha4, by omega, hc'⟩
      · exact ⟨a, b, c, habc, ha4, hb3, hc'⟩
    rcases hsq5 x0 with hx | hx | hx <;> rcases hsq5 y0 with hy | hy | hy <;>
      rcases hsq5 z0 with hz | hz | hz
    all_goals try (exfalso; omega)
    · exact hsign y0 z0 x0 (by linear_combination hxyz_int) hy hz hx
    · exact hsign z0 y0 x0 (by linear_combination hxyz_int) hz hy hx
    · exact hsign x0 z0 y0 (by linear_combination hxyz_int) hx hz hy
    · exact hsign x0 y0 z0 hxyz_int hx hy hz
    · exact hsign z0 x0 y0 (by linear_combination hxyz_int) hz hx hy
    · exact hsign y0 x0 z0 (by linear_combination hxyz_int) hy hx hz
  obtain ⟨x, y, z0', hxyz, hx5, hy5, hz5⟩ := hperm
  -- All three of x, y, z0' are odd since x^2 + y^2 + z0'^2 ≡ 3 (mod 8):
  have hodd : x % 2 = 1 ∧ y % 2 = 1 ∧ z0' % 2 = 1 := by
    have h8 : (x ^ 2 + y ^ 2 + z0' ^ 2) % 8 = 3 := by rw [hxyz]; omega
    have hsq8 (a : ℤ) : a % 2 = 0 → a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 4 := by
      intro h; have : a % 4 = 0 ∨ a % 4 = 2 := by omega
      rcases this with h4 | h4
      · left; obtain ⟨k, hk⟩ : (4 : ℤ) ∣ a := ⟨a / 4, by omega⟩; rw [hk]; ring_nf; omega
      · right; obtain ⟨k, hk⟩ : ∃ k, a = 4 * k + 2 := ⟨a / 4, by omega⟩
        rw [hk]; ring_nf; omega
    have hsq8_odd (a : ℤ) : a % 2 = 1 → a ^ 2 % 8 = 1 := by
      intro h; obtain ⟨k, hk⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
      have he := Int.even_mul_succ_self k
      obtain ⟨t, ht⟩ := he
      rw [hk, show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring, ht]; omega
    have hpx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hpy : y % 2 = 0 ∨ y % 2 = 1 := by omega
    have hpz : z0' % 2 = 0 ∨ z0' % 2 = 1 := by omega
    rcases hpx with hx | hx <;> rcases hpy with hy | hy <;> rcases hpz with hz | hz
    · rcases hsq8 x hx with h1 | h1 <;> rcases hsq8 y hy with h2 | h2 <;>
        rcases hsq8 z0' hz with h3 | h3 <;> omega
    · rcases hsq8 x hx with h1 | h1 <;> rcases hsq8 y hy with h2 | h2 <;>
        have h3 := hsq8_odd z0' hz <;> omega
    · rcases hsq8 x hx with h1 | h1 <;> have h2 := hsq8_odd y hy <;>
        rcases hsq8 z0' hz with h3 | h3 <;> omega
    · rcases hsq8 x hx with h1 | h1 <;> have h2 := hsq8_odd y hy <;>
        have h3 := hsq8_odd z0' hz <;> omega
    · have h1 := hsq8_odd x hx; rcases hsq8 y hy with h2 | h2 <;>
        rcases hsq8 z0' hz with h3 | h3 <;> omega
    · have h1 := hsq8_odd x hx; rcases hsq8 y hy with h2 | h2 <;>
        have h3 := hsq8_odd z0' hz <;> omega
    · have h1 := hsq8_odd x hx; have h2 := hsq8_odd y hy;
      rcases hsq8 z0' hz with h3 | h3 <;> omega
    · exact ⟨hx, hy, hz⟩
  -- Flip sign of z0' if needed so that (-5 + x + y + z) % 4 = 0:
  obtain ⟨z, hxyz', hz5', hmod4⟩ :
      ∃ z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = 40 * ((n : ℤ) + 1) - 125 ∧
        z % 5 = 0 ∧ (-5 + x + y + z) % 4 = 0 := by
    by_cases h4 : (-5 + x + y + z0') % 4 = 0
    · exact ⟨z0', hxyz, hz5, h4⟩
    · exact ⟨-z0', by linear_combination hxyz, by omega, by omega⟩
  let m0 : ℤ := (-5 + x + y + z) / 4
  let m1 : ℤ := (-5 + x - y - z) / 4
  let m2 : ℤ := 5
  let m3 : ℤ := (-5 - x + y - z) / 4
  let m4 : ℤ := (-5 - x - y + z) / 4
  have hm0 : 4 * m0 = -5 + x + y + z := by omega
  have hm1 : 4 * m1 = -5 + x - y - z := by omega
  have hm3 : 4 * m3 = -5 - x + y - z := by omega
  have hm4 : 4 * m4 = -5 - x - y + z := by omega
  let v : Fin 5 → ℤ := ![(m0 + 2) / 5, (m1 + 1) / 5, 1, (m3 - 1) / 5, (m4 - 2) / 5]
  have hv0 : 5 * v 0 = m0 + 2 := by dsimp [v]; omega
  have hv1 : 5 * v 1 = m1 + 1 := by dsimp [v]; omega
  have hv2 : 5 * v 2 = m2 := by rfl
  have hv3 : 5 * v 3 = m3 - 1 := by dsimp [v]; omega
  have hv4 : 5 * v 4 = m4 - 2 := by dsimp [v]; omega
  have hsum : ∑ i : Fin 5, v i = 0 := by
    rw [Fin.sum_univ_five]
    omega
  refine ⟨v, hsum, ?_⟩
  have h10 := ten_mul_fiveCoreQuad_add_one hsum
  rw [Fin.sum_univ_five] at h10
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h10
  norm_num at h10
  have hsq : (5 * v 0 + 0 - 2) ^ 2 + (5 * v 1 + 1 - 2) ^ 2 + (5 * v 2 + 2 - 2) ^ 2 +
      (5 * v 3 + 3 - 2) ^ 2 + (5 * v 4 + 4 - 2) ^ 2 = 10 * ((n : ℤ) + 1) := by
    have h4sq : 4 * (m0 ^ 2 + m1 ^ 2 + m3 ^ 2 + m4 ^ 2) = 25 + x ^ 2 + y ^ 2 + z ^ 2 := by
      have h16 : (4 * m0) ^ 2 + (4 * m1) ^ 2 + (4 * m3) ^ 2 + (4 * m4) ^ 2 =
          4 * (25 + x ^ 2 + y ^ 2 + z ^ 2) := by
        rw [hm0, hm1, hm3, hm4]; ring
      linarith
    have hm_sum : m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2 + m4 ^ 2 = 10 * ((n : ℤ) + 1) := by
      dsimp [m2]; linarith
    have h0' : 5 * v 0 + 0 - 2 = m0 := by linarith
    have h1' : 5 * v 1 + 1 - 2 = m1 := by linarith
    have h2' : 5 * v 2 + 2 - 2 = m2 := by linarith
    have h3' : 5 * v 3 + 3 - 2 = m3 := by linarith
    have h4' : 5 * v 4 + 4 - 2 = m4 := by linarith
    rw [h0', h1', h2', h3', h4']
    exact hm_sum
  linarith

private lemma fiveCoreCount_pos (n : ℕ) : 0 < fiveCoreCount n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hpos_of_witness (v : Fin 5 → ℤ) (hv : ∑ i : Fin 5, v i = 0)
        (hq : fiveCoreQuad v = n) : 0 < fiveCoreCount n := by
      rw [fiveCoreCount_eq_card]
      have : Finite {w : Fin 5 → ℤ // (∑ i : Fin 5, w i = 0) ∧ fiveCoreQuad w = n} :=
        finite_fiveCoreQuad_fiber n
      have : Nonempty {w : Fin 5 → ℤ // (∑ i : Fin 5, w i = 0) ∧ fiveCoreQuad w = n} :=
        ⟨⟨v, hv, hq⟩⟩
      exact_mod_cast Nat.card_pos
    rcases lt_or_ge n 3 with hn3 | hn3
    · interval_cases n
      · exact hpos_of_witness ![0, 0, 0, 0, 0] (by simp [Fin.sum_univ_five])
          (by simp [fiveCoreQuad, Fin.sum_univ_five])
      · exact hpos_of_witness ![1, 0, 0, 0, -1] (by simp [Fin.sum_univ_five])
          (by simp [fiveCoreQuad, Fin.sum_univ_five])
      · exact hpos_of_witness ![1, 0, 0, -1, 0] (by simp [Fin.sum_univ_five])
          (by simp [fiveCoreQuad, Fin.sum_univ_five])
    · by_cases h5 : 5 ∣ n + 1
      · obtain ⟨k, hk⟩ := h5
        have hk1 : 1 ≤ k := by omega
        have hlt : k - 1 < n := by omega
        have heq : n = 5 * (k - 1) + 4 := by omega
        rw [heq, (fiveCoreCount_identities (k - 1)).2]
        have := ih (k - 1) hlt
        omega
      · obtain ⟨v, hv, hq⟩ := exists_fiveCoreQuad_of_not_dvd hn3 h5
        exact hpos_of_witness v hv hq

private lemma lowerDensity_ge_of_periodic {S : Set ℕ} (M : ℕ) (hM : 0 < M) (R : Finset ℕ)
    (hR : ∀ r ∈ R, r < M) (hS : ∀ n : ℕ, 0 < n → n % M ∈ R → n ∈ S) :
    (R.card : ℝ) / M ≤ S.lowerDensity := by
  have hle : ∀ᶠ b : ℕ in Filter.atTop,
      (R.card : ℝ) / M - 2 * (R.card : ℝ) / b ≤ S.partialDensity Set.univ b := by
    filter_upwards [Filter.eventually_ge_atTop (2 * M)] with b hb
    have hb_pos : 0 < b := by omega
    have hb0 : (0 : ℝ) < b := by positivity
    have hM0 : (0 : ℝ) < M := by positivity
    -- Map (j, r) ∈ Ico 1 (b / M) × R to M * j + r ∈ S ∩ Iio b.
    let T : Finset ℕ := (Finset.Ico 1 (b / M) ×ˢ R).image fun p ↦ M * p.1 + p.2
    have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ M * p.1 + p.2)
        ↑(Finset.Ico 1 (b / M) ×ˢ R) := by
      rintro ⟨j1, r1⟩ h1 ⟨j2, r2⟩ h2 heq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Ico] at h1 h2
      have hr1 := hR r1 h1.2
      have hr2 := hR r2 h2.2
      have hmod : r1 = r2 := by
        have := congrArg (· % M) heq
        simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] using this
      subst hmod
      have hj : j1 = j2 := by nlinarith
      exact Prod.ext hj rfl
    have hTsub : (T : Set ℕ) ⊆ (S ∩ Set.univ) ∩ Set.Iio b := by
      intro x hx
      simp only [T, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
        Finset.mem_Ico] at hx
      obtain ⟨⟨j, r⟩, ⟨⟨hj1, hj2⟩, hr⟩, rfl⟩ := hx
      have hrM := hR r hr
      refine ⟨⟨hS (M * j + r) (by nlinarith) ?_, trivial⟩, ?_⟩
      · rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt hrM]
      · simp only [Set.mem_Iio]
        have : M * (j + 1) ≤ M * (b / M) := Nat.mul_le_mul_left M hj2
        have := Nat.mul_div_le b M
        nlinarith
    have hcard_T : T.card = (b / M - 1) * R.card := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_product, Nat.card_Ico]
    have hncard_le : (T.card : ℝ) ≤ (((S ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) := by
      exact_mod_cast (Set.ncard_coe_finset T ▸ Set.ncard_le_ncard hTsub
        ((Set.finite_Iio b).subset Set.inter_subset_right))
    have hdenom : ((Set.univ ∩ Set.Iio b).ncard : ℝ) = b := by
      rw [Set.univ_inter, show Set.Iio b = (Finset.range b : Set ℕ) by ext x; simp,
        Set.ncard_coe_finset, Finset.card_range]
    dsimp [Set.partialDensity]
    rw [hdenom]
    have hdiv_ge : (b : ℝ) / M - 2 ≤ ((b / M - 1 : ℕ) : ℝ) := by
      have h1 : 1 ≤ b / M := (Nat.le_div_iff_mul_le hM).mpr (by omega)
      have h2 : b < M * (b / M + 1) := by
        have := Nat.div_add_mod b M
        have := Nat.mod_lt b hM
        nlinarith
      rw [Nat.cast_sub h1, Nat.cast_one]
      have h2r : (b : ℝ) < M * ((b / M : ℕ) + 1) := by exact_mod_cast h2
      have hdiv : (b : ℝ) / M < (b / M : ℕ) + 1 := (div_lt_iff₀ hM0).mpr (by linarith)
      linarith
    have hnum : (R.card : ℝ) * ((b : ℝ) / M - 2) ≤ (((S ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) := by
      calc
        (R.card : ℝ) * ((b : ℝ) / M - 2) ≤ (R.card : ℝ) * ((b / M - 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hdiv_ge (Nat.cast_nonneg _)
        _ = (T.card : ℝ) := by rw [hcard_T, Nat.cast_mul, mul_comm]
        _ ≤ (((S ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) := hncard_le
    calc
      (R.card : ℝ) / M - 2 * (R.card : ℝ) / b =
          (R.card : ℝ) * ((b : ℝ) / M - 2) / b := by field_simp
      _ ≤ (((S ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) / b := div_le_div_of_nonneg_right hnum hb0.le
  have htend : Filter.Tendsto (fun b : ℕ ↦ (R.card : ℝ) / M - 2 * (R.card : ℝ) / b)
      Filter.atTop (nhds ((R.card : ℝ) / M)) := by
    have h0 : Filter.Tendsto (fun b : ℕ ↦ 2 * (R.card : ℝ) / (b : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub h0
  rw [← htend.liminf_eq]
  exact Filter.liminf_le_liminf hle
    (Filter.isBoundedUnder_of ⟨-2 * (R.card : ℝ), fun b ↦ by
      by_cases hb : b = 0
      · subst hb
        simp only [Nat.cast_zero, div_zero, sub_zero]
        have : (0 : ℝ) ≤ (R.card : ℝ) / M := by positivity
        linarith [show (0 : ℝ) ≤ 2 * (R.card : ℝ) by positivity]
      · have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb
        have hdiv : 2 * (R.card : ℝ) / b ≤ 2 * (R.card : ℝ) :=
          div_le_self (by positivity) hb1
        have hnonneg : (0 : ℝ) ≤ (R.card : ℝ) / M := by positivity
        linarith⟩)
    (Filter.isCoboundedUnder_ge_of_le Filter.atTop fun b ↦ Set.partialDensity_le_one _ _ b)

end FiveCoreAnalogsComplete

@[expose] public section

/-- **Sign densities of the ψ-analog of the 5-core partition function.** Let
$\bar b_5(n)$ be the coefficient of $q^n$ in $\psi^5(-q^5)/\psi(-q)$, where
$\psi(q) = \sum_{n \ge 0} q^{n(n+1)/2}$, and let the lower density of a set $S$ of natural numbers
be $\liminf_{N \to \infty} |S \cap \{0, \dots, N - 1\}|/N$. The set of positive integers $n$ with
$\bar b_5(n) = 0$ has lower density at least $3/10$, the set of positive $n$ with
$\bar b_5(n) > 0$ has lower density at least $52/100$, and the set of positive $n$ with
$\bar b_5(n) < 0$ has lower density at least $1/10$.

Source: Subhajit Bandyopadhyay and Nayandeep Deka Baruah, *Arithmetic Identities for Some
Analogs of the 5-Core Partition Function*, Journal of Integer Sequences 27 (2024),
Article 24.4.5, Corollary 6 (`jis-2024-24.4.5-cor-6`). -/
public theorem psiFiveCoreAnalog_sign_densities :
    3 / 10 ≤ {n : ℕ | 0 < n ∧ psiFiveCoreAnalog n = 0}.lowerDensity ∧
      52 / 100 ≤ {n : ℕ | 0 < n ∧ 0 < psiFiveCoreAnalog n}.lowerDensity ∧
      1 / 10 ≤ {n : ℕ | 0 < n ∧ psiFiveCoreAnalog n < 0}.lowerDensity := by
  have hc_pos := FiveCoreAnalogsComplete.fiveCoreCount_pos
  refine ⟨?_, ?_, ?_⟩
  · let R : Finset ℕ := {6, 8, 15, 16, 18, 19}
    have h := FiveCoreAnalogsComplete.lowerDensity_ge_of_periodic
      (S := {n : ℕ | 0 < n ∧ psiFiveCoreAnalog n = 0}) 20 (by decide) R (by decide)
      fun n hn hr ↦ by
        refine ⟨hn, ?_⟩
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with h6 | h8 | h15 | h16 | h18 | h19
        · rw [show n = 10 * (n / 10) + 6 by omega]
          exact (psiFiveCoreAnalog_identities _).2.2.2.2.2.2.1
        · rw [show n = 10 * (n / 10) + 8 by omega]
          exact (psiFiveCoreAnalog_identities _).2.2.2.2.2.2.2.1
        · rw [show n = 20 * (n / 20) + 15 by omega]
          exact (psiFiveCoreAnalog_identities _).2.2.2.2.2.2.2.2.2.2.2.1
        · rw [show n = 10 * (n / 10) + 6 by omega]
          exact (psiFiveCoreAnalog_identities _).2.2.2.2.2.2.1
        · rw [show n = 10 * (n / 10) + 8 by omega]
          exact (psiFiveCoreAnalog_identities _).2.2.2.2.2.2.2.1
        · rw [show n = 20 * (n / 20) + 19 by omega]
          exact (psiFiveCoreAnalog_identities _).2.2.2.2.2.2.2.2.2.2.2.2
    have hcard : (R.card : ℝ) / 20 = 3 / 10 := by norm_num [R]
    linarith
  · let R : Finset ℕ := (Finset.range 100).filter fun r ↦
      r % 10 = 0 ∨ r % 10 = 1 ∨ r % 10 = 3 ∨ r % 10 = 4 ∨
      r % 50 = 2 ∨ r % 50 = 12 ∨ r % 50 = 32 ∨ r % 50 = 42 ∨
      r = 7 ∨ r = 27 ∨ r = 67 ∨ r = 87
    have h := FiveCoreAnalogsComplete.lowerDensity_ge_of_periodic
      (S := {n : ℕ | 0 < n ∧ 0 < psiFiveCoreAnalog n}) 100 (by decide) R
      (fun r hr ↦ Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
      fun n hn hr ↦ by
        refine ⟨hn, ?_⟩
        have hcond := (Finset.mem_filter.mp hr).2
        have hpos_sum (m : ℕ) (hm : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 3 ∨ m % 5 = 4) :
            0 < phiFiveCoreAnalog (2 * m + 1) + 2 * fiveCoreCount (2 * m) := by
          have hc := hc_pos (2 * m)
          rcases hm with h0 | h1 | h3 | h4
          · have ha := (phiFiveCoreAnalog_eq_fiveCoreCount (m / 5)).2.2.1
            rw [show 10 * (m / 5) + 1 = 2 * m + 1 by omega,
              show 10 * (m / 5) = 2 * m by omega] at ha
            omega
          · have ha := (phiFiveCoreAnalog_eq_fiveCoreCount (2 * (m / 5))).2.1
            rw [show 5 * (2 * (m / 5)) + 3 = 2 * m + 1 by omega,
              show 5 * (2 * (m / 5)) + 2 = 2 * m by omega] at ha
            omega
          · have ha := (phiFiveCoreAnalog_eq_fiveCoreCount (2 * (m / 5) + 1)).1
            rw [show 5 * (2 * (m / 5) + 1) + 2 = 2 * m + 1 by omega,
              show 5 * (2 * (m / 5) + 1) + 1 = 2 * m by omega] at ha
            omega
          · have ha := (phiFiveCoreAnalog_eq_fiveCoreCount (m / 5)).2.2.2.1
            rw [show 10 * (m / 5) + 9 = 2 * m + 1 by omega,
              show 10 * (m / 5) + 8 = 2 * m by omega] at ha
            omega
        rcases hcond with h0 | h1 | h3 | h4 | h50_2 | h50_12 | h50_32 | h50_42 |
            h7 | h27 | h67 | h87
        · rw [show n = 10 * (n / 10) by omega]
          have hid := (psiFiveCoreAnalog_identities (n / 10)).2.1
          have := hc_pos (10 * (n / 10) + 2); omega
        · rw [show n = 10 * (n / 10) + 1 by omega]
          have hid := (psiFiveCoreAnalog_identities (n / 10)).2.2.1
          have := hc_pos (5 * (n / 10) + 1); omega
        · rw [show n = 10 * (n / 10) + 3 by omega]
          have hid := (psiFiveCoreAnalog_identities (n / 10)).2.2.2.2.1
          have := hc_pos (5 * (n / 10) + 2); omega
        · rw [show n = 10 * (n / 10) + 4 by omega]
          have hid := (psiFiveCoreAnalog_identities (n / 10)).2.2.2.2.2.1
          have := hc_pos (10 * (n / 10) + 6); omega
        · rw [show n = 10 * (n / 10) + 2 by omega]
          have hid := (psiFiveCoreAnalog_identities (n / 10)).2.2.2.1
          have := hpos_sum (n / 10) (.inl (by omega)); omega
        · rw [show n = 10 * (n / 10) + 2 by omega]
          have hid := (psiFiveCoreAnalog_identities (n / 10)).2.2.2.1
          have := hpos_sum (n / 10) (.inr (.inl (by omega))); omega
        · rw [show n = 10 * (n / 10) + 2 by omega]
          have hid := (psiFiveCoreAnalog_identities (n / 10)).2.2.2.1
          have := hpos_sum (n / 10) (.inr (.inr (.inl (by omega)))); omega
        · rw [show n = 10 * (n / 10) + 2 by omega]
          have hid := (psiFiveCoreAnalog_identities (n / 10)).2.2.2.1
          have := hpos_sum (n / 10) (.inr (.inr (.inr (by omega)))); omega
        · rw [show n = 20 * (n / 20) + 7 by omega]
          have hid := (psiFiveCoreAnalog_identities (n / 20)).2.2.2.2.2.2.2.2.2.1
          have := hpos_sum (n / 20) (.inl (by omega)); omega
        · rw [show n = 20 * (n / 20) + 7 by omega]
          have hid := (psiFiveCoreAnalog_identities (n / 20)).2.2.2.2.2.2.2.2.2.1
          have := hpos_sum (n / 20) (.inr (.inl (by omega))); omega
        · rw [show n = 20 * (n / 20) + 7 by omega]
          have hid := (psiFiveCoreAnalog_identities (n / 20)).2.2.2.2.2.2.2.2.2.1
          have := hpos_sum (n / 20) (.inr (.inr (.inl (by omega)))); omega
        · rw [show n = 20 * (n / 20) + 7 by omega]
          have hid := (psiFiveCoreAnalog_identities (n / 20)).2.2.2.2.2.2.2.2.2.1
          have := hpos_sum (n / 20) (.inr (.inr (.inr (by omega)))); omega
    have hcard : R.card = 52 := by decide
    rw [hcard] at h
    linarith
  · let R : Finset ℕ := {5, 9}
    have h := FiveCoreAnalogsComplete.lowerDensity_ge_of_periodic
      (S := {n : ℕ | 0 < n ∧ psiFiveCoreAnalog n < 0}) 20 (by decide) R (by decide)
      fun n hn hr ↦ by
        refine ⟨hn, ?_⟩
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with h5 | h9
        · rw [show n = 20 * (n / 20) + 5 by omega]
          have hid := (psiFiveCoreAnalog_identities (n / 20)).2.2.2.2.2.2.2.2.1
          have := hc_pos (5 * (n / 20) + 1); omega
        · rw [show n = 20 * (n / 20) + 9 by omega]
          have hid := (psiFiveCoreAnalog_identities (n / 20)).2.2.2.2.2.2.2.2.2.2.1
          have := hc_pos (5 * (n / 20) + 2); omega
    have hcard : (R.card : ℝ) / 20 = 1 / 10 := by norm_num [R]
    linarith

end

end MetaMathlibExt
