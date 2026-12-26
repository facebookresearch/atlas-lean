/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import MathlibExt.Analysis.SpecialFunctions.QPochhammer
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.Ramanujan
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.PhiSqMulPhiSqTenEisenstein
public import MathlibExt.NumberTheory.QuaternaryQuadraticFormsPhiSqTwoMulPhiSqFiveEisenstein

import MathlibExt.NumberTheory.ModularForms.HeckeOperator
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanSummability
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Representation numbers of two quaternary forms

We prove `MetaMathlibExt.quaternaryRep_one_one_ten_ten_and_two_two_five_five`.
-/

open scoped ArithmeticFunction.sigma

namespace MetaMathlibExt

@[expose] public section

/-- `N(a,b,c,d;n)`: the number of integer solutions of `a x₁² + b x₂² + c x₃² + d x₄² = n`,
as a complex number. -/
local notation "𝐍" a:max b:max c:max d:max n:max =>
  ((Set.ncard (Set.ofPred fun x : Fin 4 → ℤ =>
    (a : ℤ) * x 0 ^ 2 + (b : ℤ) * x 1 ^ 2 + (c : ℤ) * x 2 ^ 2 + (d : ℤ) * x 3 ^ 2 = (n : ℤ)) :
      ℕ) : ℂ)
/-- `σ(n / k)`, which is `0` unless `k ∣ n`. -/
local notation "σdiv" k:max n:max =>
  (if k ∣ n then ((σ 1 (n / k) : ℕ) : ℂ) else 0)
/-- `f_k = (x;x)_∞` at `x = q^k`. -/
local notation "𝔣" x:max => QPochhammer.qPochhammerInfRaw x x
/-- Ramanujan's `φ(x) = f(x,x) = ∑_{n ∈ ℤ} x^{n²}`. -/
local notation "φ" x:max => ramanujanThetaRaw x x
/-- The weight-two Eisenstein series `P(x) = 1 - 24 ∑_{m ≥ 1} m x^m / (1 - x^m)`. -/
local notation "𝐏" x:max =>
  (1 - 24 * tsum fun m : ℕ => ((m + 1 : ℕ) : ℂ) * x ^ (m + 1) / (1 - x ^ (m + 1)))

section Helpers

open scoped UpperHalfPlane
open phi_sq_mul_phi_sq_ten_eisenstein
open PeriodMapPort.Internal.Regularity.M4cP1W2 (qParam_heckeDiagMatrix_smul)

local notation "𝕢" => Function.Periodic.qParam 1

private lemma thetaSquareTerm (q : ℂ) (x : ℤ) :
    ramanujanThetaTerm q q x = q ^ (x ^ 2).toNat := by
  have hnonneg (y : ℤ) : 0 ≤ y * (y + 1) := by
    rcases le_or_gt 0 y with hy | hy
    · exact mul_nonneg hy (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos hy.le (by omega)
  have hp := Int.ediv_mul_cancel (Int.even_mul_succ_self x).two_dvd
  have hm := Int.ediv_mul_cancel (Int.even_mul_pred_self x).two_dvd
  have hneg : 0 ≤ x * (x - 1) := by
    simpa only [show x * (x - 1) = -x * (-x + 1) by ring] using hnonneg (-x)
  rw [ramanujanThetaTerm, ← pow_add]
  congr 1
  apply Int.ofNat_inj.mp
  have htwo : (0 : ℤ) ≤ 2 := by decide
  rw [Nat.cast_add, Int.toNat_of_nonneg (Int.ediv_nonneg (hnonneg x) htwo),
    Int.toNat_of_nonneg (Int.ediv_nonneg hneg htwo), Int.toNat_of_nonneg (sq_nonneg x)]
  linarith only [hp, hm]

private lemma hasSum_mul_prod {α β : Type*} {f : α → ℂ} {g : β → ℂ}
    {a b : ℂ} (hf : HasSum f a) (hg : HasSum g b)
    (hf' : Summable fun i => ‖f i‖) (hg' : Summable fun i => ‖g i‖) :
    HasSum (fun p : α × β => f p.1 * g p.2) (a * b) := by
  rw [← hf.tsum_eq, ← hg.tsum_eq, tsum_mul_tsum_of_summable_norm hf' hg']
  exact (summable_mul_of_summable_norm hf' hg').hasSum

private def fourCoordinates : (Fin 4 → ℤ) ≃ (ℤ × ℤ) × (ℤ × ℤ) where
  toFun x := ((x 0, x 1), (x 2, x 3))
  invFun p := ![p.1.1, p.1.2, p.2.1, p.2.2]
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl

private lemma representationSeries (k l : ℕ) (hk : k ≠ 0) (hl : l ≠ 0)
    (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => 𝐍 k k l l n * q ^ n)
      ((φ (q ^ k)) ^ 2 * (φ (q ^ l)) ^ 2) := by
  let term (d : ℕ) (x : ℤ) := q ^ (d * (x ^ 2).toNat)
  have habs (d : ℕ) (hd : d ≠ 0) : Summable (fun x => ‖term d x‖) := by
    have h : ‖q ^ d * q ^ d‖ < 1 := by
      rw [← pow_add, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
    simpa only [term, thetaSquareTerm, pow_mul] using ramanujanTheta_summable _ _ h
  have htheta (d : ℕ) (hd : d ≠ 0) : HasSum (term d) (φ (q ^ d)) := by
    simpa only [ramanujanThetaRaw, thetaSquareTerm, pow_mul, term] using
      (habs d hd).of_norm.hasSum
  have hpair (d : ℕ) (hd : d ≠ 0) :
      HasSum (fun p : ℤ × ℤ => term d p.1 * term d p.2) ((φ (q ^ d)) ^ 2) := by
    rw [pow_two]
    exact hasSum_mul_prod (htheta d hd) (htheta d hd) (habs d hd) (habs d hd)
  have hpairAbs (d : ℕ) (hd : d ≠ 0) :
      Summable (fun p : ℤ × ℤ => ‖term d p.1 * term d p.2‖) := by
    simpa only [norm_mul] using (habs d hd).mul_norm (habs d hd)
  let degree (x : Fin 4 → ℤ) :=
    k * (x 0 ^ 2).toNat + k * (x 1 ^ 2).toNat + l * (x 2 ^ 2).toNat + l * (x 3 ^ 2).toNat
  have h := hasSum_mul_prod (hpair k hk) (hpair l hl) (hpairAbs k hk) (hpairAbs l hl)
  have hsum : HasSum (fun x => q ^ degree x) ((φ (q ^ k)) ^ 2 * (φ (q ^ l)) ^ 2) := by
    refine (fourCoordinates.hasSum_iff.mpr h).congr_fun fun x => ?_
    change q ^ degree x = (term k (x 0) * term k (x 1)) * (term l (x 2) * term l (x 3))
    simp only [degree, term, pow_add, mul_assoc]
  refine (hsum.tsum_fiberwise degree).congr_fun fun n => ?_
  have hset : degree ⁻¹' {n} =
      Set.ofPred (fun x : Fin 4 → ℤ =>
        (k : ℤ) * x 0 ^ 2 + (k : ℤ) * x 1 ^ 2 +
          (l : ℤ) * x 2 ^ 2 + (l : ℤ) * x 3 ^ 2 = (n : ℤ)) := by
    ext x
    change degree x = n ↔ _
    rw [← Int.ofNat_inj]
    push_cast [degree, Int.toNat_of_nonneg (sq_nonneg _)]
    rfl
  symm
  calc
    (∑' x : degree ⁻¹' {n}, q ^ degree x) = ∑' _ : degree ⁻¹' {n}, q ^ n := by
      exact tsum_congr fun x => congrArg (q ^ ·) x.property
    _ = _ := by rw [tsum_const, nsmul_eq_mul, hset, Nat.card_coe_set_eq]

private lemma eisensteinSeries (d : ℕ) (hd : d ≠ 0) (z : ℍ) :
    HasSum (fun n : ℕ => (if n = 0 then 1 else -24 * σdiv d n) * 𝕢 (z : ℂ) ^ n)
      (𝐏 (𝕢 (z : ℂ) ^ d)) := by
  have hbase : HasQSeries (PowerSeries.mk fun n => if n = 0 then 1 else -24 * σ 1 n)
      EisensteinSeries.E2 := fun w => by
    simpa only [PowerSeries.coeff_mk, smul_eq_mul, Function.Periodic.qParam,
      Complex.ofReal_one, div_one] using
      EisensteinSeries.hasSum_qExpansion_E2 w
  have h := hbase.expand hd z
  change HasSum _ (EisensteinSeries.E2 (ModularForm.heckeDiagMatrix d • z)) at h
  rw [← lambert_eq_e2, qParam_heckeDiagMatrix_smul hd] at h
  refine h.congr_fun fun n => ?_
  congr 1
  by_cases hdn : d ∣ n
  · obtain ⟨m, rfl⟩ := hdn
    simp [PowerSeries.coeff_expand_mul, hd]
  · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hdn]
    have hn : n ≠ 0 := fun hn => hdn (hn ▸ dvd_zero _)
    simp [hn, hdn]

private noncomputable def divisorPart (n : ℕ) : ℂ :=
  2 / 3 * σdiv 1 n - 2 / 3 * σdiv 2 n + 4 / 3 * σdiv 4 n + 10 / 3 * σdiv 5 n
    - 16 / 3 * σdiv 8 n - 10 / 3 * σdiv 10 n + 20 / 3 * σdiv 20 n - 80 / 3 * σdiv 40 n

private lemma divisorPartSeries (z : ℍ) :
    HasSum (fun n : ℕ => (if n = 0 then 1 else divisorPart n) * 𝕢 (z : ℂ) ^ n)
      (-(1 / 36) * (𝐏 (𝕢 (z : ℂ)) - 𝐏 (𝕢 (z : ℂ) ^ 2) +
        2 * 𝐏 (𝕢 (z : ℂ) ^ 4) + 5 * 𝐏 (𝕢 (z : ℂ) ^ 5) - 8 * 𝐏 (𝕢 (z : ℂ) ^ 8) -
        5 * 𝐏 (𝕢 (z : ℂ) ^ 10) + 10 * 𝐏 (𝕢 (z : ℂ) ^ 20) -
        40 * 𝐏 (𝕢 (z : ℂ) ^ 40))) := by
  have h (d : ℕ) (hd : d ≠ 0) := eisensteinSeries d hd z
  have hsum := (((((((h 1 (by decide)).sub (h 2 (by decide))).add
    ((h 4 (by decide)).mul_left 2)).add ((h 5 (by decide)).mul_left 5)).sub
    ((h 8 (by decide)).mul_left 8)).sub ((h 10 (by decide)).mul_left 5)).add
    ((h 20 (by decide)).mul_left 10)).sub ((h 40 (by decide)).mul_left 40)
  have hs := hsum.mul_left (-(1 / 36))
  simp only [pow_one] at hs
  refine hs.congr_fun fun n => ?_
  by_cases hn : n = 0
  · simp only [hn, ite_true, pow_zero, mul_one]
    norm_num
  · simp only [hn, ite_false, divisorPart]
    ring

private lemma seriesCoefficientsUnique {a b : ℕ → ℂ} {F : ℍ → ℂ}
    (ha : ∀ z : ℍ, HasSum (fun n => a n * 𝕢 (z : ℂ) ^ n) (F z))
    (hb : ∀ z : ℍ, HasSum (fun n => b n * 𝕢 (z : ℂ) ^ n) (F z)) (n : ℕ) :
    a n = b n := by
  have hz (z : ℍ) : HasSum (fun m => (a m - b m) • 𝕢 (z : ℂ) ^ m) (0 : ℂ) := by
    simpa only [smul_eq_mul, sub_mul, Pi.sub_apply, sub_self] using (ha z).sub (hb z)
  have hzero : UpperHalfPlane.cuspFunction 1 (0 : ℍ → ℂ) = 0 := by
    simp only [UpperHalfPlane.cuspFunction, Pi.zero_comp, Function.Periodic.cuspFunction_zero]
  have hh : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (0 : ℍ → ℂ)) 0 := by
    rw [hzero, Pi.zero_def]
    exact analyticAt_const
  have hc := UpperHalfPlane.qExpansion_coeff_unique (f := (0 : ℍ → ℂ)) one_pos hh hz n
  exact sub_eq_zero.mp (by simpa [UpperHalfPlane.qExpansion_zero] using hc)

end Helpers

/-- **Representation numbers of the quaternary forms $(1,1,10,10)$ and $(2,2,5,5)$.**
For a complex number $q$ write $f_k = \prod_{m \ge 1} (1 - q^{km})$. For
integers $a, b, c, d$ and $n$, let $N(a,b,c,d;n)$ be the number of $(x_1, x_2, x_3, x_4) \in
\mathbb{Z}^4$ with $a x_1^2 + b x_2^2 + c x_3^2 + d x_4^2 = n$, and let $\sigma(n/k)$ be the sum
of the positive divisors of $n/k$ if $k \mid n$ and $0$ otherwise. Let $b_1, b_2, b_3$ be sequences
of complex numbers indexed by $n \ge 0$ such that for every complex $q$ with $|q| < 1$ the
series $\sum_{n \ge 0} b_i(n) q^n$ converge, with sums $q f_2^2 f_{10}^2$, $q^2 f_4^2 f_{20}^2$
and $q^3 f_4^5 f_{10} f_{40}^2 / (f_2 f_8^2 f_{20})$ for $i = 1, 2, 3$ respectively. For
$n \ge 1$ put
$$
T(n) = \tfrac{2}{3}\sigma(n) - \tfrac{2}{3}\sigma(n/2) + \tfrac{4}{3}\sigma(n/4) +
\tfrac{10}{3}\sigma(n/5) - \tfrac{16}{3}\sigma(n/8) - \tfrac{10}{3}\sigma(n/10) +
\tfrac{20}{3}\sigma(n/20) - \tfrac{80}{3}\sigma(n/40).
$$
Then for every $n \ge 1$,
$$
N(1,1,10,10;n) = T(n) + \tfrac{10}{3} b_1(n) + \tfrac{8}{3} b_2(n) + 4b_3(n)
$$
and
$$
N(2,2,5,5;n) = T(n) - \tfrac{2}{3} b_1(n) + \tfrac{8}{3} b_2(n) - 4b_3(n).
$$

With $\eta_k = q^{k/24} f_k$, the three generating functions are the eta quotients
$\eta_2^2\eta_{10}^2$, $\eta_4^2\eta_{20}^2$ and
$\eta_4^5\eta_{10}\eta_{40}^2/(\eta_2\eta_8^2\eta_{20})$. These formulas are due to Alaca and
Altiary; Vasuki and Nagendra reprove them elementarily.

Source: K. R. Vasuki and P. Nagendra, *On Certain Quaternary Quadratic Forms*, INTEGERS 25
(2025), Article A24, Theorem 1.1 (Alaca and Altiary). -/
public theorem quaternaryRep_one_one_ten_ten_and_two_two_five_five
    (b₁ b₂ b₃ : ℕ → ℂ)
    (hb₁ : ∀ q : ℂ, ‖q‖ < 1 →
      HasSum (fun n => b₁ n * q ^ n) (q * (𝔣 (q ^ 2)) ^ 2 * (𝔣 (q ^ 10)) ^ 2))
    (hb₂ : ∀ q : ℂ, ‖q‖ < 1 →
      HasSum (fun n => b₂ n * q ^ n) (q ^ 2 * (𝔣 (q ^ 4)) ^ 2 * (𝔣 (q ^ 20)) ^ 2))
    (hb₃ : ∀ q : ℂ, ‖q‖ < 1 →
      HasSum (fun n => b₃ n * q ^ n)
        (q ^ 3 * (𝔣 (q ^ 4)) ^ 5 * 𝔣 (q ^ 10) * (𝔣 (q ^ 40)) ^ 2 /
          (𝔣 (q ^ 2) * (𝔣 (q ^ 8)) ^ 2 * 𝔣 (q ^ 20))))
    (n : ℕ) (hn : 0 < n) :
    𝐍 1 1 10 10 n =
        2 / 3 * σdiv 1 n - 2 / 3 * σdiv 2 n + 4 / 3 * σdiv 4 n + 10 / 3 * σdiv 5 n
          - 16 / 3 * σdiv 8 n - 10 / 3 * σdiv 10 n + 20 / 3 * σdiv 20 n - 80 / 3 * σdiv 40 n
          + 10 / 3 * b₁ n + 8 / 3 * b₂ n + 4 * b₃ n ∧
      𝐍 2 2 5 5 n =
        2 / 3 * σdiv 1 n - 2 / 3 * σdiv 2 n + 4 / 3 * σdiv 4 n + 10 / 3 * σdiv 5 n
          - 16 / 3 * σdiv 8 n - 10 / 3 * σdiv 10 n + 20 / 3 * σdiv 20 n - 80 / 3 * σdiv 40 n
          - 2 / 3 * b₁ n + 8 / 3 * b₂ n - 4 * b₃ n
    := by
  let correction (s t : ℂ) (m : ℕ) :=
    (if m = 0 then 1 else divisorPart m) + s * b₁ m + 8 / 3 * b₂ m + t * b₃ m
  have hq (z : UpperHalfPlane) : ‖Function.Periodic.qParam 1 (z : ℂ)‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos z.im_pos
  have h (z : UpperHalfPlane) (s t : ℂ) := (((divisorPartSeries z).add
    ((hb₁ _ (hq z)).mul_left s)).add ((hb₂ _ (hq z)).mul_left (8 / 3))).add
    ((hb₃ _ (hq z)).mul_left t)
  have h₁ (z : UpperHalfPlane) :
      HasSum (fun m => correction (10 / 3) 4 m * Function.Periodic.qParam 1 (z : ℂ) ^ m)
        ((φ (Function.Periodic.qParam 1 (z : ℂ))) ^ 2 *
          (φ (Function.Periodic.qParam 1 (z : ℂ) ^ 10)) ^ 2) := by
    convert h z (10 / 3) 4 using 1
    · funext m
      simp only [correction]
      ring
    · rw [phi_sq_mul_phi_sq_ten_eisenstein _ (hq z)]
      simp only [div_eq_mul_inv]
      ring
  have h₂ (z : UpperHalfPlane) :
      HasSum (fun m => correction (-(2 / 3)) (-4) m * Function.Periodic.qParam 1 (z : ℂ) ^ m)
        ((φ (Function.Periodic.qParam 1 (z : ℂ) ^ 2)) ^ 2 *
          (φ (Function.Periodic.qParam 1 (z : ℂ) ^ 5)) ^ 2) := by
    convert h z (-(2 / 3)) (-4) using 1
    · funext m
      simp only [correction]
      ring
    · rw [phi_sq_two_mul_phi_sq_five_eisenstein _ (hq z)]
      simp only [div_eq_mul_inv]
      ring
  have ha := seriesCoefficientsUnique (b := correction (10 / 3) 4)
    (fun z => by
      simpa only [pow_one] using
        representationSeries 1 10 (by decide) (by decide) (Function.Periodic.qParam 1 z) (hq z))
    h₁ n
  have hb := seriesCoefficientsUnique (b := correction (-(2 / 3)) (-4))
    (fun z => representationSeries 2 5 (by decide) (by decide)
      (Function.Periodic.qParam 1 z) (hq z)) h₂ n
  refine ⟨?_, ?_⟩
  · simpa only [correction, divisorPart, hn.ne', ite_false, Nat.cast_one, Nat.cast_ofNat] using ha
  · simpa only [correction, divisorPart, hn.ne', ite_false, Nat.cast_ofNat, neg_mul,
      ← sub_eq_add_neg] using hb

end

end MetaMathlibExt
