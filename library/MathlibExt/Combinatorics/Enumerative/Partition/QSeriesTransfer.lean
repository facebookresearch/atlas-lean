/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.ModularForms.QParamProduct

/-!
# Transfer of q-series identities to integer power series

An integer power series `F` represents a function `f : ℂ → ℂ` on the punctured unit disk
(`Represents F f`) if its q-expansion converges to `f` at every `q = exp (2πiτ)` with `τ` in
the upper half-plane. Representation is compatible with sums, products and powers; the
Euler products `qEulerProduct k` represent `q ↦ eulerFunction (q ^ k)`; and two power
series that represent functions agreeing on the punctured disk are equal. An identity
between products of Euler's function on the disk therefore becomes an identity of integer
power series. Euler's function does not vanish on the disk, so such identities may be
proved after clearing denominators.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

public section

namespace MetaMathlibExt.QSeriesTransfer

open UpperHalfPlane Function

local notation "𝕢" => Periodic.qParam 1

/-- An integer power series `F` represents a function `f : ℂ → ℂ` on the punctured unit
disk if for every `τ` in the upper half-plane, with `q = exp (2πiτ)`, the series
`∑ n, F.coeff n * q ^ n` sums to `f q`. -/
public def Represents (F : ℤ⟦X⟧) (f : ℂ → ℂ) : Prop :=
  ∀ τ : ℍ, HasSum (fun n : ℕ ↦ (F.coeff n : ℂ) * 𝕢 τ ^ n) (f (𝕢 τ))

/-- Let $F$ be a formal power series with integer coefficients, and for each nonnegative
integer $n$ let $F_n$ be its coefficient of degree $n$. Then $F$ represents a function
$f : \mathbb{C} \to \mathbb{C}$ if and only if, for every point $\tau$ in the upper half-plane,
setting $q = e^{2\pi i\tau}$ gives the unconditionally convergent sum
$\sum_{n=0}^{\infty} F_n q^n = f(q)$. -/
public lemma represents_iff {F : ℤ⟦X⟧} {f : ℂ → ℂ} :
    Represents F f ↔ ∀ τ : ℍ, HasSum (fun n : ℕ ↦ (F.coeff n : ℂ) * 𝕢 τ ^ n) (f (𝕢 τ)) :=
  Iff.rfl

/-- Products of power series represent products of functions. -/
public lemma Represents.mul {F G : ℤ⟦X⟧} {f g : ℂ → ℂ}
    (hf : Represents F f) (hg : Represents G g) :
    Represents (F * G) (fun q ↦ f q * g q) := by
  intro τ
  let ι := Int.castRingHom ℂ
  simpa [← map_mul, coeff_map, ι] using
    ModularCurve.hasSum_qParam_mul 1 one_pos (map ι F) (map ι G)
      (fun z ↦ f (𝕢 z)) (fun z ↦ g (𝕢 z))
      (by simpa [coeff_map, ι, Represents] using hf)
      (by simpa [coeff_map, ι, Represents] using hg) τ

/-- Sums of power series represent sums of functions. -/
public lemma Represents.add {F G : ℤ⟦X⟧} {f g : ℂ → ℂ}
    (hf : Represents F f) (hg : Represents G g) :
    Represents (F + G) (fun q ↦ f q + g q) := by
  intro τ
  simpa [add_mul] using (hf τ).add (hg τ)

/-- The constant power series `c` represents the constant function `c`. -/
public lemma represents_const (c : ℤ) : Represents (C c) (fun _ ↦ (c : ℂ)) := by
  intro τ
  refine (hasSum_ite_eq (0 : ℕ) (c : ℂ)).congr_fun fun n ↦ ?_
  rw [coeff_C]
  split_ifs with h <;> simp_all

/-- The power series `X` represents the identity function. -/
public lemma represents_X : Represents X id := by
  intro τ
  simpa +contextual [coeff_X, apply_ite, ite_mul] using hasSum_ite_eq (1 : ℕ) (𝕢 τ)

/-- Powers of power series represent powers of functions. -/
public lemma Represents.pow {F : ℤ⟦X⟧} {f : ℂ → ℂ} (hf : Represents F f) (n : ℕ) :
    Represents (F ^ n) (fun q ↦ f q ^ n) := by
  induction n with
  | zero => simpa using represents_const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

/-- For `k ≠ 0`, the Euler product `qEulerProduct k = ∏ m ≥ 1, (1 - X ^ (k * m))`
represents `q ↦ eulerFunction (q ^ k)`. -/
public lemma represents_euler (k : ℕ) (hk : k ≠ 0) :
    Represents (qEulerProduct k) (fun q ↦ eulerFunction (q ^ k)) := by
  rw [qEulerProduct_eq_expand k hk]
  intro τ
  have lt1 : ‖𝕢 τ‖ < 1 := Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have hk1 : ‖𝕢 τ ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) lt1 hk
  have inj : Function.Injective (k * ·) := mul_right_injective₀ hk
  apply (inj.hasSum_iff ?_).mp
  · refine (hasSum_eulerFunction_pentagonalSeries hk1).congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, coeff_expand_mul, pow_mul]
    congr 1
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨m, rfl⟩ := hn
      simp [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
    · simp [coeff_pentagonalSeries_eq_zero _ hn]
  · intro n hn
    have hd : ¬ k ∣ n := by simpa [dvd_def, eq_comm] using hn
    simp [coeff_expand_of_not_dvd _ _ _ hd]

/-- Two functions represented by equal series agree throughout the punctured unit disc. -/
public lemma Represents.eval_eq {F G : ℤ⟦X⟧} {f g : ℂ → ℂ} (hf : Represents F f)
    (hg : Represents G g) (he : F = G) {q : ℂ} (hq : q ≠ 0) (h : ‖q‖ < 1) : f q = g q := by
  subst G
  let τ : ℍ := ⟨Periodic.invQParam 1 q, Periodic.im_invQParam_pos_of_norm_lt_one one_pos h hq⟩
  have hτ : 𝕢 τ = q := Periodic.qParam_right_inv one_ne_zero hq
  simpa only [hτ] using (hf τ).unique (hg τ)

/-- Two integer power series that represent functions agreeing on the punctured unit disk
are equal. -/
public lemma Represents.eq_of_eval {F G : ℤ⟦X⟧} {f g : ℂ → ℂ}
    (hf : Represents F f) (hg : Represents G g)
    (heq : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → f q = g q) : F = G := by
  have hzero : cuspFunction 1 (0 : ℍ → ℂ) = 0 := by
    simp [cuspFunction, Pi.zero_comp, Periodic.cuspFunction_zero]
  have han : AnalyticAt ℂ (cuspFunction 1 (0 : ℍ → ℂ)) 0 := hzero ▸ analyticAt_const
  let c (m : ℕ) : ℂ := (F.coeff m : ℂ) - G.coeff m
  have hh := hasFPowerSeriesOnBall_cuspFunction (c := c) one_pos han (fun τ ↦ by
    have he := heq _ (Periodic.qParam_ne_zero _) (Periodic.norm_qParam_lt_one one_pos τ.im_pos)
    simpa [c, smul_eq_mul, sub_mul, he] using (hf τ).sub (hg τ))
  rw [hzero] at hh
  have hz := hh.hasFPowerSeriesAt.eq_zero_of_eventually (Filter.EventuallyEq.refl _ _)
  apply PowerSeries.ext
  intro n
  have hc := (FormalMultilinearSeries.ofScalars_eq_zero (E := ℂ) (c := c) n).mp
    (congrFun hz n)
  simpa [c, sub_eq_zero] using hc

/-- Two integer power series that represent functions agreeing on the unit disk are equal:
`Represents.eq_of_eval` with a hypothesis that also covers `q = 0`. -/
public lemma Represents.eq_of_eval' {F G : ℤ⟦X⟧} {f g : ℂ → ℂ}
    (hf : Represents F f) (hg : Represents G g)
    (heq : ∀ q : ℂ, ‖q‖ < 1 → f q = g q) : F = G :=
  hf.eq_of_eval hg fun q _ hq ↦ heq q hq

/-- Euler's function `∏ n ≥ 1, (1 - q ^ n)` does not vanish on the open unit disk. -/
public lemma eulerFunction_ne_zero {q : ℂ} (h : ‖q‖ < 1) : eulerFunction q ≠ 0 := by
  rw [eulerFunction_eq_tprod h]
  simp_rw [sub_eq_add_neg]
  apply tprod_one_add_ne_zero_of_summable
  · intro n he
    have he' : q ^ (n + 1) = 1 := by linear_combination -he
    have := pow_lt_one₀ (norm_nonneg q) h (Nat.succ_ne_zero n)
    rwa [← norm_pow, he', norm_one, lt_self_iff_false] at this
  · simpa [pow_succ, norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg q) h).mul_right ‖q‖

end MetaMathlibExt.QSeriesTransfer

end
