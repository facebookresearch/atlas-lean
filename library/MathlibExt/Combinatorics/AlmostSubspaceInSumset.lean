/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import MathlibExt.Probability.Concentration.HoeffdingPi
import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Almost subspaces in binary sumsets

For a subset of density `α > 0` in a finite binary vector space and `0 < ε < 1`,
`MathlibExt.Combinatorics.AlmostSubspaceInSumsetWanted.conjecture_holds` gives a subspace
on which the sumset has density at least `1 - ε`. Its codimension is at most
`10 ^ 23 * (Real.log (ε⁻¹ * α⁻¹) + 1) ^ 9`.

Reference: Zander Kelley and Raghu Meka, Strong bounds for 3-progressions, FOCS 2023,
arXiv:2302.05537, Lemma 1.5.


## Attribution
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AIM-COMBINATORICS-0031`), CC BY 4.0. Source: AIM Problem Lists, Additive combinatorics and its
applications, item 2.5, <http://aimpl.org/addcombapp/2/>.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.AlmostSubspaceInSumsetWanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AIM-COMBINATORICS-0031`), CC BY 4.0. Source: AIM Problem Lists, Additive combinatorics and its
applications, item 2.5, <http://aimpl.org/addcombapp/2/>. -/

open scoped BigOperators

/-- **Almost-subspace-in-$A + A$ conjecture.** The statement that there are real constants $C > 0$
and $E > 0$ such that for every $n \in \mathbb{N}$, every set $A \subseteq \mathbb{F}_2^n$ and all
real numbers $\alpha$ and $\varepsilon$ with $\alpha > 0$, $0 < \varepsilon < 1$ and
$|A| / 2^n = \alpha$, there is an additive subgroup $V$ of $\mathbb{F}_2^n$ whose codimension
$\log_2(2^n / |V|)$ is at most $C \, (\log(\varepsilon^{-1} \alpha^{-1}) + 1)^E$ and which
satisfies $|V \cap (A + A)| \ge (1 - \varepsilon) |V|$. Here $A + A = \{a + b : a, b \in A\}$ and
$\log$ is the natural logarithm; the constants $C$ and $E$ express the source's codimension bound
$\log^{O(1)}(\varepsilon^{-1} \alpha^{-1})$.

Source: cites [AIM-COMBINATORICS-0031], aim-combinatorics-notes.json notes[30]. -/
def conjecture : Prop :=
  ∃ (C E : ℝ), 0 < C ∧ 0 < E ∧
    ∀ (n : ℕ) (A : Finset (Fin n → ZMod 2)) (α ε : ℝ),
      0 < α → 0 < ε → ε < 1 →
      (A.card : ℝ) / 2 ^ n = α →
      ∃ V : AddSubgroup (Fin n → ZMod 2),
        Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) / (V.carrier.ncard : ℝ)) ≤
          C * (Real.log (ε⁻¹ * α⁻¹) + 1) ^ E ∧
        ((V.carrier ∩ {x | ∃ a ∈ A, ∃ b ∈ A, a + b = x}).ncard : ℝ) ≥
          (1 - ε) * (V.carrier.ncard : ℝ)

section

open Finset
open scoped Pointwise

universe u

variable {G : Type*} [Fintype G]

private noncomputable def density (A : Finset G) : ℝ :=
  A.card / Fintype.card G

private lemma density_nonneg (A : Finset G) : 0 ≤ density A := by
  unfold density
  positivity

private lemma density_le_one [Nonempty G] (A : Finset G) : density A ≤ 1 := by
  unfold density
  exact (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).2 (by exact_mod_cast card_le_univ A)

private noncomputable def ind (A : Finset G) (x : G) : ℝ :=
  open scoped Classical in if x ∈ A then 1 else 0

private lemma expect_ind_mul (A : Finset G) (f : G → ℝ) :
    (𝔼 x, ind A x * f x) = density A * (𝔼 x ∈ A, f x) := by
  classical
  obtain rfl | hA := A.eq_empty_or_nonempty
  · simp [ind, density]
  · have hc : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_ne_zero
    simp only [expect_eq_sum_div_card, ind, density, ite_mul, one_mul, zero_mul, ← sum_filter,
      filter_mem_eq_inter, univ_inter, card_univ]
    field_simp

private lemma expect_ind (A : Finset G) : (𝔼 x, ind A x) = density A := by
  have h := expect_ind_mul A (fun _ => 1)
  obtain rfl | hA := A.eq_empty_or_nonempty
  · simp [ind, density]
  · simpa [Finset.expect_const hA] using h

omit [Fintype G] in
private lemma ind_bounds (A : Finset G) (x : G) : 0 ≤ ind A x ∧ ind A x ≤ 1 := by
  classical
  unfold ind
  split_ifs <;> norm_num

variable [AddCommGroup G]

omit [Fintype G] in
private lemma add_cancel_binary (h₂ : ∀ a : G, a + a = 0) (a b : G) :
    a + (a + b) = b := by rw [← add_assoc, h₂, zero_add]

private lemma expect_translate (f : G → ℝ) (t : G) :
    (𝔼 x, f (t + x)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addLeft t) _ _ fun _ => rfl

private noncomputable def corr (f : G → ℝ) (x : G) : ℝ :=
  𝔼 y, f y * f (x + y)

private lemma expect_prod_tuple {X : Type*} [Fintype X] (k : ℕ) (f : X → ℝ) :
    (𝔼 z : Fin k → X, ∏ i, f (z i)) = (𝔼 x, f x) ^ k := by
  simp_rw [Fintype.expect_eq_sum_div_card, ← Fintype.prod_sum, prod_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_pow]

private lemma expect_corr_pow_mul (h₂ : ∀ a : G, a + a = 0) (f : G → ℝ)
    (w : G → ℝ) (k : ℕ) :
    (𝔼 x, corr f x ^ k * w x) =
      𝔼 z : Fin k → G, 𝔼 a : G, 𝔼 b : G,
        (∏ i, f (a + z i)) * (∏ i, f (b + z i)) * w (a + b) := by
  simp_rw [corr, ← expect_prod_tuple, expect_mul, prod_mul_distrib]
  rw [Finset.expect_comm]
  calc
    (𝔼 z : Fin k → G, 𝔼 x : G, (∏ i, f (z i)) * (∏ i, f (x + z i)) * w x) =
        𝔼 a : G, 𝔼 z : Fin k → G, 𝔼 x : G,
          (∏ i, f (z i)) * (∏ i, f (x + z i)) * w x := by
      rw [Fintype.expect_const]
    _ = 𝔼 a : G, 𝔼 z : Fin k → G, 𝔼 b : G,
        (∏ i, f (z i)) * (∏ i, f ((a + b) + z i)) * w (a + b) := by
      exact Finset.expect_congr rfl fun a _ =>
        Finset.expect_congr rfl fun z _ => (expect_translate _ a).symm
    _ = 𝔼 a : G, 𝔼 z : Fin k → G, 𝔼 b : G,
        (∏ i, f (a + z i)) * (∏ i, f (b + z i)) * w (a + b) := by
      refine Finset.expect_congr rfl fun a _ => ?_
      let t : Fin k → G := fun _ => a
      refine (expect_translate _ t).symm.trans ?_
      refine Finset.expect_congr rfl fun z _ => Finset.expect_congr rfl fun b _ => ?_
      have hc (v : G) : (a + b) + (a + v) = b + v := by
        rw [add_comm a b, add_assoc, add_cancel_binary h₂]
      simp [t, hc]
    _ = _ := Finset.expect_comm _ _ _

private lemma expect_corr_pow_nonneg (h₂ : ∀ a : G, a + a = 0) (f : G → ℝ) (k : ℕ) :
    0 ≤ 𝔼 x, corr f x ^ k := by
  simpa only [mul_one] using
    (expect_corr_pow_mul h₂ f (fun _ => 1) k).ge.trans' (by
      simp only [mul_one, ← Finset.expect_mul, ← Finset.mul_expect]
      exact Finset.expect_nonneg fun z _ => mul_self_nonneg _)

private noncomputable def correlation (A : Finset G) (x : G) : ℝ :=
  corr (ind A) x / density A ^ 2

private lemma correlation_nonneg (A : Finset G) (x : G) : 0 ≤ correlation A x :=
  div_nonneg (Finset.expect_nonneg fun y _ =>
    mul_nonneg (ind_bounds A y).1 (ind_bounds A (x + y)).1) (sq_nonneg _)

private lemma correlation_sub_one (A : Finset G) (hA : 0 < density A) (x : G) :
    correlation A x - 1 = corr (fun z => ind A z / density A - 1) x := by
  have hshift : (𝔼 y, ind A (x + y)) = density A :=
    (expect_translate _ _).trans (expect_ind A)
  simp only [corr, correlation, div_mul_div_comm, sub_mul, mul_sub, mul_one, one_mul]
  simp only [Finset.expect_sub_distrib, Fintype.expect_const]
  simp only [← Finset.expect_div, expect_ind A, hshift]
  field_simp
  ring

-- Missing sums contribute to the negative tail of the centered autocorrelation. Its odd
-- moments are nonnegative, so the positive tail must compensate.
private lemma moment_large (h₂ : ∀ a : G, a + a = 0) (A D : Finset G)
    (hA : 0 < density A) {e k : ℕ} (hek : e ≤ k) (hk : Odd k)
    (hD : ((2 : ℝ) ^ e)⁻¹ ≤ density D) (hzero : ∀ x ∈ D, correlation A x = 0) :
    (2 : ℝ) ^ k ≤ 𝔼 x, correlation A x ^ (2 * k) := by
  classical
  have hm : 0 ≤ 𝔼 x, (correlation A x - 1) ^ k := by
    simpa only [correlation_sub_one A hA] using
      expect_corr_pow_nonneg h₂ (fun z => ind A z / density A - 1) k
  have hpoint (x : G) :
      (4 : ℝ) ^ k * ((correlation A x - 1) ^ k + ind D x) ≤
        correlation A x ^ (2 * k) := by
    by_cases hx : x ∈ D
    · simp [hzero x hx, ind, hx, hk.neg_one_pow]
    rw [ind, ite_eq_right hx, add_zero, ← mul_pow, pow_mul]
    have hn := correlation_nonneg A x
    by_cases h : 0 ≤ 4 * (correlation A x - 1)
    · apply pow_le_pow_left₀ h
      nlinarith [sq_nonneg (correlation A x - 2)]
    · exact (le_of_lt (hk.pow_neg (lt_of_not_ge h))).trans (pow_nonneg (sq_nonneg _) _)
  have h := Finset.expect_le_expect fun x (_ : x ∈ (univ : Finset G)) => hpoint x
  rw [← Finset.mul_expect, Finset.expect_add_distrib, expect_ind] at h
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left hm) (by positivity)).trans h)
  calc
    (2 : ℝ) ^ k = 4 ^ k * (2 ^ k)⁻¹ := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, two_mul, pow_add]
      field_simp
    _ ≤ 4 ^ k * density D := by
      gcongr
      exact (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hek)).trans hD

private noncomputable def common (A : Finset G) {k : ℕ} (z : Fin k → G) : Finset G :=
  open scoped Classical in univ.filter fun x => ∀ i, x + z i ∈ A

private lemma prod_ind_eq (A : Finset G) {k : ℕ} (z : Fin k → G) (x : G) :
    (∏ i, ind A (x + z i)) = ind (common A z) x := by
  classical
  by_cases h : ∀ i, x + z i ∈ A
  · simp [ind, common, h]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hz : ind A (x + z i) = 0 := by simp [ind, hi]
    rw [Finset.prod_eq_zero (mem_univ i) hz]
    simp [ind, common, show ¬ ∀ j, x + z j ∈ A from fun h => hi (h i)]

private noncomputable def pairMean (B : Finset G) (h : G → ℝ) (x : G) : ℝ :=
  𝔼 a ∈ B, 𝔼 b ∈ B, h (x + a + b)

private lemma expect_common_score (h₂ : ∀ a : G, a + a = 0) (A : Finset G)
    (w : G → ℝ) (q : ℕ) :
    (𝔼 x, corr (ind A) x ^ q * w x) =
      𝔼 z : Fin q → G, density (common A z) ^ 2 * pairMean (common A z) w 0 := by
  rw [expect_corr_pow_mul h₂]
  simp only [prod_ind_eq, pairMean, zero_add]
  refine Finset.expect_congr rfl fun z _ => ?_
  let C := common A z
  have h (a : G) : (𝔼 b, ind C a * ind C b * w (a + b)) =
      density C * (ind C a * (𝔼 b ∈ C, w (a + b))) := by
    simp_rw [mul_assoc, ← Finset.mul_expect, expect_ind_mul]
    ring
  change (𝔼 a, 𝔼 b, ind C a * ind C b * w (a + b)) = _
  simp_rw [h, ← Finset.mul_expect, expect_ind_mul, pow_two, mul_assoc]
  rfl

-- Intersections of independent translates give a mixture of pair distributions weighted
-- by a high moment of the autocorrelation.
private lemma sift (h₂ : ∀ a : G, a + a = 0) (A D : Finset G)
    (hA : 0 < density A) {e : ℕ} (hD : ((2 : ℝ) ^ e)⁻¹ ≤ density D)
    (hzero : ∀ x ∈ D, correlation A x = 0) :
    ∃ B : Finset G, density A ^ (4 * (2 * (e + 32) + 1)) / 200 ≤ density B ∧
      99 / 100 ≤ pairMean B (fun x => if 5 / 4 < correlation A x then 1 else 0) 0 := by
  classical
  let k := 2 * (e + 32) + 1
  let w : G → ℝ := fun x => if 5 / 4 < correlation A x then 1 else 0
  have hN := moment_large h₂ A D hA (show e ≤ k by dsimp [k]; omega)
    (show Odd k from ⟨e + 32, by rfl⟩) hD hzero
  have hscore :
      (1 / 200 : ℝ) ≤ 𝔼 x, correlation A x ^ (2 * k) * (w x - 99 / 100) := by
    have hpoint (x : G) :
        correlation A x ^ (2 * k) / 100 - (5 / 4 : ℝ) ^ (2 * k) ≤
          correlation A x ^ (2 * k) * (w x - 99 / 100) := by
      by_cases hx : 5 / 4 < correlation A x
      · rw [show w x = 1 by simp [w, hx]]
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 4) (2 * k)]
      · rw [show w x = 0 by simp [w, hx]]
        have h := pow_le_pow_left₀ (correlation_nonneg A x) (le_of_not_gt hx) (2 * k)
        linarith
    have h := Finset.expect_le_expect fun x (_ : x ∈ (univ : Finset G)) => hpoint x
    rw [Finset.expect_sub_distrib, ← Finset.expect_div, Fintype.expect_const] at h
    have hsmall : (5 / 4 : ℝ) ^ (2 * k) ≤ 2 ^ k / 200 := by
      rw [pow_mul, le_div_iff₀ (by norm_num : (0 : ℝ) < 200)]
      have hk32 : 32 ≤ k := by dsimp [k]; omega
      have hg : (25 / 32 : ℝ) ^ k ≤ 1 / 200 := by
        calc
          _ ≤ (25 / 32 : ℝ) ^ 32 := by
            rw [← Nat.sub_add_cancel hk32, pow_add]
            exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
          _ ≤ _ := by norm_num
      have he : ((5 / 4 : ℝ) ^ 2) ^ k = (25 / 32 : ℝ) ^ k * 2 ^ k := by
        rw [← mul_pow]
        norm_num
      rw [he]
      linarith only [mul_le_mul_of_nonneg_right hg (show 0 ≤ (2 : ℝ) ^ k by positivity)]
    have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    linarith
  have hraw := mul_le_mul_of_nonneg_left hscore
    (pow_nonneg (sq_nonneg (density A)) (2 * k))
  rw [Finset.mul_expect] at hraw
  simp_rw [correlation, div_pow, ← mul_assoc,
    mul_div_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ hA.ne'))] at hraw
  rw [expect_common_score h₂, ← pow_mul] at hraw
  obtain ⟨z, -, hz⟩ := Finset.exists_le_of_le_expect univ_nonempty hraw
  have hp : 0 < (density A ^ (2 * (2 * k))) * (1 / 200 : ℝ) := by positivity
  have hzpos := hp.trans_le hz
  have hb : 0 < density (common A z) := by
    by_contra! hb
    have h0 := le_antisymm hb (density_nonneg _)
    simp [h0] at hzpos
  have hBn : (common A z).Nonempty := by
    by_contra! h
    simp [h, density] at hb
  have hexp : pairMean (common A z) (fun x => w x - 99 / 100) 0 =
      pairMean (common A z) w 0 - 99 / 100 := by
    simp [pairMean, Finset.expect_sub_distrib, Finset.expect_const hBn]
  rw [hexp] at hz hzpos
  have hw : pairMean (common A z) w 0 ≤ 1 := by
    unfold pairMean
    apply Finset.expect_le hBn
    intro a _
    apply Finset.expect_le hBn
    intro b _
    unfold w
    split_ifs <;> norm_num
  refine ⟨common A z, ?_, by linarith [(mul_pos_iff_of_pos_left (sq_pos_of_pos hb)).mp hzpos]⟩
  have hsq : density (common A z) ^ 2 ≤ density (common A z) := by
    have h := density_le_one (common A z)
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr h)]
  have hle : density (common A z) ^ 2 * (pairMean (common A z) w 0 - 99 / 100) ≤
      density (common A z) ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) (by linarith)
  have hpow : 2 * (2 * k) = 4 * k := by omega
  rw [hpow] at hz
  exact (by simpa only [div_eq_mul_inv, one_div, one_mul, k] using hz.trans (hle.trans hsq))

private lemma expect_mem_type {Y : Type*} (S : Finset Y) (f : Y → ℝ) :
    (𝔼 a : S, f a) = 𝔼 a ∈ S, f a := by
  simp [Finset.expect_eq_sum_div_card, Finset.sum_attach]

open MeasureTheory ProbabilityTheory in
private lemma sample_tail {Y : Type*} [Fintype Y] [Nonempty Y] {m : ℕ} (hm : 0 < m)
    (f : Y → ℝ) (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    (𝔼 t : Fin m → Y, if τ ≤ |(𝔼 i, f (t i)) - 𝔼 y, f y| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-2 * m * τ ^ 2) := by
  classical
  let measSpaceY : MeasurableSpace Y := ⊤
  let measY : DiscreteMeasurableSpace Y := ⟨fun _ => trivial⟩
  let μ := (PMF.uniformFintype Y).toMeasure
  let D : Finset (Fin m → Y) := univ.filter fun t => τ ≤ |(𝔼 i, f (t i)) - 𝔼 y, f y|
  have hprod : (Measure.pi fun _ : Fin m => μ) =
      (PMF.uniformFintype (Fin m → Y)).toMeasure := by
    apply Measure.ext_of_singleton
    intro t
    rw [Measure.pi_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp [μ, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), ENNReal.inv_pow]
  have hint : (∫ y, f y ∂μ) = 𝔼 y, f y := by
    simp [μ, PMF.integral_eq_tsum _ _ Integrable.of_finite, tsum_fintype,
      Fintype.expect_eq_sum_div_card, ← Finset.mul_sum, div_eq_inv_mul, ENNReal.toReal_inv]
  have hmeas : Measurable f := measurable_of_finite f
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := measure_pi_le_abs_sum_sub_integral_le (μ := μ) hmeas hf (univ : Finset (Fin m))
    (t := τ * m) (mul_nonneg hτ hm'.le)
  have hset : {t : Fin m → Y | τ * m ≤ |∑ i, (f (t i) - ∫ y, f y ∂μ)|} =
      (D : Set (Fin m → Y)) := by
    ext t
    simp only [D, Set.mem_ofPred_eq, Finset.mem_coe, mem_filter, mem_univ, true_and, hint,
      Fintype.expect_eq_sum_div_card, Fintype.card_fin, sum_sub_distrib, sum_const, card_univ,
      nsmul_eq_mul]
    rw [show (∑ i, f (t i)) / (m : ℝ) - (∑ y, f y) / Fintype.card Y =
      ((∑ i, f (t i)) - (m : ℝ) * ((∑ y, f y) / Fintype.card Y)) / (m : ℝ) by
        field_simp, abs_div, abs_of_pos hm', le_div_iff₀ hm']
  rw [hprod, hset, PMF.toMeasure_uniformFintype_apply _ D.measurableSet] at h
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) h
  rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hr
  have he : -2 * (τ * ↑m) ^ 2 / ((↑(univ : Finset (Fin m)).card : ℝ) * (1 - 0) ^ 2) =
      -2 * ↑m * τ ^ 2 := by
    simp only [card_univ, Fintype.card_fin, sub_zero, one_pow, mul_one]
    field_simp
  rw [he] at hr
  have hD : (fun t => if τ ≤ |(𝔼 i, f (t i)) - 𝔼 y, f y| then (1 : ℝ) else 0) = ind D := by
    ext t
    simp [ind, D]
  have hc : Fintype.card ↥(D : Set (Fin m → Y)) = D.card := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  simpa only [hc, hD, expect_ind, density, ENNReal.toReal_natCast, ENNReal.toReal_ofNat] using hr

private noncomputable def sampleMean {m : ℕ} (t : Fin m → G) (h : G → ℝ) (x : G) : ℝ :=
  𝔼 i, h (x + t i)

private noncomputable def setMean (B : Finset G) (h : G → ℝ) (x : G) : ℝ :=
  𝔼 b ∈ B, h (x + b)

private noncomputable def deviations (B : Finset G) (h : G → ℝ) {m : ℕ}
    (t : Fin m → G) (τ : ℝ) : Finset G :=
  open scoped Classical in univ.filter fun x => τ ≤ |sampleMean t h x - setMean B h x|

private lemma expect_deviations (B : Finset G) (hB : B.Nonempty) (h : G → ℝ)
    (hh : ∀ y, h y ∈ Set.Icc (0 : ℝ) 1) {m : ℕ} (hm : 0 < m) {τ : ℝ} (hτ : 0 ≤ τ) :
    (𝔼 t : Fin m → B, density (deviations B h (fun i => (t i).val) τ)) ≤
      2 * Real.exp (-2 * m * τ ^ 2) := by
  classical
  let nonemptyB : Nonempty B := ⟨⟨hB.choose, hB.choose_spec⟩⟩
  simp_rw [← expect_ind]
  rw [Finset.expect_comm]
  refine Finset.expect_le univ_nonempty fun x _ => ?_
  have ht := sample_tail hm (fun b : B => h (x + b.val)) (fun b => hh _) hτ
  rw [expect_mem_type B (fun b => h (x + b))] at ht
  simpa only [deviations, ind, mem_filter, mem_univ, true_and, setMean, sampleMean] using ht

private lemma expect_restricted_translate (B : Finset G) (t : G) (f : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    density B * (𝔼 b ∈ B, f (t + b)) ≤ 𝔼 x, f x := by
  rw [← expect_ind_mul, ← expect_translate f t]
  exact Finset.expect_le_expect fun x _ =>
    mul_le_of_le_one_left (hf _) (ind_bounds B x).2

private lemma sample_bound (B : Finset G) (hB : B.Nonempty)
    (h : G → ℝ) (hh : ∀ y, h y ∈ Set.Icc (0 : ℝ) 1) {m : ℕ}
    (hm : 0 < m) {τ : ℝ} (hτ : 0 ≤ τ) (t : Fin m → G)
    (ht : density (deviations B h t τ) ≤ τ * density B) (z : G) :
    (𝔼 b ∈ B, |sampleMean t h (z + b) - setMean B h (z + b)|) ≤ 2 * τ := by
  classical
  let nonemptyM : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hd : 0 < density B := by
    unfold density
    positivity
  have hpoint (x : G) :
      |sampleMean t h x - setMean B h x| ≤ τ + ind (deviations B h t τ) x := by
    by_cases hx : x ∈ deviations B h t τ
    · have hs : sampleMean t h x ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨Finset.expect_nonneg fun i _ => (hh _).1,
          Finset.expect_le univ_nonempty fun i _ => (hh _).2⟩
      have hb : setMean B h x ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨Finset.expect_nonneg fun b _ => (hh _).1, Finset.expect_le hB fun b _ => (hh _).2⟩
      rw [ind, ite_eq_left hx, abs_le]
      constructor <;> linarith [hs.1, hs.2, hb.1, hb.2]
    · rw [ind, ite_eq_right hx, add_zero]
      exact (not_le.mp (fun h => hx (mem_filter.mpr ⟨mem_univ _, h⟩))).le
  have hu := Finset.expect_le_expect fun b (_ : b ∈ B) => hpoint (z + b)
  rw [Finset.expect_add_distrib, Finset.expect_const hB] at hu
  have hv := expect_restricted_translate B z (ind (deviations B h t τ))
    (fun x => (ind_bounds _ _).1)
  rw [expect_ind] at hv
  have hw := (le_div_iff₀ hd).2 ((mul_comm _ _).le.trans (hv.trans ht))
  rw [mul_div_cancel_right₀ _ hd.ne'] at hw
  linarith

set_option maxHeartbeats 600000 in
-- Counting the translates involves averages on several nested finite types.
private lemma good_tuples (h₂ : ∀ a : G, a + a = 0) (B : Finset G) (hB : B.Nonempty) (h : G → ℝ)
    (hh : ∀ y, h y ∈ Set.Icc (0 : ℝ) 1) {m : ℕ} (hm : 0 < m) {τ : ℝ} (hτ : 0 < τ)
    (ht : 2 * Real.exp (-2 * m * τ ^ 2) ≤ τ * density B / 2) :
    ∃ X : Finset G, density B ^ m / 2 ≤ density X ∧
      ∀ x ∈ X, ∀ y ∈ X, ∀ z, |pairMean B h (z + x + y) - pairMean B h z| ≤ 4 * τ := by
  classical
  let nonemptyB : Nonempty B := ⟨⟨hB.choose, hB.choose_spec⟩⟩
  let bad : Finset (Fin m → B) := univ.filter fun t =>
    τ * density B < density (deviations B h (fun i => (t i).val) τ)
  let e : (Fin m → B) ↪ (Fin m → G) :=
    ⟨fun t i => (t i).val, fun a b h => funext fun i => Subtype.ext (congrFun h i)⟩
  let good : Finset (Fin m → G) := (univ \ bad).map e
  have hpos : 0 < τ * density B := by
    apply mul_pos hτ
    unfold density
    positivity
  have hbad : density bad ≤ 1 / 2 := by
    have hp (t : Fin m → B) : τ * density B * ind bad t ≤
        density (deviations B h (fun i => (t i).val) τ) := by
      unfold ind
      split_ifs with hmem
      · simpa [bad] using (mem_filter.mp hmem).2.le
      · simpa using density_nonneg (deviations B h (fun i => (t i).val) τ)
    have hv := Finset.expect_le_expect fun t (_ : t ∈ (univ : Finset (Fin m → B))) => hp t
    rw [← Finset.mul_expect, expect_ind] at hv
    have hb := hv.trans ((expect_deviations B hB h hh hm hτ.le).trans ht)
    exact (mul_le_mul_iff_right₀ hpos).mp (by linarith only [hb])
  have hgood : density B ^ m / 2 ≤ density good := by
    have hcard : good.card + bad.card = Fintype.card (Fin m → B) := by
      rw [Finset.card_map, Finset.card_sdiff_add_card_eq_card (subset_univ bad), card_univ]
    have hbcard : (bad.card : ℝ) ≤ (Fintype.card (Fin m → B) : ℝ) / 2 := by
      have hb' := (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp hbad
      linarith
    have hgc : ((Fintype.card (Fin m → B) : ℕ) : ℝ) / 2 ≤ good.card := by
      have hcast : (good.card : ℝ) + bad.card = Fintype.card (Fin m → B) := by exact_mod_cast hcard
      linarith
    unfold density
    rw [div_pow, div_right_comm]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow] at hgc ⊢
    exact div_le_div_of_nonneg_right hgc (by positivity)
  let shifts (t : Fin m → G) := univ.filter fun a => t + (fun _ => a) ∈ good
  have heavg : (𝔼 t, density (shifts t)) = density good := by
    calc
      (𝔼 t, density (shifts t)) = 𝔼 t, 𝔼 a : G, ind (shifts t) a := by simp only [expect_ind]
      _ = 𝔼 a : G, 𝔼 t, ind good ((fun _ => a) + t) := by
        rw [Finset.expect_comm]
        simp only [ind, shifts, mem_filter, mem_univ, true_and, add_comm]
      _ = _ := by simp_rw [expect_translate, expect_ind, Fintype.expect_const]
  obtain ⟨t, -, ht⟩ :=
    Finset.exists_le_of_le_expect univ_nonempty (hgood.trans_eq heavg.symm)
  refine ⟨shifts t, ht, ?_⟩
  have hclose (a : G) (ha : a ∈ shifts t) (z : G) :
      |pairMean B h (z + a) - 𝔼 b ∈ B, sampleMean t h (z + b)| ≤ 2 * τ := by
    have hag : t + (fun _ => a) ∈ good := (mem_filter.mp ha).2
    obtain ⟨t', ht', heq⟩ := mem_map.mp hag
    have hdev : density (deviations B h (t + (fun _ => a)) τ) ≤ τ * density B := by
      rw [← heq]
      change density (deviations B h (fun i => (t' i).val) τ) ≤ τ * density B
      exact le_of_not_gt (fun h => (mem_sdiff.mp ht').2 (mem_filter.mpr ⟨mem_univ _, h⟩))
    have hv := sample_bound B hB h hh hm hτ.le _ hdev (z + a)
    have he (b : G) : sampleMean (t + (fun _ => a)) h (z + a + b) = sampleMean t h (z + b) := by
      unfold sampleMean
      refine Finset.expect_congr rfl fun i _ => congrArg h ?_
      simp only [Pi.add_apply]
      calc z + a + b + (t i + a) = (z + b + t i) + (a + a) := by abel
           _ = _ := by rw [h₂, add_zero]
    simp_rw [he] at hv
    have hF : pairMean B h (z + a) = 𝔼 b ∈ B, setMean B h (z + a + b) := rfl
    rw [hF, ← Finset.expect_sub_distrib]
    apply (Finset.abs_expect_le _ _).trans
    convert hv using 1
    exact Finset.expect_congr rfl fun b _ => abs_sub_comm _ _
  intro x hx y hy z
  have hx' := hclose x hx (z + y)
  have hy' := hclose y hy (z + y)
  have hcancel : z + y + y = z := by rw [add_assoc, h₂, add_zero]
  rw [hcancel] at hy'
  rw [add_right_comm z x y]
  exact (abs_sub_le _ (𝔼 b ∈ B, sampleMean t h (z + y + b)) _).trans
    (by rw [abs_sub_comm _ (pairMean B h z)]; linarith)

section Fourier

variable [Module (ZMod 2) G]

private abbrev Frequency (G : Type*) [AddCommGroup G] [Module (ZMod 2) G] :=
  Module.Dual (ZMod 2) G

omit [Fintype G] in
private lemma binary (x : G) : x + x = 0 := by
  have h := add_smul (1 : ZMod 2) 1 x
  simpa [show (1 : ZMod 2) + 1 = 0 by decide] using h.symm

private noncomputable def sign (a : ZMod 2) : ℝ :=
  if a = 0 then 1 else -1

private lemma sign_mul (a b : ZMod 2) : sign (a + b) = sign a * sign b := by
  have h (x : ZMod 2) : x = 0 ∨ x = 1 := by decide +revert
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
    simp [sign, show (1 : ZMod 2) + 1 = 0 by decide]

private lemma sign_cases (a : ZMod 2) : sign a = 1 ∨ sign a = -1 := by
  unfold sign
  split_ifs <;> simp

private noncomputable def chi (r : Frequency G) (x : G) : ℝ := sign (r x)

omit [Fintype G] in
private lemma chi_add (r : Frequency G) (x y : G) : chi r (x + y) = chi r x * chi r y := by
  rw [chi, map_add, sign_mul]
  rfl

omit [Fintype G] in
private lemma chi_add_freq (r s : Frequency G) (x : G) :
    chi (r + s) x = chi r x * chi s x :=
  sign_mul (r x) (s x)

omit [Fintype G] in
private lemma chi_zero (r : Frequency G) : chi r 0 = 1 := by simp [chi, sign]

open scoped Classical in
private lemma expect_chi (r : Frequency G) :
    (𝔼 x, chi r x) = if r = 0 then 1 else 0 := by
  classical
  split_ifs with hr
  · subst r
    simp [chi, sign]
  · have hx : ∃ x, r x ≠ 0 := by
      by_contra! hx
      exact hr (LinearMap.ext hx)
    obtain ⟨x, hx⟩ := hx
    have h := expect_translate (chi r) x
    simp_rw [chi_add, ← Finset.mul_expect, show chi r x = -1 by simp [chi, sign, hx]] at h
    linarith

omit [Fintype G] in
open scoped Classical in
private lemma expect_chi_freq [Fintype (Frequency G)] (x : G) :
    (𝔼 r : Frequency G, chi r x) = if x = 0 then 1 else 0 := by
  classical
  split_ifs with hx
  · simp [hx, chi_zero]
  · obtain ⟨r, hr⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2) hx
    have h := expect_translate (fun w : Frequency G => chi w x) r
    simp_rw [chi_add_freq, ← Finset.mul_expect, show chi r x = -1 by simp [chi, sign, hr]] at h
    linarith

open scoped Classical in
private lemma expect_is_zero {Y : Type*} [Zero Y] [Fintype Y] :
    (𝔼 y : Y, if y = 0 then (1 : ℝ) else 0) = 1 / Fintype.card Y := by
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite_eq']
  simp

private lemma card_frequency [Fintype (Frequency G)] :
    Fintype.card (Frequency G) = Fintype.card G := by
  classical
  have he : (𝔼 x : G, 𝔼 w : Frequency G, chi w x) =
      𝔼 w : Frequency G, 𝔼 x : G, chi w x := Finset.expect_comm _ _ _
  simp_rw [expect_chi_freq, expect_chi, expect_is_zero] at he
  have h := congrArg (fun x : ℝ => x⁻¹) he.symm
  simp only [one_div, inv_inv] at h
  exact_mod_cast h

private noncomputable def coeff (f : G → ℝ) (r : Frequency G) : ℝ :=
  𝔼 x, f x * chi r x

private lemma fourier_inv [Fintype (Frequency G)] (f : G → ℝ) (x : G) :
    f x = ∑ r : Frequency G, coeff f r * chi r x := by
  classical
  simp_rw [coeff, Finset.expect_mul, mul_assoc, ← chi_add]
  rw [← Finset.expect_sum_comm]
  simp_rw [← Finset.mul_sum]
  have hsum (y : G) : ∑ r : Frequency G, chi r (y + x) =
      if y = x then (Fintype.card G : ℝ) else 0 := by
    have h := expect_chi_freq (y + x)
    rw [Fintype.expect_eq_sum_div_card, div_eq_iff (by positivity :
        (Fintype.card (Frequency G) : ℝ) ≠ 0), card_frequency] at h
    have he : y + x = 0 ↔ y = x := by
      constructor
      · intro h
        simpa [add_assoc, binary x] using congrArg (fun z => z + x) h
      · intro h
        rw [h, binary]
    simpa [he, ite_mul] using h
  simp_rw [hsum, mul_ite, mul_zero, Fintype.expect_eq_sum_div_card, Finset.sum_ite_eq', mem_univ,
    ite_true]
  exact (mul_div_cancel_right₀ _ (by positivity)).symm

private noncomputable def bias (X : Finset G) (r : Frequency G) : ℝ :=
  𝔼 x ∈ X, chi r x

omit [Fintype G] in
private lemma pairMean_expansion [Fintype (Frequency G)] (X : Finset G)
    (c : Frequency G → ℝ) (z : G) :
    pairMean X (fun x => ∑ r : Frequency G, c r * chi r x) z =
      ∑ r : Frequency G, c r * bias X r ^ 2 * chi r z := by
  simp only [pairMean]
  simp_rw [Finset.expect_sum_comm, chi_add, ← mul_assoc, ← Finset.mul_expect]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h : (𝔼 a ∈ X, c r * chi r z * chi r a * bias X r) =
      c r * chi r z * bias X r * bias X r := by
    calc
      _ = 𝔼 a ∈ X, (c r * chi r z * bias X r) * chi r a :=
        Finset.expect_congr rfl fun a _ => by ring
      _ = _ := by rw [← Finset.mul_expect]; rfl
  change (𝔼 a ∈ X, (c r * chi r z * chi r a) * bias X r) = _
  rw [h]
  ring

private lemma pairMean_fourier [Fintype (Frequency G)] (B : Finset G) (f : G → ℝ) (x : G) :
    pairMean B f x = ∑ r : Frequency G, coeff f r * bias B r ^ 2 * chi r x := by
  calc
    _ = pairMean B (fun w => ∑ r : Frequency G, coeff f r * chi r w) x :=
      congrArg (fun g => pairMean B g x) (funext (fourier_inv f))
    _ = _ := pairMean_expansion B (coeff f) x

private lemma sum_bias_sq [Fintype (Frequency G)] (B : Finset G) (hB : 0 < density B) :
    (∑ r : Frequency G, bias B r ^ 2) = (density B)⁻¹ := by
  have hcoeff (r : Frequency G) : coeff (corr (ind B)) r = (density B * bias B r) ^ 2 := by
    simp_rw [coeff, corr, Finset.expect_mul]
    rw [Finset.expect_comm]
    have he (y : G) : (𝔼 x, ind B y * ind B (x + y) * chi r x) =
        (𝔼 x, ind B y * ind B x * chi r (y + x)) := by
      rw [← expect_translate (fun x => ind B y * ind B (x + y) * chi r x) y]
      refine Finset.expect_congr rfl fun x _ => ?_
      congr 2
      rw [add_comm y x, add_assoc, binary y, add_zero]
    have hterm (y : G) : (𝔼 x, ind B y * ind B x * chi r (y + x)) =
        (ind B y * chi r y) * (𝔼 x, ind B x * chi r x) := by
      rw [Finset.mul_expect]
      exact Finset.expect_congr rfl fun _ _ => by rw [chi_add]; ring
    simp_rw [he, hterm, ← Finset.expect_mul, expect_ind_mul, bias, pow_two]
  have he : corr (ind B) 0 = density B := by
    unfold corr
    simp only [zero_add]
    rw [← expect_ind]
    refine Finset.expect_congr rfl fun x _ => ?_
    classical
    unfold ind
    split_ifs <;> norm_num
  have h := fourier_inv (corr (ind B)) (0 : G)
  simp_rw [he, hcoeff, chi_zero, mul_one, mul_pow, ← Finset.mul_sum] at h
  have ht : (∑ r : Frequency G, bias B r ^ 2) * density B = 1 := by
    apply (mul_left_cancel₀ hB.ne' : density B * _ = density B * _ → _)
    linear_combination -h
  rw [← one_div]
  exact (eq_div_iff hB.ne').2 ht

omit [Fintype G] [AddCommGroup G] [Module (ZMod 2) G] in
private lemma exp_expect_le (X : Finset G) (hX : X.Nonempty) (P : G → ℝ) :
    Real.exp (𝔼 x ∈ X, P x) ≤ 𝔼 x ∈ X, Real.exp (P x) := by
  let a := 𝔼 x ∈ X, P x
  have h (x : G) : Real.exp a * (1 + (P x - a)) ≤ Real.exp (P x) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (P x - a)) (Real.exp_pos a).le
    rw [add_comm _ 1, ← Real.exp_add, show a + (P x - a) = P x by ring] at h
    exact h
  have hle := Finset.expect_le_expect fun x (_ : x ∈ X) => h x
  rw [← Finset.mul_expect, Finset.expect_add_distrib, Finset.expect_sub_distrib,
    Finset.expect_const hX, Finset.expect_const hX] at hle
  simpa [a] using hle

omit [Fintype G] in
private lemma signed_log_gain (X : Finset G) (hX : X.Nonempty) (r : Frequency G)
    (hr : 1 / 2 ≤ |bias X r|) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      1 / 16 ≤ 𝔼 x ∈ X, Real.log (1 + s * chi r x / 2) := by
  have hs : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 1 / 2 ≤ s * bias X r := by
    by_cases h : 0 ≤ bias X r
    · exact ⟨1, Or.inl rfl, by simpa [abs_of_nonneg h] using hr⟩
    · exact ⟨-1, Or.inr rfl, by simpa [abs_of_nonpos (le_of_not_ge h)] using hr⟩
  obtain ⟨s, hs, hb⟩ := hs
  let u := Real.log (3 / 2 : ℝ)
  let v := Real.log (1 / 2 : ℝ)
  have huv : 0 ≤ u - v := sub_nonneg.mpr (Real.log_le_log (by norm_num) (by norm_num))
  have hformula (x : G) :
      Real.log (1 + s * chi r x / 2) = (u + v) / 2 + (u - v) / 2 * (s * chi r x) := by
    rcases hs with rfl | rfl <;> rcases sign_cases (r x) with h | h <;>
      simp only [chi, h] <;> norm_num <;> dsimp [u, v] <;> ring
  refine ⟨s, hs, ?_⟩
  simp_rw [hformula, Finset.expect_add_distrib, Finset.expect_const hX, ← Finset.mul_expect]
  change 1 / 16 ≤ (u + v) / 2 + (u - v) / 2 * (s * bias X r)
  have hl : (1 / 4 : ℝ) ≤ 3 * u + v := by
    dsimp [u, v]
    have hpow := Real.log_pow (3 / 2 : ℝ) 3
    norm_num only [Nat.cast_ofNat] at hpow
    rw [← hpow, ← Real.log_mul (by positivity) (by positivity)]
    have h := Real.log_le_sub_one_of_pos (show 0 < (((3 / 2 : ℝ) ^ 3 * (1 / 2))⁻¹) by positivity)
    rw [Real.log_inv] at h
    norm_num at h ⊢
    linarith
  linarith only [hl, mul_le_mul_of_nonneg_left hb (show 0 ≤ (u - v) / 2 by positivity)]

omit [Fintype G] in
private lemma ker_half (H : Submodule (ZMod 2) G) (r : Frequency G) [Finite G] :
    Nat.card H ≤ 2 * Nat.card (H ⊓ LinearMap.ker r : Submodule (ZMod 2) G) := by
  let f : H →+ ZMod 2 := r.toAddMonoidHom.comp H.subtype.toAddMonoidHom
  let e : f.ker ≃ (H ⊓ LinearMap.ker r : Submodule (ZMod 2) G) :=
    ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have h := f.ker.index_mul_card
  rw [AddSubgroup.index_ker, Nat.card_congr e] at h
  have hc : Nat.card f.range ≤ 2 := by
    simpa only [Nat.card_zmod] using
      Nat.card_le_card_of_injective (f := (Subtype.val : f.range → ZMod 2)) Subtype.val_injective
  rw [← h]
  exact Nat.mul_le_mul_right _ hc

-- Each added character increases the mean of the logarithmic weight on X. The weight
-- still has mean one on the whole space, which bounds the number of characters added.
private lemma spectrum_kernel (X : Finset G) (hX : X.Nonempty) (a : ℕ)
    (ha : ((2 : ℝ) ^ a)⁻¹ ≤ density X) :
    ∃ H : Submodule (ZMod 2) G, Fintype.card G ≤ 2 ^ (16 * a + 1) * Nat.card H ∧
      ∀ r : Frequency G, 1 / 2 ≤ |bias X r| → ∀ x ∈ H, r x = 0 := by
  classical
  by_contra! h
  have hchain (j : ℕ) (hj : j ≤ 16 * a + 1) :
      ∃ (H : Submodule (ZMod 2) G) (P : G → ℝ),
        Fintype.card G ≤ 2 ^ j * Nat.card H ∧
        (∀ t ∈ H, ∀ x, P (t + x) = P x) ∧
        (𝔼 x, Real.exp (P x)) = 1 ∧ (j : ℝ) / 16 ≤ 𝔼 x ∈ X, P x := by
    induction j with
    | zero =>
      refine ⟨⊤, fun _ => 0, ?_, by simp, by simp, by simp⟩
      simp [Nat.card_eq_fintype_card]
    | succ j ih =>
      obtain ⟨H, P, hcard, hP, hexp, hmean⟩ := ih (by omega)
      have hc : Fintype.card G ≤ 2 ^ (16 * a + 1) * Nat.card H :=
        hcard.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
      obtain ⟨r, hr, t, ht, hrt⟩ := h H hc
      obtain ⟨s, hs, hsmean⟩ := signed_log_gain X hX r hr
      let K := H ⊓ LinearMap.ker r
      let Q : G → ℝ := fun x => P x + Real.log (1 + s * chi r x / 2)
      have hfac (x : G) : 0 < 1 + s * chi r x / 2 := by
        rcases hs with rfl | rfl <;> rcases sign_cases (r x) with hh | hh <;>
          norm_num [chi, hh]
      have hsym : (𝔼 x, Real.exp (P x) * (s * chi r x / 2)) = 0 := by
        have he := expect_translate (fun x => Real.exp (P x) * (s * chi r x / 2)) t
        have he' : (𝔼 x, Real.exp (P (t + x)) * (s * chi r (t + x) / 2)) =
            -(𝔼 x, Real.exp (P x) * (s * chi r x / 2)) := by
          rw [← Finset.expect_neg_distrib]
          refine Finset.expect_congr rfl fun x _ => ?_
          rw [hP t ht, chi_add, show chi r t = -1 by simp [chi, sign, hrt]]
          ring
        linarith only [he, he']
      refine ⟨K, Q, ?_, ?_, ?_, ?_⟩
      · exact hcard.trans (by rw [pow_succ, mul_assoc]; exact Nat.mul_le_mul_left _ (ker_half H r))
      · intro y hy x
        have hyr : chi r y = 1 := by simp [chi, sign, LinearMap.mem_ker.mp hy.2]
        simp [Q, hP y hy.1, chi_add, hyr]
      · simp only [Q, Real.exp_add, Real.exp_log (hfac _), mul_add, mul_one,
          Finset.expect_add_distrib, hexp, hsym, add_zero]
      · simp only [Q, Finset.expect_add_distrib, Nat.cast_succ]
        linarith
  obtain ⟨H, P, -, -, hex, hm⟩ := hchain (16 * a + 1) le_rfl
  have hupper := expect_restricted_translate X 0 (fun x => Real.exp (P x))
    (fun x => (Real.exp_pos _).le)
  simp only [zero_add, hex] at hupper
  have hlower := exp_expect_le X hX P
  have ha' : (a : ℝ) < 𝔼 x ∈ X, P x := by
    push_cast at hm
    linarith
  have he : (2 : ℝ) ^ a < 𝔼 x ∈ X, Real.exp (P x) := calc
    _ ≤ Real.exp (a : ℝ) := by
      rw [show (a : ℝ) = (a : ℝ) * 1 by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
    _ < Real.exp (𝔼 x ∈ X, P x) := Real.exp_lt_exp.mpr ha'
    _ ≤ _ := hlower
  have hh := mul_lt_mul_of_pos_left he
    ((inv_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) _)).trans_le ha)
  have hon : (1 : ℝ) ≤ density X * 2 ^ a := (inv_mul_cancel₀ (by positivity :
    (2 : ℝ) ^ a ≠ 0)).symm.le.trans (mul_le_mul_of_nonneg_right ha (by positivity))
  exact (not_lt_of_ge hupper) (hon.trans_lt hh)

open scoped Classical in
private lemma expect_chi_subspace (H : Submodule (ZMod 2) G) [Fintype H]
    (r : Frequency G) :
    (𝔼 x : H, chi r x.val) = if ∀ x ∈ H, r x = 0 then 1 else 0 := by
  classical
  split_ifs with hr
  · simp [chi, sign, fun (x : H) => hr x.1 x.2]
  · push Not at hr
    obtain ⟨x, hx, hr⟩ := hr
    have h := expect_translate (fun y : H => chi r y.val) (⟨x, hx⟩ : H)
    change (𝔼 y : H, chi r (x + y.val)) = 𝔼 y : H, chi r y.val at h
    simp_rw [chi_add, ← Finset.mul_expect, show chi r x = -1 by simp [chi, sign, hr]] at h
    linarith

private noncomputable def smooth (X : Finset G) (f : G → ℝ) : ℕ → G → ℝ
  | 0 => f
  | k + 1 => pairMean X (smooth X f k)

omit [Fintype G] [Module (ZMod 2) G] in
private lemma smooth_close (X : Finset G) (hX : X.Nonempty) (f : G → ℝ)
    (δ : ℝ) (hf : ∀ a ∈ X, ∀ b ∈ X, ∀ z, |f (z + a + b) - f z| ≤ δ)
    (k : ℕ) (z : G) :
    |smooth X f k z - f z| ≤ k * δ := by
  induction k generalizing z with
  | zero => simp [smooth]
  | succ k ih =>
    have h : smooth X f (k + 1) z - f z =
        𝔼 a ∈ X, 𝔼 b ∈ X, (smooth X f k (z + a + b) - f z) := by
      simp [smooth, pairMean, Finset.expect_sub_distrib, Finset.expect_const hX]
    rw [h]
    apply (Finset.abs_expect_le _ _).trans
    apply Finset.expect_le hX
    intro a ha
    apply (Finset.abs_expect_le _ _).trans
    apply Finset.expect_le hX
    intro b hb
    apply (abs_sub_le _ (f (z + a + b)) _).trans
    push_cast
    linarith [ih (z + a + b), hf a ha b hb z]

private lemma smooth_expansion [Fintype (Frequency G)] (B X : Finset G) (f : G → ℝ)
    (k : ℕ) (z : G) :
    smooth X (pairMean B f) k z =
      ∑ r : Frequency G, (coeff f r * bias B r ^ 2) * (bias X r ^ 2) ^ k * chi r z := by
  induction k generalizing z with
  | zero => simpa [smooth] using pairMean_fourier B f z
  | succ k ih =>
    have he : smooth X (pairMean B f) k =
        fun w => ∑ r : Frequency G, coeff f r * bias B r ^ 2 * (bias X r ^ 2) ^ k * chi r w :=
      funext ih
    rw [smooth, he, pairMean_expansion]
    simp only [pow_succ, mul_assoc]

-- Averaging on the kernel removes the frequencies with small bias. The random walk
-- damps these same frequencies in the value at zero.
private lemma smooth_on_kernel (B X : Finset G) (hB : 0 < density B)
    (f : G → ℝ) (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) (k : ℕ)
    (H : Submodule (ZMod 2) G) [Fintype H]
    (hH : ∀ r : Frequency G, 1 / 2 ≤ |bias X r| → ∀ x ∈ H, r x = 0) :
    |smooth X (pairMean B f) k 0 - 𝔼 z : H, smooth X (pairMean B f) k z.val| ≤
      ((1 / 2 : ℝ) ^ 2) ^ k * (density B)⁻¹ := by
  classical
  let freqFinite : Fintype (Frequency G) :=
    Fintype.ofInjective (fun r : Frequency G => (r : G → ZMod 2)) DFunLike.coe_injective
  have hc (r : Frequency G) : |coeff f r| ≤ 1 := by
    apply (Finset.abs_expect_le _ _).trans
    apply Finset.expect_le univ_nonempty
    intro x _
    rw [abs_mul, abs_of_nonneg (hf x).1]
    have hχ : |chi r x| = 1 := by
      rcases sign_cases (r x) with hr | hr <;> simp [chi, hr]
    simpa only [hχ, mul_one] using (hf x).2
  simp_rw [smooth_expansion, Finset.expect_sum_comm, ← Finset.mul_expect, expect_chi_subspace,
    chi_zero, mul_one]
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [← sum_bias_sq B hB, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  split_ifs with hr
  · simp only [mul_one, sub_self, abs_zero]
    positivity
  · have hu : |bias X r| ≤ 1 / 2 := le_of_lt (lt_of_not_ge fun h => hr (hH r h))
    rw [mul_zero, sub_zero, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (bias B r)),
      abs_of_nonneg (pow_nonneg (sq_nonneg (bias X r)) k)]
    have hp : (bias X r ^ 2) ^ k ≤ ((1 / 2 : ℝ) ^ 2) ^ k := by
      apply pow_le_pow_left₀ (sq_nonneg _)
      rw [← sq_abs (bias X r)]
      exact pow_le_pow_left₀ (abs_nonneg _) hu _
    calc
      |coeff f r| * bias B r ^ 2 * (bias X r ^ 2) ^ k ≤
          1 * bias B r ^ 2 * (((1 / 2 : ℝ) ^ 2) ^ k) := by
        gcongr
        exact hc r
      _ = _ := by ring

private def samples (b : ℕ) : ℕ := 100000000 * (b + 10) ^ 3

private lemma exists_period_subspace (B : Finset G) {b : ℕ}
    (hB : ((2 : ℝ) ^ b)⁻¹ ≤ density B) (f : G → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hF : 99 / 100 ≤ pairMean B f 0) :
    ∃ H : Submodule (ZMod 2) G, ∃ instH : Fintype H,
      @Fintype.card G _ ≤ 2 ^ (16 * (b * samples b + 1) + 1) * Nat.card H ∧
      9 / 10 ≤ @Finset.expect H ℝ _ _ instH.elems (fun x => pairMean B f x.val) := by
  classical
  have hpos : 0 < density B := (by positivity : 0 < ((2 : ℝ) ^ b)⁻¹).trans_le hB
  have hBn : B.Nonempty := by
    obtain rfl | h := B.eq_empty_or_nonempty
    · simp [density] at hpos
    · exact h
  let k := b + 10
  let τ : ℝ := 1 / (200 * (k : ℝ))
  have hk : (10 : ℝ) ≤ k := by
    have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    dsimp [k]
    push_cast
    linarith
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have ht : 2 * Real.exp (-2 * samples b * τ ^ 2) ≤ τ * density B / 2 := by
    have hkin : (k : ℝ) ≠ 0 := by positivity
    have heq : -2 * samples b * τ ^ 2 = -(5000 * (k : ℝ)) := by
      simp only [samples, τ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, k]
      field_simp
      ring
    rw [heq, Real.exp_neg]
    have hex : 800 * (k : ℝ) * (2 : ℝ) ^ b ≤ Real.exp (5000 * (k : ℝ)) := by
      have h1 : (2 : ℝ) ^ b ≤ Real.exp b := by
        rw [show (b : ℝ) = (b : ℝ) * 1 by ring, Real.exp_nat_mul]
        apply pow_le_pow_left₀ (by norm_num)
        linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : (800 : ℝ) * k ≤ Real.exp (5000 * (k : ℝ) - b) := by
        apply le_trans _ (Real.add_one_le_exp _)
        dsimp [k]
        push_cast
        have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
        linarith
      have hmul := mul_le_mul h2 h1 (by positivity) (Real.exp_pos _).le
      rwa [← Real.exp_add, sub_add_cancel] at hmul
    have hj := inv_anti₀ (by positivity : 0 < 800 * (k : ℝ) * (2 : ℝ) ^ b) hex
    apply (mul_le_mul_of_nonneg_left hj (by norm_num : (0 : ℝ) ≤ 2)).trans
    apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB hτ.le) (by norm_num))
    dsimp [τ]
    field_simp
    norm_num
  obtain ⟨X, hX, hperiod⟩ := good_tuples binary B hBn f hf
    (by simp [samples]) hτ ht
  have hX2 : ((2 : ℝ) ^ (b * samples b + 1))⁻¹ ≤ density X := by
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ ((2 : ℝ) ^ b)⁻¹) hB (samples b)
    refine le_trans ?_ ((div_le_div_of_nonneg_right hp (by norm_num)).trans hX)
    rw [pow_succ, pow_mul, mul_inv, inv_pow, div_eq_mul_inv]
  have hXn : X.Nonempty := by
    obtain rfl | h := X.eq_empty_or_nonempty
    · have h := (by positivity : 0 < ((2 : ℝ) ^ (b * samples b + 1))⁻¹).trans_le hX2
      simp [density] at h
    · exact h
  obtain ⟨H, hcard, hH⟩ := spectrum_kernel X hXn _ hX2
  let fintypeH : Fintype H := Fintype.ofFinite _
  refine ⟨H, fintypeH, hcard, ?_⟩
  change 9 / 10 ≤ 𝔼 x : H, pairMean B f x.val
  have h1 := (abs_le.mp (smooth_close X hXn (pairMean B f) _ hperiod k 0)).1
  have h2 := (abs_le.mp (smooth_on_kernel B X hpos f hf k H hH)).2
  have h3 : (𝔼 x : H, smooth X (pairMean B f) k x.val) ≤
      (𝔼 x : H, pairMean B f x.val) + k * (4 * τ) := by
    rw [← Fintype.expect_const (ι := H) (k * (4 * τ)), ← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun x _ => ?_
    linarith only [(abs_le.mp (smooth_close X hXn (pairMean B f) _ hperiod k x.val)).2]
  have h3' : (k : ℝ) * (4 * τ) = 1 / 50 := by
    dsimp [τ]
    field_simp
    ring
  have h4 : ((1 / 2 : ℝ) ^ 2) ^ k * (density B)⁻¹ ≤ 1 / 100 := by
    have hi := inv_anti₀ (by positivity : 0 < ((2 : ℝ) ^ b)⁻¹) hB
    rw [inv_inv] at hi
    apply (mul_le_mul_of_nonneg_left hi (by positivity)).trans
    dsimp [k]
    rw [pow_add]
    calc
      _ = (((1 / 2 : ℝ) ^ 2) * 2) ^ b * ((1 / 2 : ℝ) ^ 2) ^ 10 := by rw [mul_pow]; ring
      _ ≤ 1 / 100 := by
        norm_num only [show ((1 / 2 : ℝ) ^ 2) * 2 = 1 / 2 by norm_num]
        have h := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := b)
        exact (mul_le_of_le_one_left (by positivity) h).trans (by norm_num)
  linarith only [h1, h2, h3, h3', h4, hF]

private noncomputable def fiber (A : Finset G) (H : Submodule (ZMod 2) G) [Fintype H]
    (t : G) : Finset H :=
  open scoped Classical in univ.filter fun h => t + h.val ∈ A

omit [Fintype G] in
private lemma density_fiber (A : Finset G) (H : Submodule (ZMod 2) G) [Fintype H] (t : G) :
    density (fiber A H t) = 𝔼 z : H, ind A (t + z.val) := by
  classical
  rw [← expect_ind]
  simp only [ind, fiber, mem_filter, mem_univ, true_and]

omit [Module (ZMod 2) G] in
private lemma correlation_eq_expect (A : Finset G) (hA : 0 < density A) (x : G) :
    correlation A x = (𝔼 y ∈ A, ind A (x + y)) / density A := by
  rw [correlation, corr, expect_ind_mul]
  field_simp

private def siftExponent (e : ℕ) : ℕ := 4 * (2 * (e + 32) + 1)

private def pairDensityBudget (d e : ℕ) : ℕ := siftExponent e * d + 8

private def codimensionBudget (d e : ℕ) : ℕ :=
  let b := pairDensityBudget d e
  16 * (b * samples b + 1) + 1

private lemma density_increment (A D : Finset G) (d e : ℕ)
    (hA : ((2 : ℝ) ^ d)⁻¹ ≤ density A) (hD : ((2 : ℝ) ^ e)⁻¹ ≤ density D)
    (hzero : ∀ x ∈ D, correlation A x = 0) :
    ∃ (H : Submodule (ZMod 2) G) (fintypeH : Fintype H) (t : G),
      Fintype.card G ≤ 2 ^ codimensionBudget d e * Nat.card H ∧
      (9 / 8 : ℝ) * density A ≤ density (@fiber G _ _ A H fintypeH t) := by
  classical
  have hApos : 0 < density A := (by positivity : 0 < ((2 : ℝ) ^ d)⁻¹).trans_le hA
  obtain ⟨B, hB, hlarge⟩ := sift binary A D hApos hD hzero
  have hBlower : ((2 : ℝ) ^ pairDensityBudget d e)⁻¹ ≤ density B := by
    calc
      ((2 : ℝ) ^ pairDensityBudget d e)⁻¹ =
          (((2 : ℝ) ^ d)⁻¹) ^ siftExponent e / 256 := by
        rw [pairDensityBudget, Nat.mul_comm (siftExponent e) d, pow_add, pow_mul, mul_inv,
          inv_pow, div_eq_mul_inv]
        norm_num
      _ ≤ (((2 : ℝ) ^ d)⁻¹) ^ siftExponent e / 200 := by
        gcongr
        norm_num
      _ ≤ density A ^ siftExponent e / 200 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hA _) (by norm_num)
      _ ≤ density B := hB
  let f : G → ℝ := fun x => if 5 / 4 < correlation A x then 1 else 0
  have hf (x : G) : f x ∈ Set.Icc (0 : ℝ) 1 := by
    unfold f
    split_ifs <;> norm_num
  obtain ⟨H, fintypeH, hcard, hF⟩ := exists_period_subspace B hBlower f hf hlarge
  change (9 / 10 : ℝ) ≤ 𝔼 x : H, pairMean B f x.val at hF
  have hBpos : 0 < density B := lt_of_lt_of_le (by positivity) hBlower
  have hnonempty : ∀ T : Finset G, 0 < density T → T.Nonempty := by
    intro T hT
    obtain rfl | h := T.eq_empty_or_nonempty
    · simp [density] at hT
    · exact h
  let M : G → ℝ := fun t => density (fiber A H t)
  obtain ⟨t, -, hmax⟩ := Finset.exists_max_image univ M univ_nonempty
  refine ⟨H, fintypeH, t, hcard, ?_⟩
  have hupper (a b : G) :
      (𝔼 z : H, correlation A (z.val + a + b)) ≤ M t / density A := by
    simp_rw [correlation_eq_expect A hApos, ← Finset.expect_div]
    apply div_le_div_of_nonneg_right _ hApos.le
    rw [Finset.expect_comm]
    refine Finset.expect_le (hnonempty A hApos) fun y _ => ?_
    have hmean : (𝔼 z : H, ind A (z.val + a + b + y)) = M (a + b + y) := by
      change _ = density (fiber A H (a + b + y))
      rw [density_fiber]
      exact Finset.expect_congr rfl fun z _ => congrArg (ind A) (by abel)
    rw [hmean]
    exact hmax _ (mem_univ _)
  have hlower : (5 / 4 : ℝ) * (𝔼 z : H, pairMean B f z.val) ≤
      𝔼 z : H, pairMean B (correlation A) z.val := by
    simp_rw [pairMean, Finset.mul_expect]
    refine Finset.expect_le_expect fun z _ => Finset.expect_le_expect fun a _ =>
      Finset.expect_le_expect fun b _ => ?_
    unfold f
    split_ifs with h
    · simpa only [mul_one] using h.le
    · simpa only [mul_zero] using correlation_nonneg A (z.val + a + b)
  have hU : (𝔼 z : H, pairMean B (correlation A) z.val) ≤ M t / density A := by
    unfold pairMean
    rw [Finset.expect_comm]
    apply Finset.expect_le (hnonempty B hBpos)
    intro a _
    rw [Finset.expect_comm]
    exact Finset.expect_le (hnonempty B hBpos) fun b _ => hupper a b
  apply (le_div_iff₀ hApos).mp
  change (9 / 8 : ℝ) ≤ M t / density A
  linarith only [hF, hlower, hU]

private noncomputable def sumset (A : Finset G) : Finset G :=
  open scoped Classical in A + A

omit [Fintype G] [Module (ZMod 2) G] in
private lemma mem_sumset (A : Finset G) (x : G) :
    x ∈ sumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a + b = x :=
  open scoped Classical in Finset.mem_add

private lemma correlation_zero_of_not_mem_sumset (A : Finset G) {x : G}
    (hx : x ∉ sumset A) : correlation A x = 0 := by
  classical
  unfold correlation corr
  have h (y : G) : ind A y * ind A (x + y) = 0 := by
    by_cases hy : y ∈ A
    · have hxy : x + y ∉ A := by
        intro hab
        apply hx
        exact (mem_sumset _ _).mpr ⟨x + y, hab, y, hy, by rw [add_assoc, binary, add_zero]⟩
      simp [ind, hxy]
    · simp [ind, hy]
  simp [h]

private lemma card_top_submodule : Nat.card (⊤ : Submodule (ZMod 2) G) = Fintype.card G := by
  rw [Nat.card_congr (Submodule.topEquiv : (⊤ : Submodule (ZMod 2) G) ≃ₗ[ZMod 2] G).toEquiv,
    Nat.card_eq_fintype_card]

omit [Fintype G] in
private lemma sumset_transfer (A : Finset G) (H : Submodule (ZMod 2) G) [Fintype H]
    (t : G) (V : Submodule (ZMod 2) H) :
    ((V : Set H) ∩ (↑(sumset (fiber A H t)) : Set H)).ncard ≤
      ((V.map H.subtype : Set G) ∩ (↑(sumset A) : Set G)).ncard := by
  classical
  rw [← Set.ncard_image_of_injective _ H.injective_subtype]
  refine Set.ncard_le_ncard ?_ ((sumset A).finite_toSet.subset Set.inter_subset_right)
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨Submodule.mem_map.mpr ⟨v, hv.1, rfl⟩, ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := (mem_sumset _ _).mp hv.2
  have hA (w : H) (hw : w ∈ fiber A H t) : t + w.val ∈ A := (mem_filter.mp hw).2
  apply (mem_sumset _ _).mpr
  refine ⟨t + a.val, hA a ha, t + b.val, hA b hb, ?_⟩
  change (t + a.val) + (t + b.val) = a.val + b.val
  calc
    _ = (t + t) + (a.val + b.val) := by abel
    _ = _ := by rw [binary, zero_add]

-- When the complement is too large, restrict to a denser coset and use its translated
-- subset. In characteristic two, sums of two translated points lift without a shift.
private lemma density_iteration (d e j : ℕ) (ε : ℝ) (hε : ((2 : ℝ) ^ e)⁻¹ ≤ ε) :
    ∀ (G : Type u) [AddCommGroup G] [Fintype G] [Module (ZMod 2) G] (A : Finset G),
    ((2 : ℝ) ^ d)⁻¹ ≤ density A → 1 ≤ density A * (9 / 8 : ℝ) ^ j →
    ∃ H : Submodule (ZMod 2) G, Fintype.card G ≤ 2 ^ (j * codimensionBudget d e) * Nat.card H ∧
      (1 - ε) * (Nat.card H : ℝ) ≤ ((H : Set G) ∩ (↑(sumset A) : Set G)).ncard := by
  classical
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro G _ _ _ A hA hj
    let D := (univ : Finset G) \ (sumset A)
    by_cases hD : density D ≤ ε
    · refine ⟨⊤, ?_, ?_⟩
      · rw [card_top_submodule]
        exact Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
      · have hc : (D.card : ℝ) + (sumset A).card = Fintype.card G := by
          exact_mod_cast (Finset.card_sdiff_add_card_eq_card (subset_univ (sumset A)))
        have hd := (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp hD
        simp only [card_top_submodule, Submodule.top_coe, Set.univ_inter, Set.ncard_coe_finset]
        linarith
    · have hzero : ∀ x ∈ D, correlation A x = 0 := fun x hx =>
        correlation_zero_of_not_mem_sumset A (mem_sdiff.mp hx).2
      obtain ⟨H, fintypeH, t, hcard, hinc⟩ :=
        density_increment A D d e hA (hε.trans (le_of_not_ge hD)) hzero
      let B := fiber A H t
      change (9 / 8 : ℝ) * density A ≤ density B at hinc
      cases j with
      | zero =>
        simp only [pow_zero, mul_one] at hj
        have h := density_le_one B
        linarith
      | succ j =>
        have hnew : ((2 : ℝ) ^ d)⁻¹ ≤ density B := hA.trans
          ((le_mul_of_one_le_left (density_nonneg A) (by norm_num)).trans hinc)
        have hbudget : 1 ≤ density B * (9 / 8 : ℝ) ^ j := by
          refine hj.trans ?_
          rw [pow_succ]
          calc
            density A * ((9 / 8 : ℝ) ^ j * (9 / 8)) =
                ((9 / 8 : ℝ) * density A) * (9 / 8 : ℝ) ^ j := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hinc (by positivity)
        obtain ⟨V, hV, hcover⟩ := ih j (Nat.lt_succ_self _) H B hnew hbudget
        let W := V.map H.subtype
        have hco : Nat.card V = Nat.card W :=
          Nat.card_congr (Submodule.equivMapOfInjective H.subtype H.injective_subtype V).toEquiv
        refine ⟨W, ?_, ?_⟩
        · calc
            Fintype.card G ≤ 2 ^ codimensionBudget d e * Nat.card H := hcard
            _ ≤ 2 ^ codimensionBudget d e * (2 ^ (j * codimensionBudget d e) * Nat.card V) := by
              apply Nat.mul_le_mul_left
              rw [Nat.card_eq_fintype_card (α := H)]
              exact hV
            _ = _ := by
              let k := codimensionBudget d e
              change 2 ^ k * (2 ^ (j * k) * Nat.card V) = 2 ^ ((j + 1) * k) * Nat.card W
              rw [← hco, Nat.succ_mul, Nat.add_comm (j * k) k, pow_add 2 k (j * k)]
              exact (Nat.mul_assoc _ _ _).symm
        · rw [← hco]
          exact hcover.trans (by exact_mod_cast sumset_transfer A H t V)

private lemma log_two_lower : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  norm_num at h ⊢
  linarith

private noncomputable def dyadicBudget (x : ℝ) : ℕ := ⌈2 * Real.log x⁻¹⌉₊

private lemma dyadic_bound {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    ((2 : ℝ) ^ dyadicBudget x)⁻¹ ≤ x ∧ (dyadicBudget x : ℝ) ≤ 2 * Real.log x⁻¹ + 1 := by
  have hxi : 1 ≤ x⁻¹ := one_le_inv₀ hx |>.2 hx1
  have hlog := Real.log_nonneg hxi
  refine ⟨?_, (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) hlog)).le⟩
  have hceil : 2 * Real.log x⁻¹ ≤ (dyadicBudget x : ℝ) := Nat.le_ceil _
  have h : Real.log x⁻¹ ≤ Real.log ((2 : ℝ) ^ dyadicBudget x) := by
    rw [Real.log_pow]
    linarith only [hceil,
      mul_nonneg (Nat.cast_nonneg (dyadicBudget x)) (sub_nonneg.mpr log_two_lower)]
  have hpow := (Real.log_le_log_iff (inv_pos.mpr hx) (by positivity)).1 h
  have hi := inv_anti₀ (inv_pos.mpr hx) hpow
  simpa using hi

private lemma budget_bound (d e : ℕ) (L : ℝ) (hL : 1 ≤ L)
    (hd : (d : ℝ) ≤ 2 * L) (he : (e : ℝ) ≤ 2 * L) :
    ((8 * d * codimensionBudget d e : ℕ) : ℝ) ≤ 10 ^ (23 : ℕ) * L ^ (9 : ℕ) := by
  let b : ℝ := pairDensityBudget d e
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hbl : b + 10 ≤ 600 * L ^ 2 := by
    have h1 : (2 : ℝ) * (e + 32) + 1 ≤ 69 * L := by linarith
    have h2 : ((2 : ℝ) * (e + 32) + 1) * d ≤ (69 * L) * (2 * L) := by
      apply mul_le_mul h1 hd (Nat.cast_nonneg _)
      positivity
    dsimp [b, pairDensityBudget, siftExponent]
    push_cast
    nlinarith [sq_nonneg (L - 1)]
  have hf1 : 1 ≤ (b + 10) ^ 4 := one_le_pow₀ (by linarith)
  have hf2 : b * (b + 10) ^ 3 ≤ (b + 10) ^ 4 := by
    calc
      _ ≤ (b + 10) * (b + 10) ^ 3 := by gcongr; linarith
      _ = _ := by ring
  have hc : (codimensionBudget d e : ℝ) ≤ 2000000000 * (b + 10) ^ 4 := by
    dsimp [codimensionBudget, samples]
    push_cast
    change 16 * (b * (100000000 * (b + 10) ^ 3) + 1) + 1 ≤ _
    linarith only [hf1, hf2]
  push_cast
  calc
    _ ≤ 8 * (2 * L) * (2000000000 * (b + 10) ^ 4) := by gcongr
    _ ≤ 8 * (2 * L) * (2000000000 * (600 * L ^ 2) ^ 4) := by gcongr
    _ ≤ _ := by
      have h : (0 : ℝ) ≤ L ^ 9 := by positivity
      nlinarith only [h]

end Fourier

end

/--
**A subspace almost inside $A + A$ (Kelley–Meka).** There are real constants $C > 0$ and
$E > 0$ such that for every $n \in \mathbb{N}$, every set $A \subseteq \mathbb{F}_2^n$ and all real
numbers $\alpha$ and $\varepsilon$ with $\alpha > 0$, $0 < \varepsilon < 1$ and
$|A| / 2^n = \alpha$, there is an additive subgroup $V$ of $\mathbb{F}_2^n$ whose codimension
$\log_2(2^n / |V|)$ is at most $C \, (\log(\varepsilon^{-1} \alpha^{-1}) + 1)^E$ and which
satisfies $|V \cap (A + A)| \ge (1 - \varepsilon) |V|$. Here $A + A = \{a + b : a, b \in A\}$ and
$\log$ is the natural logarithm.

Kelley and Meka (Lemma 1.5 of arXiv:2302.05537) show that, over a finite field $\mathbb{F}_q$,
every set $A \subseteq \mathbb{F}_q^n$ of density at least $2^{-d}$ and every error parameter
$\tau$ admit a set $A' \subseteq A$ whose affine span $V + \theta$ has codimension
$O(d^5 \log(1/\tau)^4)$ and $|A' + A'| \ge (1 - \tau)|V + \theta|$, answering the question of
Hatami, Hosseini and Lovett. Over $\mathbb{F}_2$ the sumset $A' + A'$ lies in the subspace $V$,
which gives the statement. Bloom and Sisask improve this codimension bound (arXiv:2309.02353,
Theorem 3).

Source: Zander Kelley and
Raghu Meka, Strong bounds for 3-progressions, FOCS 2023, arXiv:2302.05537,
https://arxiv.org/abs/2302.05537. Moved from
`OpenConjectures/Combinatorics/AlmostSubspaceInSumset`.
-/
public theorem conjecture_holds : conjecture
 := by
  classical
  refine ⟨10 ^ (23 : ℕ), 9, by positivity, by norm_num, ?_⟩
  intro n A α ε hα hε hε1 hA
  have hcard : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
    simp [ZMod.card]
  have hdens : density A = α := by simpa [density, hcard] using hA
  have hα1 : α ≤ 1 := hdens ▸ density_le_one A
  let d := dyadicBudget α
  let e := dyadicBudget ε
  have hd := dyadic_bound hα hα1
  have he := dyadic_bound hε hε1.le
  have hj : 1 ≤ density A * (9 / 8 : ℝ) ^ (8 * d) := by
    rw [hdens, pow_mul]
    have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num : (2 : ℝ) ≤ (9 / 8 : ℝ) ^ (8 : ℕ)) d
    have hinv : 1 ≤ α * (2 : ℝ) ^ d := by
      exact (inv_le_iff_one_le_mul₀ (by positivity : (0 : ℝ) < 2 ^ d)).mp hd.1
    exact hinv.trans (mul_le_mul_of_nonneg_left h2 hα.le)
  obtain ⟨H, hH, hcover⟩ := density_iteration d e (8 * d) ε he.1 _ A
    (hdens.symm ▸ hd.1) hj
  have hsum : (↑(sumset A) : Set (Fin n → ZMod 2)) = {x | ∃ a ∈ A, ∃ b ∈ A, a + b = x} := by
    ext x
    exact mem_sumset _ _
  have hnc : H.toAddSubgroup.carrier.ncard = Nat.card H := by
    rw [← Nat.card_coe_set_eq]
    rfl
  refine ⟨H.toAddSubgroup, ?_, ?_⟩
  · rw [hnc]
    let L := Real.log (ε⁻¹ * α⁻¹) + 1
    have ha0 : 0 ≤ Real.log α⁻¹ := Real.log_nonneg ((one_le_inv₀ hα).2 hα1)
    have he0 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε).2 hε1.le)
    have hL : L = Real.log ε⁻¹ + Real.log α⁻¹ + 1 := by
      unfold L
      rw [Real.log_mul (by positivity) (by positivity)]
    have hL1 : 1 ≤ L := by linarith
    have hb := budget_bound d e L hL1 (by linarith only [hL, hd.2, he0])
      (by linarith only [hL, he.2, ha0])
    have hco : Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) / Nat.card H) ≤
        ((8 * d * codimensionBudget d e : ℕ) : ℝ) := by
      have hc : (0 : ℝ) < (Nat.card H : ℕ) := by exact_mod_cast Nat.card_pos (α := H)
      refine (Real.logb_le_iff_le_rpow (by norm_num)
        (div_pos (Nat.cast_pos.mpr Fintype.card_pos) hc)).2 ?_
      rw [Real.rpow_natCast]
      apply (div_le_iff₀ hc).2
      exact_mod_cast hH
    rw [← Real.rpow_natCast L 9] at hb
    exact hco.trans hb
  · rw [hnc, ← hsum]
    change (1 - ε) * (Nat.card H : ℝ) ≤
      (((H : Set (Fin n → ZMod 2)) ∩ (↑(sumset A) : Set (Fin n → ZMod 2))).ncard : ℝ)
    exact hcover

end MathlibExt.Combinatorics.AlmostSubspaceInSumsetWanted
