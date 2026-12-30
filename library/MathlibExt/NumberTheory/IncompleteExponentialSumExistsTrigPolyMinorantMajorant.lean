/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TwistedCompleteExponentialSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import MathlibExt.NumberTheory.IncompleteExponentialSum
public import MathlibExt.NumberTheory.LogarithmicCompletion
public import MathlibExt.NumberTheory.ReciprocalSineSum
public import MathlibExt.NumberTheory.WeightedSineSum
public import MathlibExt.NumberTheory.IncompleteExponentialSumNormIncompleteMonicCubicSumLt
public import MathlibExt.NumberTheory.IncompleteExponentialSumNormIncompleteQuadraticSumLt

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Trigonometric bounds for a closed arc

`MetaMathlibExt.exists_trigPoly_minorant_majorant` bounds the periodic indicator of a
closed interval of length less than one by real trigonometric polynomials of degree at
most `K`, for `K ≥ 1`. The polynomials come from interpolation of the periodic sawtooth.

Source: Todd Cochrane, *Explicit Estimates for Incomplete Exponential Sums*, INTEGERS 25
(2025), Article A48, Lemma 4.1.
-/

namespace MetaMathlibExt

open Complex Finset

open Polynomial Set
open scoped ComplexConjugate Topology

private noncomputable def rotation : ℂ := 2 * Real.pi * I

private noncomputable def wave (k : ℤ) (x : ℝ) : ℂ := exp (rotation * k * x)

private def frequencies (K : ℕ) : Finset ℤ := Finset.Icc (-(K : ℤ)) K

private noncomputable def trigSum (K : ℕ) (c : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ frequencies K, c k * wave k x

private noncomputable def slopeCoeffs (c : ℤ → ℂ) (k : ℤ) : ℂ := c k * (rotation * k)

private lemma wave_periodic (k : ℤ) : Function.Periodic (wave k) 1 := by
  intro x
  unfold wave rotation
  push_cast
  rw [mul_add, exp_add, mul_one, mul_comm (2 * (Real.pi : ℂ) * I), exp_int_mul_two_pi_mul_I,
    mul_one]

private lemma trigSum_periodic (K : ℕ) (c : ℤ → ℂ) : Function.Periodic (trigSum K c) 1 := by
  intro x
  unfold trigSum
  exact Finset.sum_congr rfl fun k _ => by rw [wave_periodic k x]

private lemma wave_one_inj : Set.InjOn (wave 1) (Set.Ico 0 1) := by
  intro x hx y hy h
  have hw (t : ℝ) : circleMap 0 1 (2 * Real.pi * t) = wave 1 t := by
    simp only [circleMap, wave, rotation, ofReal_one, one_mul, zero_add, Int.cast_one, mul_one,
      ofReal_mul, ofReal_ofNat]
    congr 1
    ring
  have hd : |2 * Real.pi * x - 2 * Real.pi * y| < 2 * Real.pi := by
    rw [abs_lt]
    constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2,
      mul_pos Real.pi_pos (sub_pos.mpr hx.2), mul_pos Real.pi_pos (sub_pos.mpr hy.2),
      mul_nonneg Real.pi_pos.le hx.1, mul_nonneg Real.pi_pos.le hy.1]
  have he := eq_of_circleMap_eq (c := 0) (R := 1) (by norm_num) hd
    ((hw x).trans (h.trans (hw y).symm))
  exact mul_left_cancel₀ (by positivity : 0 < 2 * Real.pi).ne' he

private lemma hasDerivAt_wave (k : ℤ) (x : ℝ) :
    HasDerivAt (wave k) ((rotation * k) * wave k x) x := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (rotation * k)).cexp
  change HasDerivAt (fun y : ℝ => exp (rotation * k * y)) (rotation * k * exp (rotation * k * x)) x
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one,
    mul_comm (exp (rotation * k * x)) (rotation * k)] using h

private lemma hasDerivAt_trigSum (K : ℕ) (c : ℤ → ℂ) (x : ℝ) :
    HasDerivAt (trigSum K c) (trigSum K (slopeCoeffs c) x) x := by
  change HasDerivAt (fun y => ∑ k ∈ frequencies K, c k * wave k y) _ x
  simpa only [trigSum, slopeCoeffs, mul_assoc] using
    (HasDerivAt.fun_sum (u := frequencies K) fun k _ => (hasDerivAt_wave k x).const_mul (c k))

private noncomputable def shiftedPolynomial (K : ℕ) (c : ℤ → ℂ) : ℂ[X] :=
  ∑ k ∈ frequencies K, C (c k) * X ^ (k + K).toNat

private lemma shiftedPolynomial_degree (K : ℕ) (c : ℤ → ℂ) :
    (shiftedPolynomial K c).natDegree ≤ 2 * K := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := (Finset.mem_Icc.mp hk).2
  omega

private lemma shiftedPolynomial_coeff (K : ℕ) (c : ℤ → ℂ) (k : ℤ) (hk : k ∈ frequencies K) :
    (shiftedPolynomial K c).coeff (k + K).toNat = c k := by
  rw [shiftedPolynomial, finsetSum_coeff, Finset.sum_eq_single k]
  · simp
  · intro j hj hne
    have hj' := (Finset.mem_Icc.mp hj).1
    have hk' := (Finset.mem_Icc.mp hk).1
    rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  · exact fun h => (h hk).elim

private lemma shiftedPolynomial_eval (K : ℕ) (c : ℤ → ℂ) (x : ℝ) :
    (shiftedPolynomial K c).eval (wave 1 x) = wave K x * trigSum K c x := by
  rw [shiftedPolynomial, eval_finsetSum, trigSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : ((k + K).toNat : ℤ) = k + K := Int.toNat_of_nonneg (by
    have := (Finset.mem_Icc.mp hk).1
    omega)
  rw [eval_mul, eval_C, eval_pow, eval_X, wave, Int.cast_one, mul_one, ← exp_nat_mul]
  have he : ((k + K).toNat : ℂ) * (rotation * x) =
      rotation * k * x + rotation * K * x := by
    have h := congrArg (fun n : ℤ => (n : ℂ)) hk'
    push_cast at h
    rw [h]
    ring
  rw [he, exp_add]
  simp only [wave, Int.cast_natCast]
  ring

private lemma shiftedPolynomial_root {K : ℕ} {c : ℤ → ℂ} {x : ℝ}
    (hx : trigSum K c x = 0) : (shiftedPolynomial K c).IsRoot (wave 1 x) := by
  simp [Polynomial.IsRoot, shiftedPolynomial_eval, hx]

private lemma shiftedPolynomial_double_root {K : ℕ} {c : ℤ → ℂ} {x : ℝ}
    (hp : shiftedPolynomial K c ≠ 0) (hx : trigSum K c x = 0)
    (hd : trigSum K (slopeCoeffs c) x = 0) :
    2 ≤ (shiftedPolynomial K c).rootMultiplicity (wave 1 x) := by
  refine (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp).mpr ⟨shiftedPolynomial_root hx, ?_⟩
  have h₁ := ((shiftedPolynomial K c).hasDerivAt (wave 1 x)).scomp x (hasDerivAt_wave 1 x)
  have h₂ := (hasDerivAt_wave K x).mul (hasDerivAt_trigSum K c x)
  simp only [hx, hd, mul_zero, add_zero] at h₂
  have hfun : wave (K : ℤ) * trigSum K c =
      (fun z => (shiftedPolynomial K c).eval z) ∘ wave 1 :=
    funext fun y => (shiftedPolynomial_eval K c y).symm
  rw [hfun] at h₂
  have he := h₁.unique h₂
  simpa [Polynomial.IsRoot, smul_eq_mul, mul_eq_zero, wave, rotation,
    Real.pi_ne_zero, Complex.I_ne_zero, Complex.exp_ne_zero] using he

private lemma weighted_root_bound {K : ℕ} {c : ℤ → ℂ} (hp : shiftedPolynomial K c ≠ 0)
    {s : Finset ℝ} (hs : ∀ x ∈ s, x ∈ Set.Ico 0 1) (w : ℝ → ℕ)
    (hw : ∀ x ∈ s, w x ≤ (shiftedPolynomial K c).rootMultiplicity (wave 1 x))
    (hr : ∀ x ∈ s, trigSum K c x = 0) :
    ∑ x ∈ s, w x ≤ 2 * K := by
  classical
  let p := shiftedPolynomial K c
  calc
    ∑ x ∈ s, w x ≤ ∑ x ∈ s, p.roots.count (wave 1 x) := by
      apply Finset.sum_le_sum
      simpa only [Polynomial.count_roots] using hw
    _ = ∑ z ∈ s.image (wave 1), p.roots.count z := by
      rw [Finset.sum_image (fun a ha b hb h => wave_one_inj (hs a ha) (hs b hb) h)]
    _ ≤ ∑ z ∈ p.roots.toFinset, p.roots.count z := by
      apply Finset.sum_le_sum_of_subset
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr
        (shiftedPolynomial_root (hr x hx)))
    _ ≤ 2 * K := by
      rw [Multiset.toFinset_sum_count_eq]
      exact (Polynomial.card_roots' p).trans (shiftedPolynomial_degree K c)

private noncomputable def grid (K : ℕ) (j : ℕ) : ℝ := j / ((K : ℝ) + 1)

private lemma grid_strictMono (K : ℕ) : StrictMono (grid K) := by
  intro i j hij
  exact div_lt_div_of_pos_right (by exact_mod_cast hij) (by positivity)

private lemma grid_mem {K j : ℕ} (hj : j ≤ K) : grid K j ∈ Set.Ico 0 1 := by
  refine ⟨by unfold grid; positivity, (div_lt_one (by positivity)).mpr ?_⟩
  exact_mod_cast (show j < K + 1 by omega)

private lemma grid_zero (K : ℕ) : grid K 0 = 0 := by simp [grid]

private noncomputable def extendCoeffs (K : ℕ) (c : ↥(frequencies K) → ℂ) (k : ℤ) : ℂ :=
  if hk : k ∈ frequencies K then c ⟨k, hk⟩ else 0

private noncomputable def interpolation (K : ℕ) :
    (↥(frequencies K) → ℂ) →ₗ[ℂ] (Fin (K + 1) → ℂ) × (Fin K → ℂ) where
  toFun c := (fun j => trigSum K (extendCoeffs K c) (grid K j),
    fun j => trigSum K (slopeCoeffs (extendCoeffs K c)) (grid K (j + 1)))
  map_add' c d := by
    have h (k : ℤ) (hk : k ∈ frequencies K) : extendCoeffs K (c + d) k =
        extendCoeffs K c k + extendCoeffs K d k := by simp [extendCoeffs, hk]
    apply Prod.ext <;> funext j
    · simp only [Prod.fst_add, Pi.add_apply, trigSum]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k hk => by rw [h k hk, add_mul]
    · simp only [Prod.snd_add, Pi.add_apply, trigSum]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k hk => by simp [slopeCoeffs, h k hk, add_mul]
  map_smul' r c := by
    have h (k : ℤ) (hk : k ∈ frequencies K) : extendCoeffs K (r • c) k =
        r * extendCoeffs K c k := by simp [extendCoeffs, hk, smul_eq_mul]
    apply Prod.ext <;> funext j
    · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, trigSum, mul_sum]
      exact Finset.sum_congr rfl fun k hk => by rw [h k hk, mul_assoc]
    · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, trigSum, mul_sum]
      exact Finset.sum_congr rfl fun k hk => by simp [slopeCoeffs, h k hk, mul_assoc]

private lemma interpolation_surjective (K : ℕ) : Function.Surjective (interpolation K) := by
  classical
  have hdim : Module.finrank ℂ (↥(frequencies K) → ℂ) =
      Module.finrank ℂ ((Fin (K + 1) → ℂ) × (Fin K → ℂ)) := by
    have hdom : Module.finrank ℂ (↥(frequencies K) → ℂ) = (frequencies K).card :=
      (Module.finrank_fintype_fun_eq_card ℂ).trans (Fintype.card_coe _)
    rw [hdom, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
    simp only [frequencies, Int.card_Icc]
    omega
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
  rw [LinearMap.ker_eq_bot.symm, LinearMap.ker_eq_bot']
  intro d hd
  let c := extendCoeffs K d
  have hz (j : ℕ) (hj : j ≤ K) : trigSum K c (grid K j) = 0 :=
    congrArg (fun v : (Fin (K + 1) → ℂ) × (Fin K → ℂ) => v.1 ⟨j, by omega⟩) hd
  have hdz (j : ℕ) (hj : j < K) : trigSum K (slopeCoeffs c) (grid K (j + 1)) = 0 :=
    congrArg (fun v : (Fin (K + 1) → ℂ) × (Fin K → ℂ) => v.2 ⟨j, hj⟩) hd
  have hp : shiftedPolynomial K c = 0 := by
    by_contra hn
    let s := (Finset.range (K + 1)).image (grid K)
    let w : ℝ → ℕ := fun x => if x = 0 then 1 else 2
    have hb := weighted_root_bound hn (s := s) (fun x hx => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact grid_mem (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) w (by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        obtain _ | j := j
        · simpa [w, grid_zero] using Nat.succ_le_of_lt
            ((Polynomial.rootMultiplicity_pos hn).2 (shiftedPolynomial_root (hz 0 hj')))
        · have hnz : grid K (j + 1) ≠ 0 := by
            rw [← grid_zero K]
            exact (grid_strictMono K).injective.ne (by omega)
          simpa [w, hnz] using shiftedPolynomial_double_root hn (hz (j + 1) hj')
            (hdz j (by omega))) (by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        exact hz j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    rw [Finset.sum_image (fun a _ b _ h => (grid_strictMono K).injective h),
      Finset.sum_range_succ'] at hb
    have hs : (∑ j ∈ Finset.range K, w (grid K (j + 1))) = 2 * K := by
      calc
        _ = ∑ _j ∈ Finset.range K, (2 : ℕ) := by
          apply Finset.sum_congr rfl
          intro j _
          have hnz : grid K (j + 1) ≠ 0 := by
            rw [← grid_zero K]
            exact (grid_strictMono K).injective.ne (by omega)
          simp [w, hnz]
        _ = _ := by simp [mul_comm]
    rw [hs, grid_zero] at hb
    simp [w] at hb
  funext k
  have h := shiftedPolynomial_coeff K c k k.property
  simpa [hp, c, extendCoeffs, k.property] using h.symm

private lemma wave_neg (k : ℤ) (x : ℝ) : wave (-k) x = conj (wave k x) := by
  unfold wave
  rw [← exp_conj]
  congr 1
  simp [rotation, Complex.conj_ofNat]

private lemma trigSum_reflect (K : ℕ) (c : ℤ → ℂ) (x : ℝ) :
    trigSum K (fun k => c (-k)) x = trigSum K c (-x) := by
  unfold trigSum
  apply Finset.sum_equiv (Equiv.neg ℤ)
  · intro k
    simp only [Equiv.neg_apply, frequencies, Finset.mem_Icc]
    omega
  · intro k _
    simp [wave]

private noncomputable def realCoeffs (c : ℤ → ℂ) (k : ℤ) : ℂ := (c k + conj (c (-k))) / 2

private lemma trigSum_realCoeffs (K : ℕ) (c : ℤ → ℂ) (x : ℝ) :
    trigSum K (realCoeffs c) x = ((trigSum K c x).re : ℂ) := by
  have hconj : ∑ k ∈ frequencies K, conj (c (-k)) * wave k x = conj (trigSum K c x) := by
    rw [trigSum, map_sum]
    apply Finset.sum_equiv (Equiv.neg ℤ)
    · intro k
      simp only [Equiv.neg_apply, frequencies, Finset.mem_Icc]
      omega
    · intro k _
      simp [wave_neg]
  calc
    trigSum K (realCoeffs c) x =
        (trigSum K c x + ∑ k ∈ frequencies K, conj (c (-k)) * wave k x) / 2 := by
      simp only [trigSum, realCoeffs, div_eq_mul_inv, ← Finset.sum_add_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by
      rw [hconj, Complex.add_conj]
      push_cast
      ring

private lemma slopeCoeffs_realCoeffs (c : ℤ → ℂ) :
    slopeCoeffs (realCoeffs c) = realCoeffs (slopeCoeffs c) := by
  funext k
  simp [slopeCoeffs, realCoeffs, rotation, Complex.conj_ofNat]
  ring

private lemma exists_interpolant (K : ℕ) :
    ∃ c : ℤ → ℂ,
      (∀ x, ∃ y : ℝ, trigSum K c x = y) ∧
      (∀ j ≤ K, trigSum K c (grid K j) = ((1 / 2 - grid K j : ℝ) : ℂ)) ∧
      (∀ j < K, trigSum K (slopeCoeffs c) (grid K (j + 1)) = -1) := by
  obtain ⟨d, hd⟩ := interpolation_surjective K
    (fun j => ((1 / 2 - grid K j : ℝ) : ℂ), fun _ => -1)
  let c := extendCoeffs K d
  refine ⟨realCoeffs c, fun x => ⟨_, trigSum_realCoeffs K c x⟩, ?_, ?_⟩
  · intro j hj
    have h := congrArg (fun v : (Fin (K + 1) → ℂ) × (Fin K → ℂ) => v.1 ⟨j, by omega⟩) hd
    change trigSum K c (grid K j) = _ at h
    simp [trigSum_realCoeffs, h]
  · intro j hj
    have h := congrArg (fun v : (Fin (K + 1) → ℂ) × (Fin K → ℂ) => v.2 ⟨j, hj⟩) hd
    change trigSum K (slopeCoeffs c) (grid K (j + 1)) = -1 at h
    simp [slopeCoeffs_realCoeffs, trigSum_realCoeffs, h]

/-- Each gap between consecutive points of a finite zero set contains a derivative zero. -/
private lemma rolle_finset {f : ℝ → ℝ} (hf : Continuous f)
    {s : Finset ℝ} (hs : ∀ x ∈ s, x ∈ Set.Ico 0 1) (hz : ∀ x ∈ s, f x = 0) :
    ∃ t : Finset ℝ, t.card = s.card - 1 ∧ Disjoint s t ∧
      ∀ x ∈ t, x ∈ Set.Ico 0 1 ∧ deriv f x = 0 := by
  classical
  let e := s.orderEmbOfFin rfl
  let l (j : Fin (s.card - 1)) : Fin s.card := ⟨j, by omega⟩
  let r (j : Fin (s.card - 1)) : Fin s.card := ⟨j + 1, by omega⟩
  have he (i : Fin s.card) : e i ∈ s := s.orderEmbOfFin_mem rfl i
  have hgap (j : Fin (s.card - 1)) :
      ∃ x ∈ Set.Ioo (e (l j)) (e (r j)), deriv f x = 0 :=
    exists_deriv_eq_zero (e.strictMono (by change j.val < j.val + 1; omega)) hf.continuousOn
      ((hz _ (he _)).trans (hz _ (he _)).symm)
  choose x hx hdx using hgap
  have hi : StrictMono x := by
    intro j k hjk
    exact (hx j).2.trans_le
      ((e.monotone (by change j.val + 1 ≤ k.val; exact hjk)).trans (hx k).1.le)
  let t := Finset.univ.image x
  refine ⟨t, by simp [t, Finset.card_image_of_injective _ hi.injective], ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro z hzs hzt
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzt
    obtain ⟨i, hi'⟩ : x j ∈ Set.range e := by rwa [s.range_orderEmbOfFin rfl]
    have h₁ := e.lt_iff_lt.mp (hi' ▸ (hx j).1)
    have h₂ := e.lt_iff_lt.mp (hi' ▸ (hx j).2)
    change j.val < i.val at h₁
    change i.val < j.val + 1 at h₂
    omega
  · intro z hzt
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzt
    exact ⟨⟨((hs _ (he _)).1.trans (hx j).1.le), (hx j).2.trans (hs _ (he _)).2⟩, hdx j⟩

private lemma trigSum_add (K : ℕ) (c d : ℤ → ℂ) (x : ℝ) :
    trigSum K (fun k => c k + d k) x = trigSum K c x + trigSum K d x := by
  simp only [trigSum, add_mul, Finset.sum_add_distrib]

private noncomputable def constantCoeffs (z : ℂ) (k : ℤ) : ℂ := if k = 0 then z else 0

private lemma trigSum_constant (K : ℕ) (z : ℂ) (x : ℝ) :
    trigSum K (constantCoeffs z) x = z := by
  rw [trigSum, Finset.sum_eq_single 0]
  · simp [constantCoeffs, wave]
  · intro k _ hk
    simp [constantCoeffs, hk]
  · simp [frequencies]

private lemma trigSum_re_derivative (K : ℕ) (c : ℤ → ℂ) (x : ℝ) :
    HasDerivAt (fun t => (trigSum K c t).re) (trigSum K (slopeCoeffs c) x).re x := by
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_trigSum K c x)

private lemma slopeCoeffs_real {K : ℕ} {c : ℤ → ℂ}
    (hc : ∀ x, ((trigSum K c x).re : ℂ) = trigSum K c x) (x : ℝ) :
    ((trigSum K (slopeCoeffs c) x).re : ℂ) = trigSum K (slopeCoeffs c) x := by
  have hd := (trigSum_re_derivative K c x).ofReal_comp
  rw [funext hc] at hd
  exact hd.unique (hasDerivAt_trigSum K c x)

private lemma nonneg_of_simple_stationary_zeros {f : ℝ → ℝ}
    (hf : Continuous f) (hend : 0 < f 1)
    (hz : ∀ x ∈ Set.Ioc 0 1, f x = 0 → deriv f x = 0 ∧ deriv (deriv f) x ≠ 0) :
    ∀ x ∈ Set.Ioc 0 1, 0 ≤ f x := by
  let u : Set ℝ := interior {x | 0 ≤ f x}
  let v : Set ℝ := interior {x | f x ≤ 0}
  have hu (x : ℝ) (hx : 0 < f x) : x ∈ u :=
    mem_interior_iff_mem_nhds.mpr <|
      (continuousAt_const.eventually_lt hf.continuousAt hx).mono fun _ h => h.le
  have hv (x : ℝ) (hx : f x < 0) : x ∈ v :=
    mem_interior_iff_mem_nhds.mpr <|
      (hf.continuousAt.eventually_lt continuousAt_const hx).mono fun _ h => h.le
  have hcover : Set.Ioc 0 1 ⊆ u ∪ v := by
    intro x hx
    rcases lt_trichotomy (f x) 0 with h | h | h
    · exact Or.inr (hv x h)
    · obtain ⟨hd, hdd⟩ := hz x hx h
      rcases hdd.lt_or_gt with hlt | hgt
      · right
        exact mem_interior_iff_mem_nhds.mpr
          (h ▸ isLocalMax_of_deriv_deriv_neg hlt hd hf.continuousAt)
      · left
        exact mem_interior_iff_mem_nhds.mpr
          (h ▸ isLocalMin_of_deriv_deriv_pos hgt hd hf.continuousAt)
    · exact Or.inl (hu x h)
  intro x hx
  by_contra! hneg
  obtain ⟨y, hy, hyu, hyv⟩ := isPreconnected_Ioc u v isOpen_interior isOpen_interior hcover
    ⟨1, ⟨zero_lt_one, le_rfl⟩, hu 1 hend⟩ ⟨x, hx, hv x hneg⟩
  have hEq : f =ᶠ[𝓝 y] (fun _ => 0) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hyu, mem_interior_iff_mem_nhds.mp hyv]
      with z hz₁ hz₂
    exact le_antisymm hz₂ hz₁
  exact (hz y hy hEq.eq_of_nhds).2 (by simpa using hEq.deriv.deriv_eq)

set_option maxHeartbeats 800000 in
-- Elaborating the finite-set cardinalities in both Rolle arguments needs a larger budget.
private lemma interpolant_majorizes (K : ℕ) (c : ℤ → ℂ)
    (hc : ∀ x, ((trigSum K c x).re : ℂ) = trigSum K c x)
    (hval : ∀ j ≤ K, trigSum K c (grid K j) = ((1 / 2 - grid K j : ℝ) : ℂ))
    (hslope : ∀ j < K, trigSum K (slopeCoeffs c) (grid K (j + 1)) = -1) :
    ∀ x ∈ Set.Ico 0 1, 1 / 2 - x ≤ (trigSum K c x).re := by
  classical
  let f : ℝ → ℝ := fun x => (trigSum K c x).re - (1 / 2 - x)
  let g : ℤ → ℂ := fun k => slopeCoeffs c k + constantCoeffs 1 k
  have hg (x : ℝ) : trigSum K g x = trigSum K (slopeCoeffs c) x + 1 := by
    dsimp only [g]
    rw [trigSum_add, trigSum_constant]
  have hg_real (x : ℝ) : ((trigSum K g x).re : ℂ) = trigSum K g x := by
    rw [hg, Complex.add_re, Complex.one_re, Complex.ofReal_add, Complex.ofReal_one,
      slopeCoeffs_real hc]
  have hfd (x : ℝ) : HasDerivAt f (trigSum K g x).re x := by
    simpa [f, hg, id] using (trigSum_re_derivative K c x).fun_sub
      ((hasDerivAt_const x (1 / 2 : ℝ)).fun_sub (hasDerivAt_id x))
  have hfd₂ (x : ℝ) : deriv (deriv f) x = (trigSum K (slopeCoeffs g) x).re := by
    rw [show deriv f = fun t => (trigSum K g t).re from funext fun t => (hfd t).deriv]
    exact (trigSum_re_derivative K g x).deriv
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hfd x).continuousAt
  have hz (j : ℕ) (hj : j ≤ K) : f (grid K j) = 0 := by simp [f, hval j hj]
  have hf0 : f 0 = 0 := by simpa [grid_zero] using hz 0 (Nat.zero_le K)
  have hf1 : f 1 = 1 := by
    have h := (trigSum_periodic K c) 0
    simp only [zero_add] at h
    have h₀ := hval 0 (Nat.zero_le K)
    rw [grid_zero] at h₀
    norm_num [f, h, h₀]
  have hgn : shiftedPolynomial K g ≠ 0 := by
    intro hp
    obtain ⟨y, _, hy⟩ := exists_deriv_eq_slope f zero_lt_one hf.continuousOn
      (fun x _ => (hfd x).differentiableAt.differentiableWithinAt)
    have h := shiftedPolynomial_eval K g y
    rw [hp, Polynomial.eval_zero] at h
    have hg0 := (mul_eq_zero.mp h.symm).resolve_left (Complex.exp_ne_zero _)
    rw [(hfd y).deriv, hg0, Complex.zero_re, hf1, hf0] at hy
    norm_num at hy
  let s := (Finset.range (K + 1)).image (grid K)
  have hsc : s.card = K + 1 := by
    simp [s, Finset.card_image_of_injective _ (grid_strictMono K).injective]
  have hs₀ : 0 ∈ s := Finset.mem_image.mpr ⟨0, by simp, grid_zero K⟩
  have hsz (x : ℝ) (hx : x ∈ s) : x ∈ Set.Ico 0 1 ∧ f x = 0 := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨grid_mem (by simpa using hj), hz j (by simpa using hj)⟩
  have hs' (x : ℝ) (hx : x ∈ s.erase 0) : trigSum K g x = 0 := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hx)
    cases j with
    | zero => exact ((Finset.mem_erase.mp hx).1 (grid_zero K)).elim
    | succ j =>
      have hj' : j < K := by simpa using hj
      simp [hg, hslope j hj']
  have count (t : Finset ℝ) (h : ∀ x ∈ t, x ∈ Set.Ico 0 1 ∧ trigSum K g x = 0) :
      t.card ≤ 2 * K := by
    simpa using weighted_root_bound hgn (fun x hx => (h x hx).1) (fun _ => 1)
      (fun x hx => Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hgn).2
        (shiftedPolynomial_root (h x hx).2))) (fun x hx => (h x hx).2)
  have hzero (x : ℝ) (hx : deriv f x = 0) : trigSum K g x = 0 := by
    rw [← hg_real x, ← (hfd x).deriv, hx, Complex.ofReal_zero]
  have hroot (x : ℝ) (hx : x ∈ Set.Ico 0 1) (hfx : f x = 0) : x ∈ s := by
    by_contra hxs
    obtain ⟨t, htc, hd, ht⟩ := rolle_finset hf (s := insert x s)
      (by
        simp only [Finset.mem_insert]
        rintro y (rfl | hy)
        · exact hx
        · exact (hsz y hy).1)
      (by
        simp only [Finset.mem_insert]
        rintro y (rfl | hy)
        · exact hfx
        · exact (hsz y hy).2)
    have hdis : Disjoint (s.erase 0) t :=
      hd.mono_left ((Finset.erase_subset _ _).trans (Finset.subset_insert _ _))
    have hb := count (s.erase 0 ∪ t) (fun y hy => by
      rcases Finset.mem_union.mp hy with hy | hy
      · exact ⟨(hsz y (Finset.mem_of_mem_erase hy)).1, hs' y hy⟩
      · exact ⟨(ht y hy).1, hzero y (ht y hy).2⟩)
    rw [Finset.card_union_of_disjoint hdis, Finset.card_erase_of_mem hs₀, hsc,
      htc, Finset.card_insert_of_notMem hxs] at hb
    omega
  obtain ⟨t, htc, hd, ht⟩ := rolle_finset hf (fun x hx => (hsz x hx).1)
    (fun x hx => (hsz x hx).2)
  let d := s.erase 0 ∪ t
  have hdc : d.card = 2 * K := by
    dsimp only [d]
    rw [Finset.card_union_of_disjoint (hd.mono_left (Finset.erase_subset _ _)),
      Finset.card_erase_of_mem hs₀, hsc, htc, hsc]
    omega
  have hdz (x : ℝ) (hx : x ∈ d) : x ∈ Set.Ico 0 1 ∧ trigSum K g x = 0 := by
    rcases Finset.mem_union.mp hx with hx | hx
    · exact ⟨(hsz x (Finset.mem_of_mem_erase hx)).1, hs' x hx⟩
    · exact ⟨(ht x hx).1, hzero x (ht x hx).2⟩
  have hsimple (x : ℝ) (hx : x ∈ d) : deriv (deriv f) x ≠ 0 := by
    intro hzero
    have h₂ : trigSum K (slopeCoeffs g) x = 0 := by
      rw [← slopeCoeffs_real hg_real x, ← hfd₂, hzero, Complex.ofReal_zero]
    have hb := weighted_root_bound hgn (fun y hy => (hdz y hy).1)
      (fun y => if y = x then 2 else 1) (fun y hy => by
        by_cases h : y = x
        · subst y
          simpa using shiftedPolynomial_double_root hgn (hdz x hx).2 h₂
        · simpa [h] using Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hgn).2
            (shiftedPolynomial_root (hdz y hy).2))) (fun y hy => (hdz y hy).2)
    rw [← Finset.sum_erase_add _ _ hx, ite_eq_left rfl] at hb
    have he : (∑ y ∈ d.erase x, if y = x then (2 : ℕ) else 1) = d.card - 1 := by
      rw [← Finset.card_erase_of_mem hx]
      simp only [Finset.card_eq_sum_ones]
      apply Finset.sum_congr rfl
      intro y hy
      simp [(Finset.mem_erase.mp hy).1]
    rw [he, hdc] at hb
    omega
  intro x hx
  apply sub_nonneg.mp
  by_cases hx₀ : x = 0
  · simpa [hx₀, f] using hf0.ge
  have hn := nonneg_of_simple_stationary_zeros hf (by rw [hf1]; norm_num) (fun y hy hey => by
    have hy₁ : y < 1 := lt_of_le_of_ne hy.2 (by rintro rfl; rw [hf1] at hey; norm_num at hey)
    have hyv := Finset.mem_erase.mpr ⟨hy.1.ne', hroot y ⟨hy.1.le, hy₁⟩ hey⟩
    exact ⟨by rw [(hfd y).deriv, hs' y hyv, Complex.zero_re], hsimple y
      (Finset.mem_union_left _ hyv)⟩)
  exact hn x ⟨lt_of_le_of_ne hx.1 (Ne.symm hx₀), hx.2.le⟩

private lemma grid_last (K : ℕ) : grid K (K + 1) = 1 := by
  have h : (K : ℝ) + 1 ≠ 0 := by positivity
  simp [grid, h]

private lemma wave_grid_sum (K : ℕ) (k : ℤ) (hk : k ∈ frequencies K) :
    ∑ j ∈ range (K + 1), wave k (grid K j) = if k = 0 then (K : ℂ) + 1 else 0 := by
  split_ifs with h
  · simp [h, wave]
  let z := wave k (grid K 1)
  have hz (j : ℕ) : wave k (grid K j) = z ^ j := by
    dsimp only [z, wave, grid]
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  have hzpow : z ^ (K + 1) = 1 := by
    rw [← hz, grid_last, wave, Complex.ofReal_one, mul_one, mul_comm, rotation,
      exp_int_mul_two_pi_mul_I]
  have hzne : z ≠ 1 := by
    intro he
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he
    have hrot : rotation ≠ 0 := by simp [rotation, Real.pi_ne_zero, Complex.I_ne_zero]
    have hq : (k : ℂ) * (grid K 1 : ℂ) = n := by
      apply mul_left_cancel₀ hrot
      change rotation * (k : ℂ) * (grid K 1 : ℂ) = (n : ℂ) * rotation at hn
      rw [← mul_assoc, hn, mul_comm]
    have hr : (k : ℝ) * grid K 1 = n := by exact_mod_cast hq
    have hk' := Finset.mem_Icc.mp hk
    have hlo : -(K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'.1
    have hhi : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk'.2
    have hn' : (n : ℝ) = k / ((K : ℝ) + 1) := by simpa [grid, div_eq_mul_inv] using hr.symm
    have hnlo : (-1 : ℝ) < (n : ℝ) := by
      rw [hn', lt_div_iff₀ (by positivity)]
      linarith
    have hnhi : (n : ℝ) < 1 := by
      rw [hn', div_lt_iff₀ (by positivity)]
      linarith
    have hn0 : n = 0 := by
      have : (-1 : ℤ) < n := by exact_mod_cast hnlo
      have : n < 1 := by exact_mod_cast hnhi
      omega
    rw [hn0, Int.cast_zero, eq_comm, div_eq_zero_iff] at hn'
    rcases hn' with hn' | hn'
    · exact h (by exact_mod_cast hn')
    · exact (by positivity : 0 < (K : ℝ) + 1).ne' hn'
  simp_rw [hz]
  exact (mul_eq_zero.mp (by rw [geom_sum_mul, hzpow, sub_self])).resolve_right
    (sub_ne_zero.mpr hzne)

private lemma interpolant_constant (K : ℕ) (hK : 1 ≤ K) (c : ℤ → ℂ)
    (hval : ∀ j ≤ K, trigSum K c (grid K j) = ((1 / 2 - grid K j : ℝ) : ℂ)) :
    c 0 = (1 / 2 : ℂ) / ((K : ℂ) + 1) := by
  have hmeanR : (∑ j ∈ range (K + 1), (1 / 2 - grid K j : ℝ)) = 1 / 2 := by
    have hsum : (∑ j ∈ range (K + 1), (j : ℝ)) * 2 = ((K : ℝ) + 1) * K := by
      have h := congrArg (fun n : ℕ => (n : ℝ)) (sum_range_id_mul_two (K + 1))
      simpa [Nat.cast_sum] using h
    simp only [grid, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, div_eq_mul_inv,
      ← Finset.sum_mul, Nat.cast_add, Nat.cast_one]
    rw [← div_eq_mul_inv, ← div_eq_mul_inv]
    field_simp
    nlinarith only [hsum]
  have hmeanC : (∑ j ∈ range (K + 1), ((1 / 2 - grid K j : ℝ) : ℂ)) = 1 / 2 := by
    rw [← Complex.ofReal_sum, hmeanR]
    norm_num
  have h : ∑ j ∈ range (K + 1), trigSum K c (grid K j) = 1 / 2 := by
    rw [← hmeanC]
    exact Finset.sum_congr rfl fun j hj => hval j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  simp only [trigSum] at h
  rw [Finset.sum_comm] at h
  simp_rw [← Finset.mul_sum] at h
  have hh : ∑ k ∈ frequencies K, c k * (∑ j ∈ range (K + 1), wave k (grid K j)) =
      c 0 * ((K : ℂ) + 1) := by
    rw [Finset.sum_eq_single 0]
    · simp [wave_grid_sum K 0 (by simp [frequencies])]
    · intro k hk hk0
      simp [wave_grid_sum K k hk, hk0]
    · simp [frequencies]
  rw [hh] at h
  have hpos : 0 < K + 1 := lt_of_lt_of_le (by decide : 0 < 2) (Nat.add_le_add_right hK 1)
  exact (eq_div_iff (by exact_mod_cast hpos.ne')).2 h

private lemma sawtooth_bounds {K : ℕ} {c : ℤ → ℂ}
    (hc : ∀ y ∈ Set.Ico 0 1, 1 / 2 - y ≤ (trigSum K c y).re) (x : ℝ) :
    -(trigSum K c (-x)).re ≤ 1 / 2 - Int.fract x ∧
      1 / 2 - Int.fract x ≤ (trigSum K c x).re := by
  have h (y : ℝ) : 1 / 2 - Int.fract y ≤ (trigSum K c y).re := by
    have he : trigSum K c (Int.fract y) = trigSum K c y := by
      simpa only [Int.fract, mul_one] using (trigSum_periodic K c).sub_int_mul_eq (x := y) ⌊y⌋
    simpa only [he] using hc (Int.fract y) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  refine ⟨?_, h x⟩
  have hn := h (-x)
  by_cases hx : Int.fract x = 0
  · rw [Int.fract_neg_eq_zero.mpr hx] at hn
    linarith
  · rw [Int.fract_neg hx] at hn
    linarith

private lemma arc_indicator (a b x : ℝ) (hab : a ≤ b) (hlen : b - a < 1) :
    Set.indicator {y : ℝ | ∃ n : ℤ, a ≤ y - n ∧ y - n ≤ b} (1 : ℝ → ℝ) x =
      b - a + (1 / 2 - Int.fract (x - a)) + (1 / 2 - Int.fract (b - x)) := by
  let n := ⌊x - a⌋ + ⌊b - x⌋
  have hsum : x - a + (b - x) = b - a := by ring
  have hlen0 : ⌊b - a⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨sub_nonneg.mpr hab, hlen⟩
  have hnHi := Int.le_floor_add (x - a) (b - x)
  have hnLo := Int.le_floor_add_floor (x - a) (b - x)
  rw [hsum, hlen0] at hnHi hnLo
  have hcalc : b - a + (1 / 2 - Int.fract (x - a)) + (1 / 2 - Int.fract (b - x)) =
      1 + (n : ℝ) := by
    simp only [Int.fract, n, Int.cast_add]
    ring
  rw [hcalc]
  by_cases h : ∃ m : ℤ, a ≤ x - m ∧ x - m ≤ b
  · obtain ⟨m, hm₁, hm₂⟩ := h
    have h₁ : ⌊x - a⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have h₂ : ⌊b - x⌋ = -m := Int.floor_eq_iff.mpr (by push_cast; exact ⟨by linarith, by linarith⟩)
    rw [Set.indicator_of_mem (s := {y : ℝ | ∃ n : ℤ, a ≤ y - n ∧ y - n ≤ b})
      (a := x) ⟨m, hm₁, hm₂⟩]
    simp [n, h₁, h₂]
  · rw [Set.indicator_of_notMem (s := {y : ℝ | ∃ n : ℤ, a ≤ y - n ∧ y - n ≤ b}) h]
    have hn0 : n ≠ 0 := by
      intro hzero
      have hz : ((⌊x - a⌋ : ℤ) : ℝ) + ((⌊b - x⌋ : ℤ) : ℝ) = 0 := by exact_mod_cast hzero
      exact h ⟨⌊x - a⌋, by linarith [Int.floor_le (x - a)], by linarith [Int.floor_le (b - x)]⟩
    have hneg : n = -1 := by dsimp [n] at *; omega
    simp [hneg]

private noncomputable def translateCoeffs (c : ℤ → ℂ) (a : ℝ) (k : ℤ) : ℂ := c k * wave k a

private lemma trigSum_translate (K : ℕ) (c : ℤ → ℂ) (a x : ℝ) :
    trigSum K (translateCoeffs c a) x = trigSum K c (a + x) := by
  apply Finset.sum_congr rfl
  intro k _
  simp only [translateCoeffs, wave, Complex.ofReal_add, mul_add, exp_add, mul_assoc]

private lemma trigSum_negate (K : ℕ) (c : ℤ → ℂ) (x : ℝ) :
    trigSum K (fun k => -c k) x = -trigSum K c x := by
  simp [trigSum, Finset.sum_neg_distrib]

/-- **Trigonometric polynomials bounding the indicator of an arc.** Let $a \le b$ be real
numbers with $b - a < 1$ and let $K \ge 1$ be an integer. Let $\chi(x) = 1$ if
$a \le x - n \le b$ for some integer $n$, and $\chi(x) = 0$ otherwise. Then there are complex
numbers $\alpha_-(k)$ and $\alpha_+(k)$, for $k \in \mathbb{Z}$, with
$\alpha_\pm(0) = b - a \pm \frac{1}{K+1}$, such that for every real $x$ the trigonometric
polynomials $S_\pm(x) = \sum_{k=-K}^{K} \alpha_\pm(k) e^{2\pi i k x}$ are real and satisfy
$S_-(x) \le \chi(x) \le S_+(x)$.

Only the constant coefficients and the pointwise bounds are stated; no bounds on the
coefficients $\alpha_\pm(k)$ with $k \ne 0$ are asserted.

Source: Todd Cochrane, *Explicit Estimates for Incomplete Exponential Sums*, INTEGERS 25
(2025), Article A48, Lemma 4.1 (`integers-2025-A48-lem-4-1`). -/
public theorem exists_trigPoly_minorant_majorant (a b : ℝ) (hab : a ≤ b)
    (hlen : b - a < 1) (K : ℕ) (hK : 1 ≤ K) :
    ∃ αm αp : ℤ → ℂ,
      αm 0 = ((b - a - 1 / (K + 1) : ℝ) : ℂ) ∧ αp 0 = ((b - a + 1 / (K + 1) : ℝ) : ℂ) ∧
      ∀ x : ℝ,
        let Sm := ∑ k ∈ Icc (-(K : ℤ)) K, αm k * exp (2 * Real.pi * I * k * x)
        let Sp := ∑ k ∈ Icc (-(K : ℤ)) K, αp k * exp (2 * Real.pi * I * k * x)
        let ind : ℝ := Set.indicator {y : ℝ | ∃ n : ℤ, a ≤ y - n ∧ y - n ≤ b} 1 x
        Sm.im = 0 ∧ Sp.im = 0 ∧ Sm.re ≤ ind ∧ ind ≤ Sp.re := by
  obtain ⟨c, hc, hval, hslope⟩ := exists_interpolant K
  have hc' (x : ℝ) : ((trigSum K c x).re : ℂ) = trigSum K c x := by
    obtain ⟨y, hy⟩ := hc x
    simp [hy]
  have hs := sawtooth_bounds (interpolant_majorizes K c hc' hval hslope)
  have hzero := interpolant_constant K hK c hval
  let d : ℤ → ℂ := constantCoeffs ((b - a : ℝ) : ℂ)
  let cm : ℤ → ℂ := fun k => (-translateCoeffs c a (-k) + -translateCoeffs c (-b) k) + d k
  let cp : ℤ → ℂ := fun k => (translateCoeffs c (-a) k + translateCoeffs c b (-k)) + d k
  have hcm (x : ℝ) :
      trigSum K cm x = -trigSum K c (a - x) + -trigSum K c (x - b) + ((b - a : ℝ) : ℂ) := by
    simp only [cm, trigSum_add, trigSum_negate, trigSum_reflect, trigSum_translate,
      trigSum_constant, d, sub_eq_add_neg]
    rw [add_comm (-b) x]
  have hcp (x : ℝ) :
      trigSum K cp x = trigSum K c (x - a) + trigSum K c (b - x) + ((b - a : ℝ) : ℂ) := by
    simp only [cp, trigSum_add, trigSum_reflect, trigSum_translate, trigSum_constant, d,
      sub_eq_add_neg]
    rw [add_comm (-a) x]
  refine ⟨cm, cp, ?_, ?_, ?_⟩
  · simp [cm, translateCoeffs, wave, d, constantCoeffs, hzero, div_eq_mul_inv]
    ring
  · simp [cp, translateCoeffs, wave, d, constantCoeffs, hzero, div_eq_mul_inv]
    ring
  intro x
  change (trigSum K cm x).im = 0 ∧ (trigSum K cp x).im = 0 ∧
    (trigSum K cm x).re ≤ Set.indicator {y : ℝ | ∃ n : ℤ, a ≤ y - n ∧ y - n ≤ b} 1 x ∧
    Set.indicator {y : ℝ | ∃ n : ℤ, a ≤ y - n ∧ y - n ≤ b} 1 x ≤ (trigSum K cp x).re
  rw [hcm, hcp, arc_indicator a b x hab hlen]
  have hre (y : ℝ) : (trigSum K c y).im = 0 := by
    obtain ⟨r, hr⟩ := hc y
    simp [hr]
  simp only [Complex.add_im, Complex.neg_im, hre, neg_zero, zero_add, Complex.ofReal_im,
    Complex.add_re, Complex.neg_re, Complex.ofReal_re, true_and]
  constructor
  · have ha := (hs (x - a)).1
    have hb := (hs (b - x)).1
    rw [neg_sub] at ha hb
    linarith only [ha, hb]
  · linarith only [(hs (x - a)).2, (hs (b - x)).2]

end MetaMathlibExt
