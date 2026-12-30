/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Vandermonde
public import MathlibExt.Probability.RandomMatrix.TracyWidom.TruncatedLaguerre

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Integrals of the absolute Vandermonde determinant

Integrals of `|Δ(y)| ∏ᵢ sign(z - yᵢ)` over the powers of a finite measure without atoms on an
interval `[0, t]`, where `Δ` is the Vandermonde determinant.

## Main definitions

* `vdm` : the Vandermonde determinant of a tuple of real numbers.
* `absVdmInt`, `charPolyInt` : the integrals of `|Δ(y)|` and of `∏ᵢ (ζ - yᵢ) |Δ(y)|`.
* `halfMeasure` : the measure `x^b e^{-x/2} dx` on `(0, t)`.

## Main results

* `integral_abs_vdm_mul_prod_realSign` : the signed integral as a function of `z`.
* `absVdmInt_succ_eq` : `absVdmInt` as an integral over the largest coordinate.
* `integral_signed_orth` : orthogonality to the polynomials of low degree.
-/

@[expose] public section

open Polynomial MeasureTheory Set Filter Topology

namespace MathlibExt.Probability.TracyWidom

noncomputable section

private lemma realSign_mul (x y : ℝ) : Real.sign (x * y) = Real.sign x * Real.sign y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
  all_goals
    simp [Real.sign_of_neg, Real.sign_of_pos, mul_pos_of_neg_of_neg, mul_neg_of_neg_of_pos,
      mul_neg_of_pos_of_neg, *]

private lemma realSign_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Real.sign (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, realSign_mul, ih]

private lemma abs_realSign_le (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> simp [h]

private lemma mul_realSign (x : ℝ) : x * Real.sign x = |x| := by
  rcases lt_trichotomy x 0 with h | h | h
  · simp [Real.sign_of_neg h, abs_of_neg h]
  · simp [h]
  · simp [Real.sign_of_pos h, abs_of_pos h]

private lemma abs_mul_realSign (x : ℝ) : |x| * Real.sign x = x := by
  rcases lt_trichotomy x 0 with h | h | h
  · simp [Real.sign_of_neg h, abs_of_neg h]
  · simp [h]
  · simp [Real.sign_of_pos h, abs_of_pos h]

private lemma measurable_realSign : Measurable Real.sign :=
  Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

/-- The Vandermonde determinant `∏_{i<j} (x_j - x_i)` of a tuple `x` of real numbers. -/
def vdm {N : ℕ} (x : Fin N → ℝ) : ℝ := (Matrix.vandermonde x).det

private lemma vdm_succ {N : ℕ} (y : Fin (N + 1) → ℝ) :
    vdm y = (∏ i : Fin N, (y i.succ - y 0)) * vdm (fun i => y i.succ) := by
  simp only [vdm, Matrix.det_vandermonde, Fin.prod_univ_succ, Fin.prod_Ioi_zero, Fin.prod_Ioi_succ]

private lemma vdm_comp_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    vdm (fun i => x (σ i)) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * vdm x := by
  have : Matrix.vandermonde (fun i => x (σ i)) = (Matrix.vandermonde x).submatrix σ id := by
    ext i j; simp [Matrix.vandermonde_apply]
  rw [vdm, this, Matrix.det_permute, vdm]

/-- The Vandermonde determinant `vdm` of a tuple of `N` real numbers is a continuous function of the
tuple. -/
lemma continuous_vdm {N : ℕ} : Continuous (vdm : (Fin N → ℝ) → ℝ) := by
  have : (vdm : (Fin N → ℝ) → ℝ) = fun x => ∏ i, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
    funext x; rw [vdm, Matrix.det_vandermonde]
  rw [this]; fun_prop

private lemma abs_vdm_mul_realSign {N : ℕ} (y : Fin (N + 1) → ℝ) :
    |vdm (fun i : Fin N => y i.succ)| * Real.sign (∏ i : Fin N, (y 0 - y i.succ))
      = (-1) ^ N * (vdm (fun i : Fin N => y i.succ) * Real.sign (vdm y)) := by
  have h1 : ∏ i : Fin N, (y i.succ - y 0) = (-1) ^ N * ∏ i : Fin N, (y 0 - y i.succ) := by
    have : ∀ i : Fin N, y i.succ - y 0 = (-1) * (y 0 - y i.succ) := fun i => by ring
    simp only [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have h2 : Real.sign ((-1 : ℝ) ^ N) = (-1) ^ N := by
    rcases neg_one_pow_eq_or ℝ N with h | h
    · rw [h, Real.sign_of_pos one_pos]
    · rw [h, Real.sign_of_neg (by norm_num)]
  have h3 : ((-1 : ℝ) ^ N) * (-1) ^ N = 1 := by rw [← mul_pow]; norm_num
  rw [vdm_succ y, realSign_mul, h1, realSign_mul, h2]
  calc |vdm (fun i : Fin N => y i.succ)| * Real.sign (∏ i : Fin N, (y 0 - y i.succ))
      = ((-1) ^ N * (-1) ^ N)
          * (vdm (fun i : Fin N => y i.succ) * Real.sign (vdm fun i => y i.succ))
        * Real.sign (∏ i : Fin N, (y 0 - y i.succ)) := by rw [h3, one_mul, mul_realSign]
    _ = _ := by ring

/-- The measurable equivalence of `Fin N → ℝ` that sends `y` to `i ↦ y (σ i)`. -/
def permEquiv {N : ℕ} (σ : Equiv.Perm (Fin N)) : (Fin N → ℝ) ≃ᵐ (Fin N → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ.symm

/-- For a permutation `σ` of the `N` indices and a tuple `y` of `N` real numbers, `permEquiv σ y` is
the tuple `i ↦ y (σ i)`. -/
lemma permEquiv_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (y : Fin N → ℝ) :
    permEquiv σ y = fun i => y (σ i) := by
  funext i
  have := Equiv.piCongrLeft_apply_apply (fun _ : Fin N => ℝ) σ.symm y (σ i)
  rw [Equiv.symm_apply_apply] at this
  exact this

/-- Permuting the coordinates preserves the `N`-fold power of a σ-finite measure on `ℝ`. -/
lemma measurePreserving_perm {N : ℕ} (ν : Measure ℝ) [SigmaFinite ν] (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (permEquiv σ) (Measure.pi fun _ => ν) (Measure.pi fun _ => ν) :=
  measurePreserving_piCongrLeft (fun _ : Fin N => ν) σ.symm

private lemma integral_comp_perm {N : ℕ} (ν : Measure ℝ) [SigmaFinite ν] (σ : Equiv.Perm (Fin N))
    (g : (Fin N → ℝ) → ℝ) : ∫ y, g (fun i => y (σ i)) ∂(Measure.pi fun _ => ν)
      = ∫ y, g y ∂(Measure.pi fun _ => ν) := by
  have h := (measurePreserving_perm ν σ).integral_comp' g
  simpa only [permEquiv_apply] using h

private lemma integrable_comp_perm {N : ℕ} (ν : Measure ℝ) [SigmaFinite ν] (σ : Equiv.Perm (Fin N))
    {g : (Fin N → ℝ) → ℝ} (hg : Integrable g (Measure.pi fun _ => ν)) :
    Integrable (fun y => g (fun i => y (σ i))) (Measure.pi fun _ => ν) := by
  have h := (measurePreserving_perm ν σ).integrable_comp_of_integrable hg
  simpa only [Function.comp_def, permEquiv_apply] using h

-- Orthogonality. Antisymmetrisation over all coordinates kills polynomials of low degree.
private lemma integral_poly_mul_vdm_eq_zero {N : ℕ} (ν : Measure ℝ) [SigmaFinite ν] {f : ℝ[X]}
    (hf : f.degree < (N : WithBot ℕ)) (hint : Integrable (fun y : Fin (N + 1) → ℝ =>
      f.eval (y 0) * vdm (fun i : Fin N => y i.succ) * Real.sign (vdm y)) (Measure.pi fun _ => ν)) :
    ∫ y : Fin (N + 1) → ℝ, f.eval (y 0) * vdm (fun i : Fin N => y i.succ) * Real.sign (vdm y)
      ∂(Measure.pi fun _ => ν) = 0 := by
  set g : (Fin (N + 1) → ℝ) → ℝ := fun y =>
    f.eval (y 0) * vdm (fun i : Fin N => y i.succ) * Real.sign (vdm y) with hg
  have hk : ∀ (k : Fin (N + 1)) (y : Fin (N + 1) → ℝ), g (fun i => y (k.cycleRange.symm i))
      = (-1) ^ (k : ℕ) * f.eval (y k) * vdm (fun i : Fin N => y (k.succAbove i))
          * Real.sign (vdm y) := by
    intro k y
    have hs : ((Equiv.Perm.sign k.cycleRange.symm : ℤ) : ℝ) = (-1) ^ (k : ℕ) := by
      rw [Equiv.Perm.sign_symm, Fin.sign_cycleRange]; simp
    have h2 : Real.sign ((-1 : ℝ) ^ (k : ℕ)) = (-1) ^ (k : ℕ) := by
      rcases neg_one_pow_eq_or ℝ (k : ℕ) with h | h
      · rw [h, Real.sign_of_pos one_pos]
      · rw [h, Real.sign_of_neg (by norm_num)]
    simp only [hg, vdm_comp_perm, hs, realSign_mul, h2, Fin.cycleRange_symm_zero,
      Fin.cycleRange_symm_succ]
    ring
  have hI : ∀ k : Fin (N + 1), ∫ y, g (fun i => y (k.cycleRange.symm i)) ∂(Measure.pi fun _ => ν)
      = ∫ y, g y ∂(Measure.pi fun _ => ν) := fun k =>
    integral_comp_perm ν k.cycleRange.symm g
  have hint' : ∀ k : Fin (N + 1), Integrable (fun y => g (fun i => y (k.cycleRange.symm i)))
      (Measure.pi fun _ => ν) := fun k =>
    integrable_comp_perm ν k.cycleRange.symm hint
  have hdet : ∀ y : Fin (N + 1) → ℝ, ∑ k : Fin (N + 1), (-1) ^ (k : ℕ) * f.eval (y k)
      * vdm (fun i : Fin N => y (k.succAbove i)) = 0 := by
    intro y
    set A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.of fun i j =>
      Fin.cases (f.eval (y i)) (fun l : Fin N => y i ^ (l : ℕ)) j with hA
    have h1 : A.det = ∑ k : Fin (N + 1), (-1) ^ (k : ℕ) * f.eval (y k)
        * vdm (fun i : Fin N => y (k.succAbove i)) := by
      rw [Matrix.det_succ_column_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
    rw [← h1]
    -- the first column is a combination of the others
    have hv : A.mulVec (Fin.cons (-1) (fun l : Fin N => f.coeff l)) = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hA,
        Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Pi.zero_apply]
      have : f.eval (y i) = ∑ l : Fin N, y i ^ (l : ℕ) * f.coeff l := by
        conv_lhs => rw [as_sum_of_degree_lt hf]
        rw [eval_finsetSum, Finset.sum_range]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm]
      rw [this]; ring
    by_contra hne
    have := Matrix.eq_zero_of_mulVec_eq_zero hne hv
    have h0 := congrFun this 0
    simp at h0
  have hsum : ∑ k : Fin (N + 1), ∫ y, g (fun i => y (k.cycleRange.symm i))
      ∂(Measure.pi fun _ => ν) = 0 := by
    rw [← integral_finsetSum _ fun k _ => hint' k]
    have : ∀ y : Fin (N + 1) → ℝ, ∑ k : Fin (N + 1), g (fun i => y (k.cycleRange.symm i)) = 0 := by
      intro y
      simp only [hk, ← Finset.sum_mul, hdet y, zero_mul]
    simp [this]
  simp only [hI, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact (mul_eq_zero.1 hsum).resolve_left (by positivity)

-- Telescoping of a product of signs over the points to the left of `z`.
private lemma prod_realSign_eq {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (z : ℝ) (s : Finset ι) :
    InjOn x s → (∀ i ∈ s, x i ≠ z) →
    ∏ i ∈ s, Real.sign (z - x i) = (-1) ^ s.card
      + 2 * ∑ k ∈ s, if x k < z then ∏ i ∈ s.erase k, Real.sign (x k - x i) else 0 := by
  induction s using Finset.induction_on_max_value x with
  | empty => simp
  | insert a s ha hmax ih =>
    intro hinj hz
    have hinj' : InjOn x s := hinj.mono (by simp)
    have hz' : ∀ i ∈ s, x i ≠ z := fun i hi => hz i (Finset.mem_insert_of_mem hi)
    have hlt : ∀ i ∈ s, x i < x a := fun i hi => lt_of_le_of_ne (hmax i hi) fun h =>
      ha (by rw [← hinj (by simp [hi]) (by simp) h]; exact hi)
    have IH := ih hinj' hz'
    have h1 : ∀ k ∈ s, ∏ i ∈ (insert a s).erase k, Real.sign (x k - x i)
        = -∏ i ∈ s.erase k, Real.sign (x k - x i) := by
      intro k hk
      have hka : k ≠ a := fun h => ha (h ▸ hk)
      rw [Finset.erase_insert_of_ne hka.symm, Finset.prod_insert (by simp [ha]),
        Real.sign_of_neg (by linarith [hlt k hk]), neg_one_mul]
    have h2 : ∏ i ∈ (insert a s).erase a, Real.sign (x a - x i) = 1 := by
      rw [Finset.erase_insert ha]
      exact Finset.prod_eq_one fun i hi => Real.sign_of_pos (by linarith [hlt i hi])
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha, h2]
    rcases lt_or_gt_of_ne (hz a (Finset.mem_insert_self a s)) with h | h
    · have h3 : ∀ i ∈ s, x i < z := fun i hi => (hlt i hi).trans h
      have h4 : ∏ i ∈ s, Real.sign (z - x i) = 1 :=
        Finset.prod_eq_one fun i hi => Real.sign_of_pos (by linarith [h3 i hi])
      have h5 : ∑ k ∈ s, (if x k < z then ∏ i ∈ s.erase k, Real.sign (x k - x i) else 0)
          = ∑ k ∈ s, ∏ i ∈ s.erase k, Real.sign (x k - x i) :=
        Finset.sum_congr rfl fun k hk => ite_eq_left (h3 k hk)
      have h6 : ∑ k ∈ s, (if x k < z then ∏ i ∈ (insert a s).erase k, Real.sign (x k - x i) else 0)
          = -∑ k ∈ s, ∏ i ∈ s.erase k, Real.sign (x k - x i) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k hk => by rw [ite_eq_left (h3 k hk), h1 k hk]
      rw [h4, h5] at IH
      rw [ite_eq_left h, Real.sign_of_pos (by linarith), h4, h6, pow_succ]
      linarith
    · have h6 : ∑ k ∈ s, (if x k < z then ∏ i ∈ (insert a s).erase k, Real.sign (x k - x i) else 0)
          = -∑ k ∈ s, (if x k < z then ∏ i ∈ s.erase k, Real.sign (x k - x i) else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [h1 k hk]; split_ifs <;> simp
      rw [ite_eq_right h.not_gt, Real.sign_of_neg (by linarith), h6, IH, pow_succ]
      ring

/-- The Vandermonde determinant of a tuple of real numbers with two equal entries is `0`. -/
lemma vdm_eq_zero_of_not_injective {N : ℕ} {y : Fin N → ℝ} (h : ¬ Function.Injective y) :
    vdm y = 0 := by
  rw [vdm]; by_contra hne; exact h (Matrix.det_vandermonde_ne_zero_iff.1 hne)

section Finite

variable {N : ℕ} (ν : Measure ℝ) [IsFiniteMeasure ν]

/-- Let `ν` be a finite measure on `ℝ` and let `S` be a set of real numbers that contains `ν`-almost
every `x`. Then almost every `y`, for the `N`-fold power of `ν`, has all its coordinates in `S`. -/
lemma ae_pi_mem {S : Set ℝ} (hν : ∀ᵐ x ∂ν, x ∈ S) :
    ∀ᵐ y ∂(Measure.pi fun _ : Fin N => ν), ∀ i, y i ∈ S :=
  ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => ν) i).ae hν

/-- Let `ν` be a finite measure on `ℝ` carried by `[0, t]`. Every continuous function `f : ℝᴺ → ℝ`
is integrable with respect to the `N`-fold power of `ν`. -/
lemma integrable_pi_of_continuous {t : ℝ} (hν : ∀ᵐ x ∂ν, x ∈ Icc 0 t)
    {f : (Fin N → ℝ) → ℝ} (hf : Continuous f) : Integrable f (Measure.pi fun _ => ν) := by
  obtain ⟨C, hC⟩ := (isCompact_univ_pi fun _ : Fin N => isCompact_Icc (a := (0:ℝ)) (b := t)
    ).exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_pi_mem ν hν] with y hy using hC y fun i _ => hy i

private lemma integrable_pi_of_le {t : ℝ} (hν : ∀ᵐ x ∂ν, x ∈ Icc 0 t)
    {f g : (Fin N → ℝ) → ℝ} (hf : Continuous f) (hg : Measurable g) (h : ∀ y, |g y| ≤ |f y|) :
    Integrable g (Measure.pi fun _ => ν) :=
  (integrable_pi_of_continuous ν hν hf).mono hg.aestronglyMeasurable
    (ae_of_all _ fun y => by simpa using h y)

/-- The integral `∫ ∏ᵢ (ζ - xᵢ) |Δ(x)| dν(x₁) ⋯ dν(x_N)`, where `Δ = vdm` is the Vandermonde
determinant. -/
def charPolyInt (N : ℕ) (ν : Measure ℝ) (ζ : ℝ) : ℝ :=
  ∫ x : Fin N → ℝ, (∏ i, (ζ - x i)) * |vdm x| ∂(Measure.pi fun _ => ν)

/-- The integral `∫ |Δ(y)| dν(y₁) ⋯ dν(y_N)`, where `Δ = vdm` is the Vandermonde determinant. -/
def absVdmInt (N : ℕ) (ν : Measure ℝ) : ℝ := ∫ y : Fin N → ℝ, |vdm y| ∂(Measure.pi fun _ => ν)

private lemma abs_vdm_succ (y : Fin (N + 1) → ℝ) :
    |vdm y| = (∏ i : Fin N, |y 0 - y i.succ|) * |vdm fun i => y i.succ| := by
  rw [vdm_succ, abs_mul, Finset.abs_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ => abs_sub_comm _ _

/-- The absolute value of the Vandermonde determinant of a tuple of real numbers does not change
when the entries are permuted. -/
lemma abs_vdm_comp_perm (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    |vdm (fun i => x (σ i))| = |vdm x| := by
  rw [vdm_comp_perm, abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma integral_split (g : ℝ × (Fin N → ℝ) → ℝ) :
    ∫ y : Fin (N + 1) → ℝ, g (y 0, fun j => y j.succ) ∂(Measure.pi fun _ => ν)
      = ∫ p, g p ∂(ν.prod (Measure.pi fun _ => ν)) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => ν) 0).integral_comp' g
  simp only [MeasurableEquiv.piFinSuccAbove] at h
  exact h

private lemma continuous_abs_vdm_tail :
    Continuous fun p : ℝ × (Fin N → ℝ) => (∏ i, (p.1 - p.2 i)) * |vdm p.2| := by
  have h := (continuous_vdm (N := N)).comp (continuous_snd (X := ℝ) (Y := Fin N → ℝ))
  exact (by fun_prop : Continuous fun p : ℝ × (Fin N → ℝ) => ∏ i, (p.1 - p.2 i)).mul h.abs

private lemma continuous_abs_vdm_split :
    Continuous fun y : Fin (N + 1) → ℝ => (∏ i : Fin N, (y 0 - y i.succ)) *
      |vdm fun i : Fin N => y i.succ| :=
  continuous_abs_vdm_tail.comp (by fun_prop :
    Continuous fun y : Fin (N + 1) → ℝ => (y 0, fun i : Fin N => y i.succ))

variable [NullSingletonClass ν]

/-- Let `ν` be a finite measure on `ℝ` without atoms, carried by `[0, t]`, and let `Δ = vdm` be the
Vandermonde determinant. For every real `z`,
`∫ |Δ(y)| ∏ᵢ sign(z - yᵢ) dν(y₀) ⋯ dν(y_N) = (-1)^{N+1} Z + 2 (N + 1) ∫_{ζ < z} Π(ζ) dν(ζ)`, where
`Z = absVdmInt (N + 1) ν` and `Π = charPolyInt N ν`. -/
lemma integral_abs_vdm_mul_prod_realSign {t : ℝ} (hν : ∀ᵐ x ∂ν, x ∈ Icc 0 t) (z : ℝ) :
    ∫ y : Fin (N + 1) → ℝ, |vdm y| * ∏ i, Real.sign (z - y i) ∂(Measure.pi fun _ => ν)
      = (-1) ^ (N + 1) * absVdmInt (N + 1) ν
        + 2 * ((N + 1) * ∫ ζ, (if ζ < z then charPolyInt N ν ζ else 0) ∂ν) := by
  set A : Fin (N + 1) → (Fin (N + 1) → ℝ) → ℝ := fun k y =>
    |vdm y| * (if y k < z then ∏ i ∈ Finset.univ.erase k, Real.sign (y k - y i) else 0) with hA
  have hAperm : ∀ (k : Fin (N + 1)) (y : Fin (N + 1) → ℝ),
      A k y = A 0 (fun i => y (k.cycleRange.symm i)) := by
    intro k y
    simp only [hA, abs_vdm_comp_perm, Fin.cycleRange_symm_zero]
    congr 2
    refine (Finset.prod_bij (fun i _ => k.cycleRange.symm i) ?_ ?_ ?_ ?_).symm
    · intro i hi
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
      intro h
      exact hi (k.cycleRange.symm.injective (by rw [h, Fin.cycleRange_symm_zero]))
    · intro i _ j _ h; exact k.cycleRange.symm.injective h
    · intro i hi
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
      refine ⟨k.cycleRange i, ?_, by simp⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro h
      exact hi (by rw [← Fin.cycleRange_symm_zero k, ← h, Equiv.symm_apply_apply])
    · intro i _; rfl
  have hA0 : ∀ y, A 0 y = if y 0 < z then (∏ i : Fin N, (y 0 - y i.succ)) *
      |vdm fun i => y i.succ| else 0 := by
    intro y
    simp only [hA]
    split_ifs with h
    · have h1 : ∏ i ∈ Finset.univ.erase (0 : Fin (N + 1)), Real.sign (y 0 - y i)
          = ∏ i : Fin N, Real.sign (y 0 - y i.succ) := by
        have := Finset.mul_prod_erase Finset.univ (fun i : Fin (N + 1) => if i = 0 then 1
          else Real.sign (y 0 - y i)) (Finset.mem_univ 0)
        rw [Fin.prod_univ_succ] at this
        simp only [ite_true, one_mul, Fin.succ_ne_zero, ite_false] at this
        rw [← this]
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
      rw [h1, abs_vdm_succ]
      calc (∏ i : Fin N, |y 0 - y i.succ|) * |vdm fun i => y i.succ|
            * ∏ i : Fin N, Real.sign (y 0 - y i.succ)
          = (∏ i : Fin N, |y 0 - y i.succ| * Real.sign (y 0 - y i.succ))
            * |vdm fun i => y i.succ| := by rw [Finset.prod_mul_distrib]; ring
        _ = _ := by simp only [abs_mul_realSign]
    · simp
  have hA0m : Measurable (A 0) := by
    rw [funext hA0]
    exact Measurable.ite (measurableSet_lt (measurable_pi_apply 0) measurable_const)
      continuous_abs_vdm_split.measurable measurable_const
  have hAint0 : Integrable (A 0) (Measure.pi fun _ => ν) := by
    refine integrable_pi_of_le ν hν continuous_abs_vdm_split hA0m fun y => ?_
    rw [hA0]; split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  have hAint : ∀ k, Integrable (A k) (Measure.pi fun _ => ν) := fun k => by
    have := integrable_comp_perm ν k.cycleRange.symm hAint0
    rwa [← funext (hAperm k)] at this
  have hAI : ∀ k, ∫ y, A k y ∂(Measure.pi fun _ => ν)
      = ∫ ζ, (if ζ < z then charPolyInt N ν ζ else 0) ∂ν := by
    intro k
    simp only [hAperm k]
    rw [integral_comp_perm ν k.cycleRange.symm (A 0)]
    simp only [hA0]
    set G : ℝ × (Fin N → ℝ) → ℝ := fun p => if p.1 < z then (∏ i, (p.1 - p.2 i)) * |vdm p.2|
      else 0 with hG
    have h1 := integral_split ν G
    have h2 : Integrable G (ν.prod (Measure.pi fun _ => ν)) := by
      have h3 := (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => ν) 0)
      rw [← h3.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      convert hAint0 using 1
      funext y; rw [hA0]; rfl
    rw [show (∫ y : Fin (N + 1) → ℝ, (if y 0 < z then (∏ i : Fin N, (y 0 - y i.succ)) *
      |vdm fun i => y i.succ| else 0) ∂(Measure.pi fun _ => ν))
      = ∫ y : Fin (N + 1) → ℝ, G (y 0, fun j => y j.succ) ∂(Measure.pi fun _ => ν) from rfl,
      h1, integral_prod _ h2]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    simp only [hG, charPolyInt]
    split_ifs <;> simp
  have hpt : ∀ᵐ y ∂(Measure.pi fun _ : Fin (N + 1) => ν), |vdm y| * ∏ i, Real.sign (z - y i)
      = (-1) ^ (N + 1) * |vdm y| + 2 * ∑ k, A k y := by
    have hne : ∀ᵐ y ∂(Measure.pi fun _ : Fin (N + 1) => ν), ∀ i, y i ≠ z :=
      ae_all_iff.2 fun i => Measure.ae_eval_ne (μ := fun _ : Fin (N + 1) => ν) i z
    filter_upwards [hne] with y hy
    by_cases hinj : Function.Injective y
    · have h1 := prod_realSign_eq y z Finset.univ hinj.injOn fun i _ => hy i
      rw [h1, Finset.card_univ, Fintype.card_fin]
      simp only [hA, ← Finset.mul_sum]
      ring
    · simp [hA, vdm_eq_zero_of_not_injective hinj]
  rw [integral_congr_ae hpt, integral_add, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun k _ => hAint k]
  · simp only [hAI, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, absVdmInt]
    push_cast; ring
  · exact (integrable_pi_of_continuous ν hν continuous_vdm.abs).const_mul _
  · exact (integrable_finsetSum _ fun k _ => hAint k).const_mul _

omit [NullSingletonClass ν] in
private lemma integral_ite_eq_charPolyInt (ζ : ℝ) :
    ∫ x : Fin N → ℝ, (if ∀ i, x i < ζ then (∏ i, (ζ - x i)) * |vdm x| else 0)
      ∂(Measure.pi fun _ => ν) = charPolyInt N (ν.restrict (Iio ζ)) ζ := by
  simp only [charPolyInt]
  rw [← Measure.restrict_pi_pi, ← integral_indicator (MeasurableSet.univ_pi fun _ =>
    measurableSet_Iio)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Set.indicator, Set.mem_univ_pi, Set.mem_Iio]

omit [NullSingletonClass ν] in
private lemma integrable_max_kernel {t : ℝ} (hν : ∀ᵐ x ∂ν, x ∈ Icc 0 t) :
    Integrable (fun p : ℝ × (Fin N → ℝ) => if ∀ i, p.2 i < p.1 then
      (∏ i, (p.1 - p.2 i)) * |vdm p.2| else 0) (ν.prod (Measure.pi fun _ => ν)) := by
  have h3 := (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => ν) 0)
  rw [← h3.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  change Integrable (fun y : Fin (N + 1) → ℝ => if ∀ i : Fin N, y i.succ < y 0 then
    (∏ i : Fin N, (y 0 - y i.succ)) * |vdm fun i => y i.succ| else 0) _
  refine integrable_pi_of_le ν hν continuous_abs_vdm_split ?_ fun y => ?_
  · refine Measurable.ite ?_ continuous_abs_vdm_split.measurable measurable_const
    have : {y : Fin (N + 1) → ℝ | ∀ i : Fin N, y i.succ < y 0}
        = ⋂ i : Fin N, {y | y i.succ < y 0} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun i =>
      measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply 0)
  · split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _

omit [NullSingletonClass ν] in
/-- Let `ν` be a finite measure on `ℝ` carried by `[0, t]`. The function `ζ ↦ Π_ζ(ζ)` is integrable
with respect to `ν`, where `Π_ζ = charPolyInt N` of the restriction of `ν` to `(-∞, ζ)`. -/
lemma integrable_charPolyInt_restrict {t : ℝ} (hν : ∀ᵐ x ∂ν, x ∈ Icc 0 t) :
    Integrable (fun ζ => charPolyInt N (ν.restrict (Iio ζ)) ζ) ν := by
  have h := (integrable_max_kernel (N := N) ν hν).integral_prod_left
  simpa only [integral_ite_eq_charPolyInt] using h

omit [NullSingletonClass ν] in
/-- Let `ν` be a finite measure on `ℝ` without atoms, carried by `[0, t]`. Then
`∫ |Δ(y)| dν(y₀) ⋯ dν(y_N) = (N + 1) ∫ Π_ζ(ζ) dν(ζ)`, where `Δ = vdm` is the Vandermonde determinant
and `Π_ζ = charPolyInt N` of the restriction of `ν` to `(-∞, ζ)`. -/
lemma absVdmInt_succ_eq {t : ℝ} (hν : ∀ᵐ x ∂ν, x ∈ Icc 0 t) :
    absVdmInt (N + 1) ν = (N + 1) * ∫ ζ, charPolyInt N (ν.restrict (Iio ζ)) ζ ∂ν := by
  classical
  set B : Fin (N + 1) → (Fin (N + 1) → ℝ) → ℝ := fun k y =>
    |vdm y| * (if ∀ i, i ≠ k → y i < y k then 1 else 0) with hB
  have hBperm : ∀ (k : Fin (N + 1)) (y : Fin (N + 1) → ℝ),
      B k y = B 0 (fun i => y (k.cycleRange.symm i)) := by
    intro k y
    simp only [hB, abs_vdm_comp_perm, Fin.cycleRange_symm_zero]
    congr 1
    refine if_congr ⟨fun h i hi => h _ fun h2 => hi ?_, fun h i hi => ?_⟩ rfl rfl
    · exact k.cycleRange.symm.injective (by rw [h2, Fin.cycleRange_symm_zero])
    · have := h (k.cycleRange i) fun h2 => hi (by
        rw [← Fin.cycleRange_symm_zero k, ← h2, Equiv.symm_apply_apply])
      rwa [Equiv.symm_apply_apply] at this
  have hB0 : ∀ y, B 0 y = if ∀ i : Fin N, y i.succ < y 0 then (∏ i : Fin N, (y 0 - y i.succ)) *
      |vdm fun i => y i.succ| else 0 := by
    intro y
    have hiff : (∀ i, i ≠ 0 → y i < y 0) ↔ ∀ i : Fin N, y i.succ < y 0 :=
      ⟨fun h i => h _ (Fin.succ_ne_zero i), fun h i hi => by
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi; exact h j⟩
    simp only [hB, hiff]
    split_ifs with h
    · rw [mul_one, abs_vdm_succ]
      congr 1
      exact Finset.prod_congr rfl fun i _ => abs_of_pos (by linarith [h i])
    · simp
  have hBint0 : Integrable (B 0) (Measure.pi fun _ => ν) := by
    have h3 := (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => ν) 0)
    have h4 := (h3.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2
      (integrable_max_kernel (N := N) ν hν)
    rw [funext hB0]
    exact h4
  have hBint : ∀ k, Integrable (B k) (Measure.pi fun _ => ν) := fun k => by
    have := integrable_comp_perm ν k.cycleRange.symm hBint0
    rwa [← funext (hBperm k)] at this
  have hBI : ∀ k, ∫ y, B k y ∂(Measure.pi fun _ => ν)
      = ∫ ζ, charPolyInt N (ν.restrict (Iio ζ)) ζ ∂ν := by
    intro k
    simp only [hBperm k]
    rw [integral_comp_perm ν k.cycleRange.symm (B 0)]
    simp only [hB0]
    set G : ℝ × (Fin N → ℝ) → ℝ := fun p => if ∀ i, p.2 i < p.1 then
      (∏ i, (p.1 - p.2 i)) * |vdm p.2| else 0 with hG
    have h1 := integral_split ν G
    have h2 : Integrable G (ν.prod (Measure.pi fun _ => ν)) := integrable_max_kernel (N := N) ν hν
    rw [show (∫ y : Fin (N + 1) → ℝ, (if ∀ i : Fin N, y i.succ < y 0 then
      (∏ i : Fin N, (y 0 - y i.succ)) * |vdm fun i => y i.succ| else 0) ∂(Measure.pi fun _ => ν))
      = ∫ y : Fin (N + 1) → ℝ, G (y 0, fun j => y j.succ) ∂(Measure.pi fun _ => ν) from rfl,
      h1, integral_prod _ h2]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    exact integral_ite_eq_charPolyInt ν ζ
  have hpt : ∀ y : Fin (N + 1) → ℝ, |vdm y| = ∑ k, B k y := by
    intro y
    by_cases hinj : Function.Injective y
    · obtain ⟨k, hk⟩ := Finite.exists_max y
      have hk' : ∀ i, i ≠ k → y i < y k := fun i hi =>
        lt_of_le_of_ne (hk i) fun h => hi (hinj h)
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
      · simp only [hB]; rw [ite_eq_left hk', mul_one]
      · intro j _ hj
        simp only [hB]
        rw [ite_eq_right, mul_zero]
        intro h
        exact absurd (h k hj.symm) (not_lt.2 (hk j))
    · simp [hB, vdm_eq_zero_of_not_injective hinj]
  rw [absVdmInt, integral_congr_ae (ae_of_all _ hpt), integral_finsetSum _ fun k _ => hBint k]
  simp only [hBI, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

omit [NullSingletonClass ν] in
/-- Let `ν` be a finite measure on `ℝ` carried by `[0, t]`. There is a real polynomial `p` of degree
at most `N` such that `charPolyInt N ν ζ = p(ζ)` for every real `ζ`. -/
lemma charPolyInt_eq_eval {t : ℝ} (hν : ∀ᵐ x ∂ν, x ∈ Icc 0 t) :
    ∃ p : ℝ[X], p.degree < ((N + 1 : ℕ) : WithBot ℕ) ∧ ∀ ζ, charPolyInt N ν ζ = p.eval ζ := by
  classical
  refine ⟨∑ s ∈ (Finset.univ : Finset (Fin N)).powerset, C (∫ x : Fin N → ℝ,
    (∏ i ∈ Finset.univ \ s, (-x i)) * |vdm x| ∂(Measure.pi fun _ => ν)) * X ^ s.card, ?_, ?_⟩
  · refine mem_degreeLT.1 (Submodule.sum_mem _ fun s _ => mem_degreeLT.2 ?_)
    refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
    have := s.card_le_univ
    rw [Fintype.card_fin] at this
    exact_mod_cast Nat.lt_succ_of_le this
  · intro ζ
    rw [charPolyInt, eval_finsetSum]
    have h1 : ∀ x : Fin N → ℝ, (∏ i, (ζ - x i)) * |vdm x|
        = ∑ s ∈ (Finset.univ : Finset (Fin N)).powerset,
          ζ ^ s.card * ((∏ i ∈ Finset.univ \ s, (-x i)) * |vdm x|) := by
      intro x
      simp only [sub_eq_add_neg, Finset.prod_add, Finset.prod_const, Finset.sum_mul, mul_assoc]
    simp only [h1]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [integral_const_mul, eval_mul, eval_C, eval_pow, eval_X, mul_comm]
    · intro s _
      refine Integrable.const_mul (integrable_pi_of_continuous ν hν ?_) _
      exact (by fun_prop : Continuous fun x : Fin N → ℝ => ∏ i ∈ Finset.univ \ s, (-x i)).mul
        continuous_vdm.abs

omit [NullSingletonClass ν] in
/-- Let `ν` be a finite measure on `ℝ` without atoms, carried by `[0, t]`, and let `f` be a real
polynomial of degree less than `N`. Then
`∫ f(z) (∫ |Δ(y)| ∏ᵢ sign(z - yᵢ) dν(y₁) ⋯ dν(y_N)) dν(z) = 0`, where `Δ = vdm` is the Vandermonde
determinant. -/
lemma integral_signed_orth {t : ℝ} (hν : ∀ᵐ x ∂ν, x ∈ Icc 0 t) {f : ℝ[X]}
    (hf : f.degree < (N : WithBot ℕ)) :
    ∫ z, f.eval z * ∫ y : Fin N → ℝ, |vdm y| * ∏ i, Real.sign (z - y i) ∂(Measure.pi fun _ => ν) ∂ν
      = 0 := by
  have hc : Continuous fun y : Fin (N + 1) → ℝ => f.eval (y 0) * vdm fun i : Fin N => y i.succ :=
    (by fun_prop : Continuous fun y : Fin (N + 1) → ℝ => f.eval (y 0)).mul
      (continuous_vdm.comp (by fun_prop))
  have hm : Measurable fun y : Fin (N + 1) → ℝ =>
      f.eval (y 0) * vdm (fun i : Fin N => y i.succ) * Real.sign (vdm y) :=
    hc.measurable.mul (measurable_realSign.comp continuous_vdm.measurable)
  have hint : Integrable (fun y : Fin (N + 1) → ℝ =>
      f.eval (y 0) * vdm (fun i : Fin N => y i.succ)
          * Real.sign (vdm y)) (Measure.pi fun _ => ν) := by
    refine integrable_pi_of_le ν hν hc hm fun y => ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_realSign_le _)
  have h0 := integral_poly_mul_vdm_eq_zero ν hf hint
  set G : ℝ × (Fin N → ℝ) → ℝ := fun p => f.eval p.1 * (|vdm p.2| * ∏ i, Real.sign (p.1 - p.2 i))
      with hG
  have hGy : ∀ y : Fin (N + 1) → ℝ, G (y 0, fun j => y j.succ)
      = (-1) ^ N * (f.eval (y 0) * vdm (fun i : Fin N => y i.succ) * Real.sign (vdm y)) := by
    intro y
    simp only [hG]
    rw [← realSign_prod, abs_vdm_mul_realSign]; ring
  have h2 : Integrable G (ν.prod (Measure.pi fun _ => ν)) := by
    have h3 := (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => ν) 0)
    rw [← h3.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    convert hint.const_mul ((-1) ^ N) using 1
    funext y; exact hGy y
  have h1 := integral_split ν G
  simp only [hGy] at h1
  rw [integral_const_mul, h0, mul_zero, integral_prod _ h2] at h1
  rw [h1]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [hG]
  rw [integral_const_mul]

end Finite

section Nu

variable (b : ℕ)

/-- The measure `x^b e^{-x/2} dx` on the interval `(0, t)`. -/
def halfMeasure (t : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo 0 t)).withDensity fun x => ENNReal.ofReal (halfWeight b x)

private lemma halfMeasure_ac (t : ℝ) : halfMeasure b t ≪ volume.restrict (Ioo 0 t) :=
    withDensity_absolutelyContinuous _ _

/-- The measure `x^b e^{-x/2} dx` on `(0, t)` is finite. -/
instance instIsFiniteMeasureHalfMeasure (t : ℝ) : IsFiniteMeasure (halfMeasure b t) := by
  refine isFiniteMeasure_withDensity_ofReal ?_
  have : IntegrableOn (halfWeight b) (Icc 0 t) :=
      (halfWeight b).continuous.continuousOn.integrableOn_Icc
  exact (this.mono_set Ioo_subset_Icc_self).2

/-- The measure `x^b e^{-x/2} dx` on `(0, t)` has no atoms. -/
instance instNullSingletonClassHalfMeasure (t : ℝ) : NullSingletonClass (halfMeasure b t) :=
  ⟨fun x => (halfMeasure_ac b t) (measure_singleton x)⟩

/-- The measure `halfMeasure b t`, that is `x^b e^{-x/2} dx` on `(0, t)`, is carried by the open
interval `(0, t)`. -/
lemma ae_halfMeasure_mem (t : ℝ) : ∀ᵐ x ∂(halfMeasure b t), x ∈ Ioo 0 t :=
  (halfMeasure_ac b t).ae_le (ae_restrict_mem measurableSet_Ioo)

/-- The measure `halfMeasure b t`, that is `x^b e^{-x/2} dx` on `(0, t)`, is carried by the closed
interval `[0, t]`. -/
lemma ae_halfMeasure_mem' (t : ℝ) : ∀ᵐ x ∂(halfMeasure b t), x ∈ Icc 0 t := by
  filter_upwards [ae_halfMeasure_mem b t] with x hx using Ioo_subset_Icc_self hx

/-- For `t ≥ 0` and every function `g : ℝ → ℝ`, the integral of `g` with respect to
`halfMeasure b t` is `∫₀ᵗ g(x) x^b e^{-x/2} dx`; when `g` is not integrable, both integrals count as
`0`. -/
lemma integral_halfMeasure {t : ℝ} (ht : 0 ≤ t) (g : ℝ → ℝ) :
    ∫ x, g x ∂(halfMeasure b t) = ∫ x in (0:ℝ)..t, g x * halfWeight b x := by
  rw [halfMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), intervalIntegral.integral_of_le ht,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (halfWeight_pos b hx.1).le, mul_comm]

/-- For `ζ ≤ t`, the restriction of `halfMeasure b t` to `(-∞, ζ)` is `halfMeasure b ζ`. -/
lemma halfMeasure_restrict {ζ t : ℝ} (h : ζ ≤ t) :
    (halfMeasure b t).restrict (Iio ζ) = halfMeasure b ζ := by
  rw [halfMeasure, halfMeasure, restrict_withDensity measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio]
  congr 2
  ext x; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
  constructor
  · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans_le h⟩

end Nu

end

end MathlibExt.Probability.TracyWidom
