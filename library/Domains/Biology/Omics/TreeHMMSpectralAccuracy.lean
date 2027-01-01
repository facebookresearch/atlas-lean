/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.TreeHMMSpectral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib
import MathlibExt.Probability.Concentration.BoundedDifferences

/-!
# Finite-sample accuracy of product-projection spectral learning for tree HMMs

C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large Structured HMMs
for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix D, Theorem 2, with Algorithms 1
and 2 and the model of Section 2. The tensor power step of Algorithm 3 is an abstract routine
with a robust recovery guarantee, `IsRobustDecomposer`, as in
`Domains.Biology.Omics.TreeHMMSpectral`.

## Main result

`WantedExt.Biology.TreeHMMSpectralWanted.finiteSample` is the finite-sample guarantee. It moves
here byte for byte from `WantedExt.Biology.TreeHMMSpectralWanted`, where it was a wanted
statement; the consistency statement `WantedExt.Biology.TreeHMMSpectralWanted.consistency`
stays there. Every other declaration of this module is private.

## Proof outline

The proof is derived here for the abstract interface `IsRobustDecomposer`. It has a
probabilistic part and a deterministic part, joined by one number `ε₀`, a common
upper bound on the event `Good` for the deviations of the empirical moments from their population
values.

* **Concentration.** Each moment that Algorithms 1 and 2 use is the average over the sample of
  a finite-valued feature of one observation triple. McDiarmid's inequality on finite product
  spaces (`mcdiarmid_product_general`) bounds the Euclidean deviation of the empirical
  frequencies of each feature by `(1 + √log (1 / δ')) / √N`, and a union bound over the at
  most `9 · card V` features yields, with probability at least `1 - δ`, the event `Good` on which
  every moment deviates by at most `ε₀ = (1 + √log (9 · card V / δ)) / √N`.
* **Operator and tensor norms.** `IsOpNormLE` and `IsTensorOpNormLE` satisfy the usual calculus
  (products, sums, transposes, triple contractions). The singular value hypotheses `σ₁`,
  `σ₂`, `σ₃` give lower bounds for the Kronecker projections along each root-to-node path.
* **Symmetrized moments.** On `Good`, the symmetrizers and the symmetrized second and third
  moments are close to their population values, with errors `O(ε₀ / σ₃²)` and
  `O(ε₀ / σ₃³)`. The absolute second-moment bound controls the whitening matrix `W`.
* **Weighted bound.** Column `h` of the forward path matrix has entries of total mass
  `P(h)`, the probability of the path state `h`, and every column of the backward path matrix
  has total mass `1`. The resulting `ℓ¹`-gain bound `‖A v‖ ≤ ∑ₕ P(h) |vₕ|` leaves only a factor
  `π_min⁻¹ᐟ²` in the error of the whitened second and third moments, which is
  `O(ε₀ / (σ₃² σ₁ √π_min))`. The accuracy `ε` therefore needs no upper restriction.
* **Recovery.** After orthogonalization, the whitened tensor is within `O(ε₀ / (σ₃² σ₁ π_min))` of
  an orthogonal decomposition; the robust decomposer recovers its columns up to a permutation, which
  gives the columns of `Ôᵘ` and then `‖Oᵘ - Ôᵘ Π^{σ u}‖`.
* **Algorithm 2.** The estimates are left pseudoinverse images of the empirical moments;
  their errors follow from the accuracy of `Ôᵘ` and from `ε₀`.
* **Constants.** The sample-size bound turns into the numerical conditions on `ε₀` by
  elementary arithmetic, with `C = 40 / a ^ 2` and
  `a = min c₀ 1 / (2 * 10 ^ 8 * (max C₀ 0 + 1))`. The degenerate cases `card V = 0` and
  `m = 0` are checked separately.

## References

* C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large Structured
  HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix D, Theorem 2.
* A. Anandkumar, R. Ge, D. Hsu, S. M. Kakade and M. Telgarsky, *Tensor decompositions for
  learning latent variable models*, J. Mach. Learn. Res. 15 (2014), Theorem 5.1.
-/

@[expose] public section

namespace Domains.Biology.Omics.TreeHMMSpectralAccuracy

/-! ### Product weights and McDiarmid's tail bound -/

section

open Finset ProbabilityTheory MeasureTheory
open scoped BigOperators ENNReal NNReal

variable {Y : Type*} [Fintype Y]

/-- Product weight of a tuple. -/
private def pw (p : Y → ℝ) {N : ℕ} (y : Fin N → Y) : ℝ := ∏ i, p (y i)

private lemma sum_pw_succ (p : Y → ℝ) (N : ℕ) (F : (Fin (N + 1) → Y) → ℝ) :
    ∑ y, pw p y * F y = ∑ a, p a * ∑ y' : Fin N → Y, pw p y' * F (Fin.cons a y') := by
  classical
  rw [← (Fin.consEquiv fun _ : Fin (N + 1) => Y).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  simp only [pw, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

private lemma sum_pw_eq_one (p : Y → ℝ) (hp1 : ∑ a, p a = 1) (N : ℕ) :
    ∑ y : Fin N → Y, pw p y = 1 := by
  classical
  have := Fintype.prod_sum (fun (_ : Fin N) (a : Y) => p a)
  simp only [pw]
  rw [← this]
  simp [hp1]

omit [Fintype Y] in
private lemma pw_nonneg (p : Y → ℝ) (hp0 : ∀ a, 0 ≤ p a) {N : ℕ} (y : Fin N → Y) : 0 ≤ pw p y :=
  Finset.prod_nonneg fun _i _ => hp0 _

/-- Tail bound for functions with bounded differences on a finite product space with identical
weights, from McDiarmid's inequality for finite product spaces. -/
private theorem mcdiarmid_tail [Nonempty Y] (p : Y → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) {c : ℝ} (hc : 0 < c) {N : ℕ} (f : (Fin N → Y) → ℝ)
    (hf : ∀ (y y' : Fin N → Y) (j : Fin N), (∀ i, i ≠ j → y i = y' i) → |f y - f y'| ≤ c)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ y, (if ∑ y', pw p y' * f y' + t ≤ f y then pw p y else 0) ≤
      Real.exp (-(2 * t ^ 2) / (N * c ^ 2)) := by
  rcases ht.eq_or_lt with rfl | htpos
  · have h1 : ∑ y, (if ∑ y', pw p y' * f y' + 0 ≤ f y then pw p y else 0) ≤
        ∑ y : Fin N → Y, pw p y :=
      Finset.sum_le_sum fun y _ => by split_ifs <;> simp [pw_nonneg p hp0 y]
    rw [sum_pw_eq_one p hp1] at h1
    simpa using h1
  · have h := mcdiarmid_product_general
      (α := fun _ : Fin N => Y) (fun _ => p) (fun _ _ => hp0 _) (fun _ => hp1) f
      (fun _ => c) (fun _ => hc.le) t htpos (fun i x y hxy => hf x y i hxy)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    rw [Finset.sum_filter] at h
    have e : ∀ y, (t ≤ f y - ∑ y', (∏ i, p (y' i)) * f y') ↔
        ∑ y', pw p y' * f y' + t ≤ f y := by
      intro y; simp only [pw]; constructor <;> intro h <;> linarith
    simp only [e] at h
    simpa [pw, neg_mul] using h

end

/-! ### Euclidean norm and empirical frequencies -/

section

open Finset ProbabilityTheory MeasureTheory
open scoped BigOperators ENNReal NNReal

section Emp

variable {Y Z : Type*} [Fintype Y] [Fintype Z] [DecidableEq Z]

/-- Euclidean norm of a function on a finite type. -/
private noncomputable def l2n (v : Z → ℝ) : ℝ := √(∑ z, v z ^ 2)

omit [DecidableEq Z] in
private lemma l2n_eq_norm (v : Z → ℝ) : l2n v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ Z)‖ := by
  classical
  rw [EuclideanSpace.norm_eq, l2n]
  simp [Real.norm_eq_abs, sq_abs]

omit [DecidableEq Z] in
private lemma l2n_nonneg (v : Z → ℝ) : 0 ≤ l2n v := Real.sqrt_nonneg _

omit [DecidableEq Z] in
private lemma l2n_add_le (v w : Z → ℝ) : l2n (fun z => v z + w z) ≤ l2n v + l2n w := by
  classical
  simp only [l2n_eq_norm]
  have : (WithLp.toLp 2 (fun z => v z + w z) : EuclideanSpace ℝ Z) =
      WithLp.toLp 2 v + WithLp.toLp 2 w := rfl
  rw [this]
  exact norm_add_le _ _

omit [DecidableEq Z] in
private lemma abs_l2n_sub_le (v w : Z → ℝ) : |l2n v - l2n w| ≤ l2n (fun z => v z - w z) := by
  classical
  simp only [l2n_eq_norm]
  have : (WithLp.toLp 2 (fun z => v z - w z) : EuclideanSpace ℝ Z) =
      WithLp.toLp 2 v - WithLp.toLp 2 w := rfl
  rw [this]
  exact abs_norm_sub_norm_le _ _

omit [DecidableEq Z] in
private lemma l2n_sq (v : Z → ℝ) : l2n v ^ 2 = ∑ z, v z ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _z _ => sq_nonneg _)

/-- Weight of a value of `φ`. -/
private noncomputable def pphi (p : Y → ℝ) (φ : Y → Z) (z : Z) : ℝ := ∑ x,
    if φ x = z then p x else 0

/-- Empirical frequency of a value of `φ`. -/
private noncomputable def emp (φ : Y → Z) {N : ℕ} (y : Fin N → Y) (z : Z) : ℝ :=
  (∑ i, if φ (y i) = z then (1 : ℝ) else 0) / N

/-- The deviation of the empirical frequencies from the weights. -/
private noncomputable def fdev (p : Y → ℝ) (φ : Y → Z) {N : ℕ} (y : Fin N → Y) : ℝ :=
  l2n fun z => emp φ y z - pphi p φ z

private lemma sum_pphi (p : Y → ℝ) (φ : Y → Z) : ∑ z, pphi p φ z = ∑ x, p x := by
  unfold pphi
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp

omit [Fintype Z] in
private lemma pphi_nonneg (p : Y → ℝ) (hp0 : ∀ a, 0 ≤ p a) (φ : Y → Z) (z : Z) : 0 ≤ pphi p φ z :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> simp [hp0 x]

private lemma fdev_diff {N : ℕ} (hN : 0 < N) (p : Y → ℝ) (φ : Y → Z) (y y' : Fin N → Y) (j : Fin N)
    (hj : ∀ i, i ≠ j → y i = y' i) : |fdev p φ y - fdev p φ y'| ≤ √2 / N := by
  have h1 := abs_l2n_sub_le (fun z => emp φ y z - pphi p φ z) (fun z => emp φ y' z - pphi p φ z)
  refine h1.trans ?_
  have hz : ∀ z, emp φ y z - emp φ y' z =
      ((if φ (y j) = z then 1 else 0) - (if φ (y' j) = z then 1 else 0)) / N := by
    intro z
    simp only [emp, ← sub_div]
    congr 1
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single j]
    · intro i _ hi; rw [hj i hi]; simp
    · simp
  have hsq : ∑ z, (emp φ y z - pphi p φ z - (emp φ y' z - pphi p φ z)) ^ 2 ≤ 2 / (N : ℝ) ^ 2 := by
    have e : ∀ z, (emp φ y z - pphi p φ z - (emp φ y' z - pphi p φ z)) ^ 2 =
        ((if φ (y j) = z then 1 else 0) - (if φ (y' j) = z then 1 else 0)) ^ 2 / (N : ℝ) ^ 2 := by
      intro z
      have := hz z
      rw [show emp φ y z - pphi p φ z - (emp φ y' z - pphi p φ z) = emp φ y z - emp φ y' z by ring,
        this, div_pow]
    simp only [e, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    by_cases h : φ (y j) = φ (y' j)
    · simp [h]
    · have : ∑ z, ((if φ (y j) = z then (1 : ℝ) else 0) - (if φ (y' j) = z then 1 else 0)) ^ 2 =
          2 := by
        rw [Finset.sum_eq_add (φ (y j)) (φ (y' j)) h]
        · simp [h, Ne.symm h]; norm_num
        · intro z _ hz; simp [Ne.symm hz.1, Ne.symm hz.2]
        · simp
        · simp
      rw [this]
  have : l2n (fun z => emp φ y z - pphi p φ z - (emp φ y' z - pphi p φ z)) ≤ √2 / N := by
    unfold l2n
    calc √(∑ z, (emp φ y z - pphi p φ z - (emp φ y' z - pphi p φ z)) ^ 2)
        ≤ √(2 / (N : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = √2 / N := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_sq (by positivity)]
  exact this

end Emp

end

/-! ### Centered sums of independent summands -/

section

open Finset ProbabilityTheory MeasureTheory
open scoped BigOperators ENNReal NNReal

variable {Y Z : Type*} [Fintype Y] [Fintype Z] [DecidableEq Z]

private lemma sum_pw_lin (p : Y → ℝ) (hp1 : ∑ a, p a = 1) (ξ : Y → ℝ) (hξ : ∑ a, p a * ξ a = 0) :
    ∀ N : ℕ, ∑ y : Fin N → Y, pw p y * (∑ i, ξ (y i)) = 0 := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_pw_succ p N (fun y => ∑ i, ξ (y i))]
    have e : ∀ (a : Y) (y' : Fin N → Y), (∑ i, ξ ((Fin.cons a y' : Fin (N + 1) → Y) i)) =
        ξ a + (∑ i, ξ (y' i)) := by
      intro a y'
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
    simp only [e, mul_add, Finset.sum_add_distrib]
    rw [ih]
    have h1 : ∀ a : Y, ∑ y' : Fin N → Y, pw p y' * ξ a = ξ a := by
      intro a; rw [← Finset.sum_mul, sum_pw_eq_one p hp1, one_mul]
    simp only [h1, mul_zero, Finset.sum_const_zero, add_zero]
    exact hξ

private lemma sum_pw_sq (p : Y → ℝ) (hp1 : ∑ a, p a = 1) (ξ : Y → ℝ) (hξ : ∑ a, p a * ξ a = 0) :
    ∀ N : ℕ, ∑ y : Fin N → Y, pw p y * (∑ i, ξ (y i)) ^ 2 = N * ∑ a, p a * ξ a ^ 2 := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_pw_succ p N (fun y => (∑ i, ξ (y i)) ^ 2)]
    have e : ∀ (a : Y) (y' : Fin N → Y), (∑ i, ξ ((Fin.cons a y' : Fin (N + 1) → Y) i)) ^ 2 =
        ξ a ^ 2 + 2 * ξ a * (∑ i, ξ (y' i)) + (∑ i, ξ (y' i)) ^ 2 := by
      intro a y'
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring
    have inner : ∀ a : Y, ∑ y' : Fin N → Y, pw p y' *
        (ξ a ^ 2 + 2 * ξ a * (∑ i, ξ (y' i)) + (∑ i, ξ (y' i)) ^ 2) =
        ξ a ^ 2 + (N * ∑ b, p b * ξ b ^ 2) := by
      intro a
      have h0 := sum_pw_lin p hp1 ξ hξ N
      calc ∑ y' : Fin N → Y, pw p y' * (ξ a ^ 2 + 2 * ξ a * (∑ i, ξ (y' i)) +
              (∑ i, ξ (y' i)) ^ 2)
          = ∑ y' : Fin N → Y, (ξ a ^ 2 * pw p y' + 2 * ξ a * (pw p y' * (∑ i, ξ (y' i))) +
              pw p y' * (∑ i, ξ (y' i)) ^ 2) := Finset.sum_congr rfl fun y' _ => by ring
        _ = ξ a ^ 2 * ∑ y' : Fin N → Y, pw p y' +
            2 * ξ a * ∑ y' : Fin N → Y, pw p y' * (∑ i, ξ (y' i)) +
            ∑ y' : Fin N → Y, pw p y' * (∑ i, ξ (y' i)) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum]
        _ = _ := by rw [sum_pw_eq_one p hp1, h0, ih]; ring
    simp only [e, inner]
    calc ∑ a, p a * (ξ a ^ 2 + (N * ∑ b, p b * ξ b ^ 2))
        = ∑ a, p a * ξ a ^ 2 + (N * ∑ b, p b * ξ b ^ 2) * ∑ a, p a := by
          simp only [mul_add, Finset.sum_add_distrib]
          congr 1
          rw [← Finset.sum_mul, mul_comm]
      _ = ((N + 1 : ℕ) : ℝ) * ∑ a, p a * ξ a ^ 2 := by rw [hp1]; push_cast; ring

end

/-! ### Concentration of the deviation of empirical frequencies -/

section

open Finset ProbabilityTheory MeasureTheory
open scoped BigOperators ENNReal NNReal

variable {Y Z : Type*} [Fintype Y] [Fintype Z] [DecidableEq Z]

private lemma expect_fdev_sq (p : Y → ℝ) (_hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (φ : Y → Z)
    {N : ℕ} (hN : 0 < N) :
    ∑ y : Fin N → Y, pw p y * fdev p φ y ^ 2 ≤ 1 / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set ξ : Z → Y → ℝ := fun z x => (if φ x = z then 1 else 0) - pphi p φ z with hξ
  have hξ0 : ∀ z, ∑ a, p a * ξ z a = 0 := by
    intro z
    simp only [hξ, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1]
    unfold pphi
    simp only [mul_ite, mul_one, mul_zero]
    ring
  have hξ2 : ∀ z, ∑ a, p a * ξ z a ^ 2 ≤ pphi p φ z := by
    intro z
    have e : ∑ a, p a * ξ z a ^ 2 = pphi p φ z - pphi p φ z ^ 2 := by
      have h1 : ∑ a, p a * ξ z a ^ 2 = ∑ a, (p a * (if φ a = z then 1 else 0) *
          (1 - 2 * pphi p φ z) + p a * pphi p φ z ^ 2) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [hξ]
        split_ifs <;> ring
      rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hp1]
      have : ∑ a, p a * (if φ a = z then (1 : ℝ) else 0) = pphi p φ z := by
        unfold pphi; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
      rw [this]; ring
    rw [e]; nlinarith [sq_nonneg (pphi p φ z)]
  have hemp : ∀ (z : Z) (y : Fin N → Y), emp φ y z - pphi p φ z = (∑ i, ξ z (y i)) / N := by
    intro z y
    simp only [emp, hξ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hf2 : ∀ y : Fin N → Y, fdev p φ y ^ 2 = ∑ z, ((∑ i, ξ z (y i)) / N) ^ 2 := by
    intro y
    unfold fdev
    rw [l2n_sq]
    exact Finset.sum_congr rfl fun z _ => by rw [hemp]
  calc ∑ y : Fin N → Y, pw p y * fdev p φ y ^ 2
      = ∑ z, ∑ y : Fin N → Y, pw p y * ((∑ i, ξ z (y i)) / N) ^ 2 := by
        simp only [hf2, Finset.mul_sum]
        rw [Finset.sum_comm]
    _ = ∑ z, (N * ∑ a, p a * ξ z a ^ 2) / (N : ℝ) ^ 2 := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← sum_pw_sq p hp1 (ξ z) (hξ0 z) N, Finset.sum_div]
        exact Finset.sum_congr rfl fun y _ => by rw [div_pow]; ring
    _ ≤ ∑ z, (N * pphi p φ z) / (N : ℝ) ^ 2 :=
        Finset.sum_le_sum fun z _ => div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hξ2 z) hNr.le) (by positivity)
    _ = 1 / N := by
        rw [← Finset.sum_div, ← Finset.mul_sum, sum_pphi, hp1]
        field_simp

private lemma expect_fdev (p : Y → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (φ : Y → Z)
    {N : ℕ} (hN : 0 < N) :
    ∑ y : Fin N → Y, pw p y * fdev p φ y ≤ 1 / √N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set m := ∑ y : Fin N → Y, pw p y * fdev p φ y with hm
  have h1 := expect_fdev_sq p hp0 hp1 φ hN
  have h2 : m ^ 2 ≤ ∑ y : Fin N → Y, pw p y * fdev p φ y ^ 2 := by
    have : 0 ≤ ∑ y : Fin N → Y, pw p y * (fdev p φ y - m) ^ 2 :=
      Finset.sum_nonneg fun y _ => mul_nonneg (pw_nonneg p hp0 y) (sq_nonneg _)
    have e : ∑ y : Fin N → Y, pw p y * (fdev p φ y - m) ^ 2 =
        ∑ y : Fin N → Y, pw p y * fdev p φ y ^ 2 - m ^ 2 := by
      have : ∀ y : Fin N → Y, pw p y * (fdev p φ y - m) ^ 2 =
          pw p y * fdev p φ y ^ 2 - 2 * m * (pw p y * fdev p φ y) + m ^ 2 * pw p y := by
        intro y; ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_pw_eq_one p hp1, ← hm]
      ring
    linarith
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun y _ => mul_nonneg (pw_nonneg p hp0 y)
    (l2n_nonneg _)
  have : m ^ 2 ≤ (1 / √N) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hNr.le]; simpa using h2.trans h1
  exact (pow_le_pow_iff_left₀ hm0 (by positivity) (by norm_num)).1 this

/-- Concentration of the empirical frequencies of `φ` in Euclidean norm. -/
private theorem emp_conc (p : Y → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (φ : Y → Z)
    {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) :
    ∑ y : Fin N → Y, (if 1 / √N + t ≤ fdev p φ y then pw p y else 0) ≤
      Real.exp (-(N * t ^ 2)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have : Nonempty Y := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hp1
  have hc : 0 < √2 / N := by positivity
  have hf := fun y y' j hj => fdev_diff hN p φ y y' j hj
  have hmc := mcdiarmid_tail p hp0 hp1 hc (fun y => fdev p φ y) hf ht
  have hE := expect_fdev p hp0 hp1 φ hN
  refine le_trans ?_ (hmc.trans (le_of_eq ?_))
  · refine Finset.sum_le_sum fun y _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 (by linarith)
    · exact pw_nonneg p hp0 y
    · exact le_rfl
  · congr 1
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    field_simp

end

/-! ### Samples as product weights -/

section

open Finset ProbabilityTheory MeasureTheory
open scoped BigOperators ENNReal NNReal

variable {Y Z : Type*} [Fintype Y] [Fintype Z] [DecidableEq Z]

/-- The probability of an event about the first `N` samples is a sum of product weights. -/
private lemma real_eq_sum_pw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure
    P]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (X : ℕ → Ω → Y) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (p : Y → ℝ) (hlaw : ∀ i x, P.real {ω | X i ω = x} = p x) (N : ℕ)
    (Q : (Fin N → Y) → Prop) [DecidablePred Q] :
    P.real {ω | Q (fun i : Fin N => X i ω)} = ∑ y : Fin N → Y, if Q y then pw p y else 0 := by
  classical
  have hmeas : Measurable fun ω => (fun i : Fin N => X i ω) :=
    measurable_pi_iff.2 fun i => hX i
  have hind' : iIndepFun (fun (i : Fin N) => X (i : ℕ)) P := hind.precomp Fin.val_injective
  have hcyl : ∀ y : Fin N → Y, P.real {ω | (fun i : Fin N => X i ω) = y} = pw p y := by
    intro y
    have h1 : {ω | (fun i : Fin N => X i ω) = y} = ⋂ i ∈ (Finset.univ : Finset (Fin N)),
        (fun ω => X (i : ℕ) ω) ⁻¹' {y i} := by
      ext ω; simp [funext_iff]
    rw [h1, measureReal_def, (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hind') Finset.univ
      (fun i _ => measurableSet_singleton (y i)), ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← measureReal_def]
    exact hlaw i (y i)
  have hset : {ω | Q (fun i : Fin N => X i ω)} = ⋃ y ∈ (Finset.univ.filter Q),
      {ω | (fun i : Fin N => X i ω) = y} := by
    ext ω; simp
  rw [hset, measureReal_biUnion_finset]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp [hcyl]
  · intro y _ y' _ hyy'
    refine Set.disjoint_left.2 fun ω h1 h2 => hyy' ?_
    simp only [Set.mem_ofPred_eq] at h1 h2
    rw [← h1, ← h2]
  · intro y _
    exact hmeas (measurableSet_singleton y)

end

/-! ### Concentration for independent identically distributed samples -/

section

open Finset ProbabilityTheory MeasureTheory
open scoped BigOperators ENNReal NNReal

variable {Y Z : Type*} [Fintype Y] [Fintype Z] [DecidableEq Z]

/-- **Concentration of the empirical frequencies of a function of iid samples.** -/
private theorem conc_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (X : ℕ → Ω → Y)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (p : Y → ℝ)
    (hlaw : ∀ i x, P.real {ω | X i ω = x} = p x) (φ : Y → Z) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    P.real {ω | (1 + √(Real.log (1 / δ))) / √N ≤ fdev p φ (fun i : Fin N => X i ω)} ≤ δ := by
  classical
  have hp0 : ∀ a, 0 ≤ p a := fun a => by rw [← hlaw 0 a]; exact measureReal_nonneg
  have hp1 : ∑ a, p a = 1 := by
    have := sum_measureReal_preimage_singleton (μ := P) (Finset.univ : Finset Y)
      (f := X 0) (fun y _ => hX 0 (measurableSet_singleton y))
    rw [Finset.coe_univ, Set.preimage_univ] at this
    have h2 : ∑ a, p a = ∑ b ∈ (Finset.univ : Finset Y), P.real (X 0 ⁻¹' {b}) :=
      Finset.sum_congr rfl fun a _ => (hlaw 0 a).symm
    rw [h2, this]
    simp
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set L := Real.log (1 / δ) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hq := real_eq_sum_pw X hX hind p hlaw N
    (fun y => (1 + √L) / √N ≤ fdev p φ y)
  rw [hq]
  have h1 := emp_conc p hp0 hp1 φ hN (t := √L / √N) (by positivity)
  have e : 1 / √N + √L / √N = (1 + √L) / √N := by ring
  rw [e] at h1
  refine h1.trans ?_
  have : (N : ℝ) * (√L / √N) ^ 2 = L := by
    rw [div_pow, Real.sq_sqrt hL0, Real.sq_sqrt hNr.le]
    field_simp
  rw [this, hL, one_div, Real.log_inv, neg_neg, Real.exp_log hδ]

end

/-! ### Operator norm calculus -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral

section Norm

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq ι] [DecidableEq κ]
  [DecidableEq μ]

omit [DecidableEq ι] in
private lemma l2n_sq_dot (x : ι → ℝ) : l2n x ^ 2 = x ⬝ᵥ x := by
  classical
  classical
  rw [l2n_sq]; simp [dotProduct, sq]

omit [DecidableEq ι] in
private lemma dot_le_l2n (x y : ι → ℝ) : x ⬝ᵥ y ≤ l2n x * l2n y := by
  classical
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) x y
  have h2 : (x ⬝ᵥ y) ^ 2 ≤ (l2n x * l2n y) ^ 2 := by
    rw [mul_pow, l2n_sq, l2n_sq]; simpa [dotProduct, sq] using h
  exact (abs_le_of_sq_le_sq' h2 (mul_nonneg (l2n_nonneg _) (l2n_nonneg _))).2

omit [DecidableEq ι] [DecidableEq κ] in
private lemma isOpNormLE_iff (A : Matrix ι κ ℝ) (ε : ℝ) :
    IsOpNormLE A ε ↔ 0 ≤ ε ∧ ∀ x : κ → ℝ, l2n (A *ᵥ x) ≤ ε * l2n x := by
  classical
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun x => ?_⟩
    have := h x
    rw [← l2n_sq_dot, ← l2n_sq_dot, ← mul_pow] at this
    exact (pow_le_pow_iff_left₀ (l2n_nonneg _) (mul_nonneg h0 (l2n_nonneg x)) two_ne_zero).1 this
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun x => ?_⟩
    rw [← l2n_sq_dot, ← l2n_sq_dot, ← mul_pow]
    exact pow_le_pow_left₀ (l2n_nonneg _) (h x) 2

omit [DecidableEq ι] [DecidableEq κ] in
private lemma opn_mulVec {A : Matrix ι κ ℝ} {a : ℝ} (h : IsOpNormLE A a) (x : κ → ℝ) :
    l2n (A *ᵥ x) ≤ a * l2n x := ((isOpNormLE_iff A a).1 h).2 x

omit [DecidableEq ι] [DecidableEq κ] in
private lemma opn_nonneg {A : Matrix ι κ ℝ} {a : ℝ} (h : IsOpNormLE A a) : 0 ≤ a := h.1

omit [DecidableEq ι] [DecidableEq κ] in
private lemma opn_mono {A : Matrix ι κ ℝ} {a b : ℝ} (h : IsOpNormLE A a) (hab : a ≤ b) :
    IsOpNormLE A b := by
  classical
  rw [isOpNormLE_iff] at *
  exact ⟨h.1.trans hab, fun x => (h.2 x).trans (mul_le_mul_of_nonneg_right hab (l2n_nonneg x))⟩

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] in
private lemma opn_mul {A : Matrix ι κ ℝ} {B : Matrix κ μ ℝ} {a b : ℝ} (hA : IsOpNormLE A a)
    (hB : IsOpNormLE B b) : IsOpNormLE (A * B) (a * b) := by
  classical
  rw [isOpNormLE_iff] at *
  refine ⟨mul_nonneg hA.1 hB.1, fun x => ?_⟩
  rw [← Matrix.mulVec_mulVec]
  calc l2n (A *ᵥ (B *ᵥ x)) ≤ a * l2n (B *ᵥ x) := hA.2 _
    _ ≤ a * (b * l2n x) := mul_le_mul_of_nonneg_left (hB.2 x) hA.1
    _ = a * b * l2n x := by ring

omit [DecidableEq ι] [DecidableEq κ] in
private lemma opn_add {A B : Matrix ι κ ℝ} {a b : ℝ} (hA : IsOpNormLE A a) (hB : IsOpNormLE B b) :
    IsOpNormLE (A + B) (a + b) := by
  classical
  rw [isOpNormLE_iff] at *
  refine ⟨add_nonneg hA.1 hB.1, fun x => ?_⟩
  rw [Matrix.add_mulVec]
  calc l2n (A *ᵥ x + B *ᵥ x) ≤ l2n (A *ᵥ x) + l2n (B *ᵥ x) := l2n_add_le _ _
    _ ≤ a * l2n x + b * l2n x := add_le_add (hA.2 x) (hB.2 x)
    _ = (a + b) * l2n x := by ring

omit [DecidableEq ι] in
private lemma l2n_neg (x : ι → ℝ) : l2n (-x) = l2n x := by
  classical
  unfold l2n; simp

omit [DecidableEq ι] in
private lemma l2n_smul (r : ℝ) (x : ι → ℝ) : l2n (r • x) = |r| * l2n x := by
  classical
  unfold l2n
  have : ∑ z, (r • x) z ^ 2 = r ^ 2 * ∑ z, x z ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  rw [this, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

omit [DecidableEq ι] [DecidableEq κ] in
private lemma opn_neg {A : Matrix ι κ ℝ} {a : ℝ} (hA : IsOpNormLE A a) : IsOpNormLE (-A) a := by
  classical
  rw [isOpNormLE_iff] at *
  refine ⟨hA.1, fun x => ?_⟩
  rw [Matrix.neg_mulVec, l2n_neg]; exact hA.2 x

omit [DecidableEq ι] [DecidableEq κ] in
private lemma opn_sub {A B : Matrix ι κ ℝ} {a b : ℝ} (hA : IsOpNormLE A a) (hB : IsOpNormLE B b) :
    IsOpNormLE (A - B) (a + b) := by
  classical
  rw [sub_eq_add_neg]; exact opn_add hA (opn_neg hB)

omit [DecidableEq ι] [DecidableEq κ] in
private lemma opn_smul (r : ℝ) {A : Matrix ι κ ℝ} {a : ℝ} (hA : IsOpNormLE A a) :
    IsOpNormLE (r • A) (|r| * a) := by
  classical
  rw [isOpNormLE_iff] at *
  refine ⟨mul_nonneg (abs_nonneg r) hA.1, fun x => ?_⟩
  rw [Matrix.smul_mulVec, l2n_smul]
  calc |r| * l2n (A *ᵥ x) ≤ |r| * (a * l2n x) := mul_le_mul_of_nonneg_left (hA.2 x) (abs_nonneg r)
    _ = |r| * a * l2n x := by ring

omit [DecidableEq ι] [DecidableEq κ] in
private lemma opn_zero : IsOpNormLE (0 : Matrix ι κ ℝ) 0 := by
  classical
  rw [isOpNormLE_iff]; refine ⟨le_rfl, fun x => ?_⟩
  simp [l2n]

private lemma opn_one : IsOpNormLE (1 : Matrix ι ι ℝ) 1 := by
  classical
  rw [isOpNormLE_iff]; exact ⟨zero_le_one, fun x => by simp⟩

omit [DecidableEq ι] [DecidableEq κ] in
private lemma opn_transpose {A : Matrix ι κ ℝ} {a : ℝ} (hA : IsOpNormLE A a) : IsOpNormLE Aᵀ a := by
  classical
  rw [isOpNormLE_iff] at *
  refine ⟨hA.1, fun y => ?_⟩
  set z := Aᵀ *ᵥ y with hz
  have h1 : z ⬝ᵥ z = y ⬝ᵥ (A *ᵥ z) := by
    rw [Matrix.dotProduct_mulVec y A z, ← Matrix.mulVec_transpose]
  have h2 : l2n z ^ 2 ≤ (a * l2n y) * l2n z := by
    rw [l2n_sq_dot, h1]
    calc y ⬝ᵥ (A *ᵥ z) ≤ l2n y * l2n (A *ᵥ z) := dot_le_l2n _ _
      _ ≤ l2n y * (a * l2n z) := mul_le_mul_of_nonneg_left (hA.2 z) (l2n_nonneg _)
      _ = (a * l2n y) * l2n z := by ring
  rcases (l2n_nonneg z).eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg hA.1 (l2n_nonneg _)
  · exact le_of_mul_le_mul_right (by nlinarith) hpos

omit [DecidableEq ι] [DecidableEq κ] in
private lemma opn_of_frob {A : Matrix ι κ ℝ} {ε : ℝ} (h0 : 0 ≤ ε) (h : ∑ i, ∑ j,
    A i j ^ 2 ≤ ε ^ 2) :
    IsOpNormLE A ε := by
  classical
  rw [isOpNormLE_iff]
  refine ⟨h0, fun x => ?_⟩
  have hx : (l2n (A *ᵥ x)) ^ 2 ≤ (ε * l2n x) ^ 2 := by
    rw [l2n_sq]
    have hrow : ∀ i, (A *ᵥ x) i ^ 2 ≤ (∑ j, A i j ^ 2) * ∑ j, x j ^ 2 := by
      intro i
      simpa [Matrix.mulVec, dotProduct] using
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ) (fun j => A i j) x
    calc ∑ i, (A *ᵥ x) i ^ 2 ≤ ∑ i, (∑ j, A i j ^ 2) * ∑ j, x j ^ 2 :=
          Finset.sum_le_sum fun i _ => hrow i
      _ = (∑ i, ∑ j, A i j ^ 2) * ∑ j, x j ^ 2 := by rw [Finset.sum_mul]
      _ ≤ ε ^ 2 * ∑ j, x j ^ 2 :=
          mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun j _ => sq_nonneg _)
      _ = (ε * l2n x) ^ 2 := by rw [mul_pow, l2n_sq]
  exact (pow_le_pow_iff_left₀ (l2n_nonneg _) (mul_nonneg h0 (l2n_nonneg x)) two_ne_zero).1 hx

omit [DecidableEq ι] in
private lemma l2n_orth {U : Matrix ι κ ℝ} (hU : Uᵀ * U = 1) (x : κ → ℝ) : l2n (U *ᵥ x) = l2n x := by
  classical
  have h : (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = x ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec (U *ᵥ x) U x, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hU, Matrix.one_mulVec]
  have := l2n_sq_dot (U *ᵥ x)
  rw [h, ← l2n_sq_dot x] at this
  exact (pow_left_inj₀ (l2n_nonneg _) (l2n_nonneg _) two_ne_zero).1 this

omit [DecidableEq ι] in
private lemma opn_orth {U : Matrix ι κ ℝ} (hU : Uᵀ * U = 1) : IsOpNormLE U 1 := by
  classical
  rw [isOpNormLE_iff]; exact ⟨zero_le_one, fun x => by rw [l2n_orth hU, one_mul]⟩

end Norm

end

/-! ### Tensor operator norm calculus -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Tensor

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β]
  [DecidableEq γ]

private lemma sqrt_dot_eq {ι : Type*} [Fintype ι] (x : ι → ℝ) : √(x ⬝ᵥ x) = l2n x := by
  classical
  unfold l2n; simp [dotProduct, sq]

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
private lemma tn_iff (T : α → β → γ → ℝ) (ε : ℝ) :
    IsTensorOpNormLE T ε ↔ 0 ≤ ε ∧ ∀ (x : α → ℝ) (y : β → ℝ) (z : γ → ℝ),
      |∑ a, ∑ b, ∑ c, T a b c * x a * y b * z c| ≤ ε * l2n x * l2n y * l2n z := by
  classical
  unfold IsTensorOpNormLE
  simp only [sqrt_dot_eq]

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
private lemma tn_mono {T : α → β → γ → ℝ} {a b : ℝ} (h : IsTensorOpNormLE T a) (hab : a ≤ b) :
    IsTensorOpNormLE T b := by
  classical
  rw [tn_iff] at *
  refine ⟨h.1.trans hab, fun x y z => (h.2 x y z).trans ?_⟩
  have := mul_nonneg (mul_nonneg (l2n_nonneg x) (l2n_nonneg y)) (l2n_nonneg z)
  nlinarith

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
private lemma tn_add {S T : α → β → γ → ℝ} {a b : ℝ} (hS : IsTensorOpNormLE S a)
    (hT : IsTensorOpNormLE T b) : IsTensorOpNormLE (fun i j k => S i j k + T i j k) (a + b) := by
  classical
  rw [tn_iff] at *
  refine ⟨add_nonneg hS.1 hT.1, fun x y z => ?_⟩
  have e : ∑ i, ∑ j, ∑ k, (S i j k + T i j k) * x i * y j * z k =
      ∑ i, ∑ j, ∑ k, S i j k * x i * y j * z k + ∑ i, ∑ j, ∑ k, T i j k * x i * y j * z k := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ a * l2n x * l2n y * l2n z + b * l2n x * l2n y * l2n z :=
        add_le_add (hS.2 x y z) (hT.2 x y z)
    _ = (a + b) * l2n x * l2n y * l2n z := by ring

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
private lemma tn_of_frob {T : α → β → γ → ℝ} {ε : ℝ} (h0 : 0 ≤ ε)
    (h : ∑ a, ∑ b, ∑ c, T a b c ^ 2 ≤ ε ^ 2) : IsTensorOpNormLE T ε := by
  classical
  rw [tn_iff]
  refine ⟨h0, fun x y z => ?_⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (α × β × γ))
    (fun p => T p.1 p.2.1 p.2.2) (fun p => x p.1 * y p.2.1 * z p.2.2)
  have e1 : ∑ p : α × β × γ, T p.1 p.2.1 p.2.2 * (x p.1 * y p.2.1 * z p.2.2) =
      ∑ a, ∑ b, ∑ c, T a b c * x a * y b * z c := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  have e2 : ∑ p : α × β × γ, T p.1 p.2.1 p.2.2 ^ 2 = ∑ a, ∑ b, ∑ c, T a b c ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
  have e3 : ∑ p : α × β × γ, (x p.1 * y p.2.1 * z p.2.2) ^ 2 =
      (l2n x * l2n y * l2n z) ^ 2 := by
    rw [mul_pow, mul_pow, l2n_sq, l2n_sq, l2n_sq, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [e1, e2, e3] at hcs
  have : (∑ a, ∑ b, ∑ c, T a b c * x a * y b * z c) ^ 2 ≤ (ε * l2n x * l2n y * l2n z) ^ 2 := by
    calc _ ≤ _ := hcs
      _ ≤ ε ^ 2 * (l2n x * l2n y * l2n z) ^ 2 :=
          mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = _ := by ring
  have hnn : 0 ≤ ε * l2n x * l2n y * l2n z :=
    mul_nonneg (mul_nonneg (mul_nonneg h0 (l2n_nonneg x)) (l2n_nonneg y)) (l2n_nonneg z)
  exact abs_le.2 (abs_le_of_sq_le_sq' this hnn)

end Tensor

end

/-! ### Contractions of tensors -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Tensor3

variable {α β γ ι₁ ι₂ ι₃ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι₁] [Fintype ι₂]
  [Fintype ι₃] [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq ι₁] [DecidableEq ι₂]
  [DecidableEq ι₃]

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq
    ι₃] in
private lemma sum_six (F : ι₁ → ι₂ → ι₃ → α → β → γ → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ a, ∑ b, ∑ c, F i j k a b c =
      ∑ a, ∑ b, ∑ c, ∑ i, ∑ j, ∑ k, F i j k a b c := by
  have h1 : ∑ i, ∑ j, ∑ k, ∑ a, ∑ b, ∑ c, F i j k a b c =
      ∑ p : ι₁ × ι₂ × ι₃ × α × β × γ, F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ a, ∑ b, ∑ c, ∑ i, ∑ j, ∑ k, F i j k a b c =
      ∑ q : α × β × γ × ι₁ × ι₂ × ι₃, F q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 q.1 q.2.1 q.2.2.1 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    ⟨fun p => (p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, p.1, p.2.1, p.2.2.1),
     fun q => (q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2, q.1, q.2.1, q.2.2.1),
     fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq ι₁] [DecidableEq ι₂]
  [DecidableEq ι₃] in
private lemma tensorEval_apply (T : α → β → γ → ℝ) (A : Matrix α ι₁ ℝ) (B : Matrix β ι₂ ℝ)
    (C : Matrix γ ι₃ ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) (z : ι₃ → ℝ) :
    ∑ i, ∑ j, ∑ k, tensorApply T A B C i j k * x i * y j * z k =
      ∑ a, ∑ b, ∑ c, T a b c * (A *ᵥ x) a * (B *ᵥ y) b * (C *ᵥ z) c := by
  classical
  have h1 : ∀ i j k, tensorApply T A B C i j k * x i * y j * z k =
      ∑ a, ∑ b, ∑ c, T a b c * A a i * B b j * C c k * x i * y j * z k := by
    intro i j k
    simp only [tensorApply, Finset.sum_mul]
  have h2 : ∀ a b c, T a b c * (A *ᵥ x) a * (B *ᵥ y) b * (C *ᵥ z) c =
      ∑ i, ∑ j, ∑ k, T a b c * A a i * B b j * C c k * x i * y j * z k := by
    intro a b c
    have e : T a b c * (A *ᵥ x) a * (B *ᵥ y) b * (C *ᵥ z) c =
        T a b c * ((∑ i, A a i * x i) * (∑ j, B b j * y j) * (∑ k, C c k * z k)) := by
      simp only [Matrix.mulVec, dotProduct]; ring
    rw [e, sum_mul_sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [h1, h2]
  exact sum_six _

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq ι₁] [DecidableEq ι₂]
  [DecidableEq ι₃] in
private lemma tn_apply {T : α → β → γ → ℝ} {ε a b c : ℝ} (hT : IsTensorOpNormLE T ε)
    {A : Matrix α ι₁ ℝ} {B : Matrix β ι₂ ℝ} {C : Matrix γ ι₃ ℝ} (hA : IsOpNormLE A a)
    (hB : IsOpNormLE B b) (hC : IsOpNormLE C c) :
    IsTensorOpNormLE (tensorApply T A B C) (ε * a * b * c) := by
  classical
  rw [tn_iff] at *
  refine ⟨mul_nonneg (mul_nonneg (mul_nonneg hT.1 (opn_nonneg hA)) (opn_nonneg hB))
    (opn_nonneg hC), fun x y z => ?_⟩
  rw [tensorEval_apply]
  calc _ ≤ ε * l2n (A *ᵥ x) * l2n (B *ᵥ y) * l2n (C *ᵥ z) := hT.2 _ _ _
    _ ≤ ε * (a * l2n x) * (b * l2n y) * (c * l2n z) := by
        have hε := hT.1
        have ha := opn_nonneg hA
        have hb := opn_nonneg hB
        have h1 := opn_mulVec hA x
        have h2 := opn_mulVec hB y
        have h3 := opn_mulVec hC z
        have hx := l2n_nonneg x
        have hy := l2n_nonneg y
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 hε) h2 (l2n_nonneg _)
          (mul_nonneg hε (mul_nonneg ha hx))) h3 (l2n_nonneg _)
          (mul_nonneg (mul_nonneg hε (mul_nonneg ha hx)) (mul_nonneg hb hy))
    _ = ε * a * b * c * l2n x * l2n y * l2n z := by ring

end Tensor3

end

/-! ### Triple products of matrices -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Tensor4

variable {α β γ κ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype κ] [DecidableEq α]
  [DecidableEq β] [DecidableEq γ] [DecidableEq κ]

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq κ] in
private lemma sum_comm_four' (f : α → β → γ → κ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ h, f a b c h = ∑ h, ∑ a, ∑ b, ∑ c, f a b c h := by
  calc ∑ a, ∑ b, ∑ c, ∑ h, f a b c h = ∑ a, ∑ b, ∑ h, ∑ c, f a b c h :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ h, ∑ b, ∑ c, f a b c h := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ h, ∑ a, ∑ b, ∑ c, f a b c h := Finset.sum_comm

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq κ] in
private lemma tripleProduct_eval (X : Matrix α κ ℝ) (Y : Matrix β κ ℝ) (Z : Matrix γ κ ℝ)
    (x : α → ℝ) (y : β → ℝ) (z : γ → ℝ) :
    ∑ a, ∑ b, ∑ c, tripleProduct X Y Z a b c * x a * y b * z c =
      ∑ h, (Xᵀ *ᵥ x) h * (Yᵀ *ᵥ y) h * (Zᵀ *ᵥ z) h := by
  classical
  simp only [tripleProduct, mulVec, dotProduct, Matrix.transpose_apply]
  simp_rw [sum_mul_sum_mul_sum, Finset.sum_mul]
  rw [sum_comm_four']
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

omit [DecidableEq κ] in
private lemma abs_le_l2n (p : κ → ℝ) (h : κ) : |p h| ≤ l2n p := by
  classical
  have : p h ^ 2 ≤ l2n p ^ 2 := by
    rw [l2n_sq]
    exact Finset.single_le_sum (f := fun z => p z ^ 2) (fun z _ => sq_nonneg _) (Finset.mem_univ h)
  exact abs_le.2 (abs_le_of_sq_le_sq' this (l2n_nonneg _))

omit [DecidableEq κ] in
private lemma abs_sum_three_le (p q r : κ → ℝ) : |∑ h, p h * q h * r h| ≤ l2n p * l2n q * l2n r :=
    by
  classical
  calc |∑ h, p h * q h * r h| ≤ ∑ h, |p h * q h * r h| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h, l2n p * (|q h| * |r h|) := Finset.sum_le_sum fun h _ => by
        rw [abs_mul, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (abs_le_l2n p h) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = l2n p * ∑ h, |q h| * |r h| := by rw [Finset.mul_sum]
    _ ≤ l2n p * (l2n q * l2n r) := by
        refine mul_le_mul_of_nonneg_left ?_ (l2n_nonneg _)
        have := dot_le_l2n (fun h => |q h|) (fun h => |r h|)
        have e1 : l2n (fun h => |q h|) = l2n q := by unfold l2n; simp [sq_abs]
        have e2 : l2n (fun h => |r h|) = l2n r := by unfold l2n; simp [sq_abs]
        rw [e1, e2] at this
        simpa [dotProduct] using this
    _ = l2n p * l2n q * l2n r := by ring

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq κ] in
private lemma tn_triple {X : Matrix α κ ℝ} {Y : Matrix β κ ℝ} {Z : Matrix γ κ ℝ} {a b c : ℝ}
    (hX : IsOpNormLE X a) (hY : IsOpNormLE Y b) (hZ : IsOpNormLE Z c) :
    IsTensorOpNormLE (tripleProduct X Y Z) (a * b * c) := by
  classical
  rw [tn_iff]
  refine ⟨mul_nonneg (mul_nonneg (opn_nonneg hX) (opn_nonneg hY)) (opn_nonneg hZ), fun x y z => ?_⟩
  rw [tripleProduct_eval]
  have h1 := opn_mulVec (opn_transpose hX) x
  have h2 := opn_mulVec (opn_transpose hY) y
  have h3 := opn_mulVec (opn_transpose hZ) z
  calc _ ≤ l2n (Xᵀ *ᵥ x) * l2n (Yᵀ *ᵥ y) * l2n (Zᵀ *ᵥ z) := abs_sum_three_le _ _ _
    _ ≤ (a * l2n x) * (b * l2n y) * (c * l2n z) :=
        mul_le_mul (mul_le_mul h1 h2 (l2n_nonneg _) (mul_nonneg (opn_nonneg hX) (l2n_nonneg _))) h3
          (l2n_nonneg _) (mul_nonneg (mul_nonneg (opn_nonneg hX) (l2n_nonneg _))
            (mul_nonneg (opn_nonneg hY) (l2n_nonneg _)))
    _ = a * b * c * l2n x * l2n y * l2n z := by ring

omit [DecidableEq α] in
private lemma tn_eval {G : α → α → α → ℝ} {ε : ℝ} (hG : IsTensorOpNormLE G ε) (v : α → ℝ) :
    |tensorEval G v| ≤ ε * l2n v * l2n v * l2n v := by
  classical
  rw [tn_iff] at hG
  exact hG.2 v v v

end Tensor4

end

/-! ### Lower bounds on singular values -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Low

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq ι] [DecidableEq κ]
  [DecidableEq μ]

/-- `B` expands every vector by at least `c`. -/
private def LowB (B : Matrix ι κ ℝ) (c : ℝ) : Prop := 0 ≤ c ∧ ∀ x : κ → ℝ, c * l2n x ≤ l2n (B *ᵥ x)

omit [DecidableEq ι] in
omit [DecidableEq κ] in
private lemma lowB_mono {B : Matrix ι κ ℝ} {c c' : ℝ} (h : LowB B c) (hc : 0 ≤ c') (hcc : c' ≤ c) :
    LowB B c' :=
  ⟨hc, fun x => (mul_le_mul_of_nonneg_right hcc (l2n_nonneg x)).trans (h.2 x)⟩

omit [DecidableEq ι] [DecidableEq κ] in
private lemma lowB_perturb {B Δ : Matrix ι κ ℝ} {c d : ℝ} (h : LowB B c) (hΔ : IsOpNormLE Δ d)
    (hd : d ≤ c) : LowB (B + Δ) (c - d) := by
  classical
  refine ⟨sub_nonneg.2 hd, fun x => ?_⟩
  have h1 := h.2 x
  have h2 := opn_mulVec hΔ x
  have h3 : l2n (B *ᵥ x) ≤ l2n ((B + Δ) *ᵥ x) + l2n (Δ *ᵥ x) := by
    have e : B *ᵥ x = (B + Δ) *ᵥ x + (-(Δ *ᵥ x)) := by
      rw [Matrix.add_mulVec]; abel
    have := l2n_add_le ((B + Δ) *ᵥ x) (-(Δ *ᵥ x))
    rw [e]
    have e2 : l2n (-(Δ *ᵥ x)) = l2n (Δ *ᵥ x) := l2n_neg _
    calc l2n ((B + Δ) *ᵥ x + -(Δ *ᵥ x)) ≤ l2n ((B + Δ) *ᵥ x) + l2n (-(Δ *ᵥ x)) := this
      _ = _ := by rw [e2]
  nlinarith

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] in
private lemma lowB_mul {A : Matrix ι κ ℝ} {B : Matrix κ μ ℝ} {a b : ℝ} (hA : LowB A a) (hB : LowB B
    b) :
    LowB (A * B) (a * b) := by
  refine ⟨mul_nonneg hA.1 hB.1, fun x => ?_⟩
  rw [← Matrix.mulVec_mulVec]
  calc a * b * l2n x = a * (b * l2n x) := by ring
    _ ≤ a * l2n (B *ᵥ x) := mul_le_mul_of_nonneg_left (hB.2 x) hA.1
    _ ≤ l2n (A *ᵥ (B *ᵥ x)) := hA.2 _

private lemma lowB_det {B : Matrix κ κ ℝ} {c : ℝ} (h : LowB B c) (hc : 0 < c) : IsUnit B.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have h1 : B *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub]; exact sub_eq_zero.2 hxy
  have h2 := h.2 (x - y)
  rw [h1] at h2
  have : l2n (0 : κ → ℝ) = 0 := by unfold l2n; simp
  rw [this] at h2
  have h3 : l2n (x - y) ≤ 0 := by nlinarith [l2n_nonneg (x - y)]
  have h4 : l2n (x - y) = 0 := le_antisymm h3 (l2n_nonneg _)
  have h5 : ∑ z, (x - y) z ^ 2 = 0 := by
    have := l2n_sq (x - y)
    rw [h4] at this; simpa using this.symm
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => sq_nonneg _)).1 h5
  funext z
  have := this z (Finset.mem_univ z)
  simpa [sub_eq_zero] using this

private lemma lowB_inv {B : Matrix κ κ ℝ} {c : ℝ} (h : LowB B c) (hc : 0 < c) :
    IsOpNormLE B⁻¹ (1 / c) := by
  have hdet := lowB_det h hc
  rw [isOpNormLE_iff]
  refine ⟨by positivity, fun y => ?_⟩
  have h1 := h.2 (B⁻¹ *ᵥ y)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] at h1
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hc]
  linarith

omit [DecidableEq κ] in
private lemma lowB_transpose {B : Matrix κ κ ℝ} {c : ℝ} (h : LowB B c) (hc : 0 < c) : LowB Bᵀ c :=
    by
  classical
  have hdet := lowB_det h hc
  have hi := opn_transpose (lowB_inv h hc)
  refine ⟨hc.le, fun y => ?_⟩
  have h1 := opn_mulVec hi (Bᵀ *ᵥ y)
  have e : (B⁻¹)ᵀ *ᵥ (Bᵀ *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hdet,
      Matrix.transpose_one, Matrix.one_mulVec]
  rw [e] at h1
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hc] at h1
  nlinarith

private lemma inv_sub_inv {B B' : Matrix κ κ ℝ} (hB : IsUnit B.det) (hB' : IsUnit B'.det) :
    B'⁻¹ - B⁻¹ = B'⁻¹ * (B - B') * B⁻¹ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hB,
    Matrix.nonsing_inv_mul _ hB', Matrix.mul_one, Matrix.one_mul]

end Low

end

/-! ### Kronecker products over a finite set of nodes -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Kron

variable {J α β γ : Type*} [Fintype J] [DecidableEq J]

/-- Kronecker product of a family of matrices. -/
private def kr (X : J → Matrix α β ℝ) : Matrix (J → α) (J → β) ℝ :=
  Matrix.of fun a h => ∏ j, X j (a j) (h j)

private lemma kr_mul [Fintype β] (X : J → Matrix α β ℝ) (Y : J → Matrix β γ ℝ) :
    kr X * kr Y = kr fun j => X j * Y j := by
  ext a c
  simp only [kr, Matrix.mul_apply, of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun (j : J) (b : β) => X j (a j) b * Y j b (c j)).symm

omit [DecidableEq J] in
private lemma kr_one [DecidableEq α] : kr (fun _ : J => (1 : Matrix α α ℝ)) = 1 := by
  classical
  ext a h
  rw [Matrix.one_apply]
  simp only [kr, of_apply]
  by_cases hah : a = h
  · subst hah
    simp
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp hah
    simp only [hah, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ v) (Matrix.one_apply_ne hv)

/-- The operator acting by `Y` on the coordinate `a` and trivially elsewhere. -/
private def site [DecidableEq α] (a : J) (Y : Matrix α α ℝ) : Matrix (J → α) (J → α) ℝ :=
  kr fun j => if j = a then Y else 1

private lemma site_apply [DecidableEq α] [Fintype α] (a : J) (Y : Matrix α α ℝ) (x : (J → α) → ℝ)
    (f : J → α) : (site a Y *ᵥ x) f = ∑ b, Y (f a) b * x (Function.update f a b) := by
  have hinj : Function.Injective (fun b => Function.update f a b) := by
    intro b b' hbb'
    have := congrFun hbb' a
    simpa using this
  have hz : ∀ h : J → α, h ∉ Finset.image (fun b => Function.update f a b) Finset.univ →
      site a Y f h * x h = 0 := by
    intro h hh
    have : ∃ j, j ≠ a ∧ f j ≠ h j := by
      by_contra hcon
      push Not at hcon
      apply hh
      refine Finset.mem_image.2 ⟨h a, Finset.mem_univ _, ?_⟩
      funext j
      by_cases hj : j = a
      · subst hj; simp
      · simp [Function.update_of_ne hj, hcon j hj]
    obtain ⟨j, hja, hfj⟩ := this
    have : site a Y f h = 0 := by
      simp only [site, kr, of_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hja, Matrix.one_apply_ne hfj])
    rw [this, zero_mul]
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.image (fun b => Function.update f a b)
    Finset.univ)) (fun h _ hh => hz h hh), Finset.sum_image (fun b _ b' _ hbb' => hinj hbb')]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  simp only [site, kr, of_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  simp only [↓reduceIte, Function.update_self]
  have : ∏ j ∈ Finset.univ.erase a, (if j = a then Y else (1 : Matrix α α ℝ)) (f j)
      (Function.update f a b j) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    have hja : j ≠ a := Finset.ne_of_mem_erase hj
    rw [ite_eq_right hja, Function.update_of_ne hja]
    exact Matrix.one_apply_eq _
  rw [this, mul_one]

end Kron

end

/-! ### Lower bounds for Kronecker products -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Kron2

variable {J α : Type*} [Fintype J] [DecidableEq J] [Fintype α] [DecidableEq α]

omit [DecidableEq α] [Fintype J] [Fintype α] in
private lemma update_symm (a : J) (c b : α) (r : {j // j ≠ a} → α) :
    Function.update ((Equiv.piSplitAt a (fun _ : J => α)).symm (c, r)) a b =
      (Equiv.piSplitAt a (fun _ : J => α)).symm (b, r) := by
  classical
  funext j
  by_cases hj : j = a
  · subst hj; simp [Equiv.piSplitAt_symm_apply]
  · simp [Equiv.piSplitAt_symm_apply, hj]

omit [DecidableEq α] in
private lemma split_sum (a : J) (F : (J → α) → ℝ) :
    ∑ f, F f = ∑ r : {j // j ≠ a} → α, ∑ c, F ((Equiv.piSplitAt a (fun _ : J => α)).symm (c,
        r)) := by
  classical
  rw [← (Equiv.piSplitAt a (fun _ : J => α)).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]

omit [DecidableEq α] in
private lemma l2n_split (a : J) (x : (J → α) → ℝ) :
    l2n x ^ 2 = ∑ r : {j // j ≠ a} → α,
      l2n (fun b => x ((Equiv.piSplitAt a (fun _ : J => α)).symm (b, r))) ^ 2 := by
  classical
  rw [l2n_sq, split_sum a]
  exact Finset.sum_congr rfl fun r _ => by rw [l2n_sq]

private lemma site_sq (a : J) (Y : Matrix α α ℝ) (x : (J → α) → ℝ) :
    l2n (site a Y *ᵥ x) ^ 2 = ∑ r : {j // j ≠ a} → α,
      l2n (Y *ᵥ fun b => x ((Equiv.piSplitAt a (fun _ : J => α)).symm (b, r))) ^ 2 := by
  rw [l2n_split a]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  congr 1
  funext c
  rw [site_apply]
  simp only [update_symm, Matrix.mulVec, dotProduct]
  have : ((Equiv.piSplitAt a (fun _ : J => α)).symm (c, r)) a = c := by
    simp [Equiv.piSplitAt_symm_apply]
  rw [this]

private lemma lowB_site {Y : Matrix α α ℝ} {c : ℝ} (h : LowB Y c) (a : J) : LowB (site a Y) c := by
  refine ⟨h.1, fun x => ?_⟩
  have : (c * l2n x) ^ 2 ≤ l2n (site a Y *ᵥ x) ^ 2 := by
    rw [site_sq a, mul_pow, l2n_split a, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg h.1 (l2n_nonneg _)) (h.2 _) 2
  exact (pow_le_pow_iff_left₀ (mul_nonneg h.1 (l2n_nonneg _)) (l2n_nonneg _) two_ne_zero).1 this

omit [DecidableEq α] in
private lemma lowB_kr {X : J → Matrix α α ℝ} {c : J → ℝ} (h : ∀ j, LowB (X j) (c j)) :
    LowB (kr X) (∏ j, c j) := by
  classical
  have key : ∀ s : Finset J, LowB (kr fun j => if j ∈ s then X j else 1) (∏ j ∈ s, c j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ite_false, Finset.prod_empty]
      rw [kr_one]
      exact ⟨zero_le_one, fun x => by simp⟩
    | insert a s ha ih =>
      have e : (fun j => if j ∈ insert a s then X j else (1 : Matrix α α ℝ)) =
          fun j => (if j = a then X a else 1) * (if j ∈ s then X j else 1) := by
        funext j
        by_cases hja : j = a
        · subst hja; simp [ha]
        · simp [hja]
      rw [e, ← kr_mul, Finset.prod_insert ha]
      exact lowB_mul (lowB_site (h a) a) ih
  simpa using key Finset.univ

end Kron2

end

/-! ### Spectral decomposition -/

section

open Finset Matrix
open scoped BigOperators

private lemma spec {κ : Type*} [Fintype κ] [DecidableEq κ] (G : Matrix κ κ ℝ) (hG : Gᵀ = G) :
    ∃ (U : Matrix κ κ ℝ) (g : κ → ℝ), Uᵀ * U = 1 ∧ G = U * diagonal g * Uᵀ := by
  have hH : G.IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hG
  refine ⟨(hH.eigenvectorUnitary : Matrix κ κ ℝ), hH.eigenvalues, ?_, ?_⟩
  · have := (hH.eigenvectorUnitary).2.1
    simpa [Matrix.star_eq_conjTranspose] using this
  · have := hH.spectral_theorem
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using this

end

/-! ### Spectral decomposition of symmetric matrices -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Spectral

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private lemma spec' (G : Matrix κ κ ℝ) (hG : Gᵀ = G) :
    ∃ (U : Matrix κ κ ℝ) (g : κ → ℝ), Uᵀ * U = 1 ∧ G = U * diagonal g * Uᵀ ∧
      ∀ i, ∃ u : κ → ℝ, u ⬝ᵥ u = 1 ∧ g i = u ⬝ᵥ (G *ᵥ u) := by
  obtain ⟨U, g, hU, hGU⟩ := spec G hG
  refine ⟨U, g, hU, hGU, fun i => ?_⟩
  refine ⟨U *ᵥ Pi.single i 1, ?_, ?_⟩
  · have h : (U *ᵥ Pi.single i 1) ⬝ᵥ (U *ᵥ Pi.single i 1) =
        (Pi.single i 1 : κ → ℝ) ⬝ᵥ (Pi.single i 1 : κ → ℝ) := by
      rw [Matrix.dotProduct_mulVec (U *ᵥ Pi.single i 1) U _, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    rw [h]; simp
  · have hGU' : G * U = U * diagonal g := by
      rw [hGU, Matrix.mul_assoc, Matrix.mul_assoc, hU, Matrix.mul_one]
    have hD : (diagonal g) *ᵥ (Pi.single i 1 : κ → ℝ) = g i • (Pi.single i 1 : κ → ℝ) := by
      funext j
      rw [Matrix.mulVec_diagonal]
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    have h1 : G *ᵥ (U *ᵥ Pi.single i 1) = g i • (U *ᵥ Pi.single i 1) := by
      rw [Matrix.mulVec_mulVec, hGU', ← Matrix.mulVec_mulVec, hD, Matrix.mulVec_smul]
    have h2 : (U *ᵥ Pi.single i 1) ⬝ᵥ (U *ᵥ Pi.single i 1) = 1 := by
      have h : (U *ᵥ Pi.single i 1) ⬝ᵥ (U *ᵥ Pi.single i 1) =
          (Pi.single i 1 : κ → ℝ) ⬝ᵥ (Pi.single i 1 : κ → ℝ) := by
        rw [Matrix.dotProduct_mulVec (U *ᵥ Pi.single i 1) U _, ← Matrix.mulVec_transpose,
          Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
      rw [h]; simp
    rw [h1, dotProduct_smul, h2]; simp

end Spectral

end

/-! ### Square roots and polar decomposition -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Spectral2

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private lemma opn_diagonal {d : κ → ℝ} {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, |d i| ≤ a) :
    IsOpNormLE (diagonal d : Matrix κ κ ℝ) a := by
  rw [isOpNormLE_iff]
  refine ⟨ha, fun x => ?_⟩
  have : l2n (diagonal d *ᵥ x) ^ 2 ≤ (a * l2n x) ^ 2 := by
    rw [l2n_sq, mul_pow, l2n_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Matrix.mulVec_diagonal, mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [abs_le.1 (h i)]) (abs_le.1 (h i)).2)
      (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (l2n_nonneg _) (mul_nonneg ha (l2n_nonneg _)) two_ne_zero).1 this

private lemma halfInv_of_eig {G U : Matrix κ κ ℝ} {g : κ → ℝ} (hU : Uᵀ * U = 1)
    (hGU : G = U * diagonal g * Uᵀ) (hpos : ∀ i, 0 < g i) :
    (U * diagonal (fun i => (√(g i))⁻¹) * Uᵀ)ᵀ = U * diagonal (fun i => (√(g i))⁻¹) * Uᵀ ∧
    (U * diagonal (fun i => (√(g i))⁻¹) * Uᵀ) * G *
      (U * diagonal (fun i => (√(g i))⁻¹) * Uᵀ) = 1 := by
  have hUU : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  have key : ∀ X : Matrix κ κ ℝ, Uᵀ * (U * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  constructor
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  · have hd : diagonal (fun i => (√(g i))⁻¹) * (diagonal g * diagonal (fun i => (√(g i))⁻¹)) =
        (1 : Matrix κ κ ℝ) := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      have h0 : 0 < √(g i) := Real.sqrt_pos.2 (hpos i)
      have h1 : √(g i) * √(g i) = g i := Real.mul_self_sqrt (hpos i).le
      change (√(g i))⁻¹ * (g i * (√(g i))⁻¹) = 1
      field_simp
      nlinarith [h1]
    rw [hGU]
    simp only [Matrix.mul_assoc, key]
    set D : Matrix κ κ ℝ := diagonal fun i => (√(g i))⁻¹ with hD
    set Dg : Matrix κ κ ℝ := diagonal g with hDg
    have h3 : D * (Dg * (D * Uᵀ)) = Uᵀ := by
      rw [← Matrix.mul_assoc Dg D Uᵀ, ← Matrix.mul_assoc D (Dg * D) Uᵀ, hd, Matrix.one_mul]
    rw [h3, hUU]

private lemma exists_halfInv {G : Matrix κ κ ℝ} (hG : Gᵀ = G) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ x : κ → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G *ᵥ x)) :
    ∃ S : Matrix κ κ ℝ, Sᵀ = S ∧ S * G * S = 1 := by
  obtain ⟨U, g, hU, hGU, hg⟩ := spec' G hG
  have hpos : ∀ i, 0 < g i := by
    intro i
    obtain ⟨u, hu1, hu2⟩ := hg i
    rw [hu2]
    have := hlow u
    rw [hu1] at this
    linarith
  obtain ⟨h1, h2⟩ := halfInv_of_eig hU hGU hpos
  exact ⟨_, h1, h2⟩

private lemma exists_polar {Γ : Matrix κ κ ℝ} (hΓ : Γᵀ = Γ) {γ : ℝ} (hγ : γ ≤ 1 / 2)
    (hΓ1 : IsOpNormLE (Γ - 1) γ) :
    ∃ S : Matrix κ κ ℝ, Sᵀ = S ∧ S * Γ * S = 1 ∧ IsOpNormLE (S - 1) (2 * γ) := by
  obtain ⟨U, g, hU, hGU, hg⟩ := spec' Γ hΓ
  have hγ0 : 0 ≤ γ := hΓ1.1
  have hdev : ∀ i, |g i - 1| ≤ γ := by
    intro i
    obtain ⟨u, hu1, hu2⟩ := hg i
    have e : g i - 1 = u ⬝ᵥ ((Γ - 1) *ᵥ u) := by
      rw [hu2, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hu1]
    rw [e]
    have hn : l2n u = 1 := by
      have := l2n_sq_dot u
      rw [hu1] at this
      nlinarith [l2n_nonneg u]
    refine abs_le.2 ⟨?_, ?_⟩
    · have := dot_le_l2n (-u) ((Γ - 1) *ᵥ u)
      rw [neg_dotProduct, l2n_neg, hn, one_mul] at this
      have hb := opn_mulVec hΓ1 u
      rw [hn, mul_one] at hb
      linarith
    · have := dot_le_l2n u ((Γ - 1) *ᵥ u)
      rw [hn, one_mul] at this
      have hb := opn_mulVec hΓ1 u
      rw [hn, mul_one] at hb
      linarith
  have hpos : ∀ i, 0 < g i := fun i => by linarith [abs_le.1 (hdev i)]
  obtain ⟨h1, h2⟩ := halfInv_of_eig hU hGU hpos
  refine ⟨_, h1, h2, ?_⟩
  have hUU : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  have e : U * diagonal (fun i => (√(g i))⁻¹) * Uᵀ - 1 =
      U * (diagonal (fun i => (√(g i))⁻¹ - 1)) * Uᵀ := by
    have h1 : (diagonal (fun i => (√(g i))⁻¹ - 1) : Matrix κ κ ℝ) =
        diagonal (fun i => (√(g i))⁻¹) - 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [h1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU]
  rw [e]
  have hd : IsOpNormLE (diagonal (fun i => (√(g i))⁻¹ - 1) : Matrix κ κ ℝ) (2 * γ) := by
    refine opn_diagonal (by linarith) fun i => ?_
    have hgi := abs_le.1 (hdev i)
    have hg2 : 1 / 2 ≤ g i := by linarith [hgi.1]
    set t := √(g i) with ht
    have ht0 : 0 < t := Real.sqrt_pos.2 (hpos i)
    have ht2 : t * t = g i := Real.mul_self_sqrt (hpos i).le
    have ht1 : 1 / 2 ≤ t := by nlinarith
    have e : t⁻¹ - 1 = (1 - t) / t := by field_simp
    rw [e, abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
    have h5 : |1 - t| ≤ |g i - 1| := by
      have : g i - 1 = (t - 1) * (t + 1) := by nlinarith
      rw [this, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < t + 1), abs_sub_comm]
      nlinarith [mul_nonneg (abs_nonneg (t - 1)) ht0.le]
    nlinarith [abs_nonneg (1 - t), hdev i]
  have := opn_mul (opn_mul (opn_orth hU) hd) (opn_transpose (opn_orth hU))
  simpa using this

end Spectral2

end

/-! ### Projections and singular values -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Sub

private lemma exists_null (m : ℕ) (L : Matrix (Fin m) (Option (Fin m)) ℝ) :
    ∃ v : Option (Fin m) → ℝ, v ≠ 0 ∧ L *ᵥ v = 0 := by
  have h : LinearMap.ker (Matrix.mulVecLin L) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by
      simp [Module.finrank_fintype_fun_eq_card])
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h
  exact ⟨v, hv0, by simpa using hv⟩

private lemma dot_self_nonneg' {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x := by
  classical
  rw [← l2n_sq_dot]; positivity

private lemma dot_self_pos' {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  classical
  rcases (dot_self_nonneg' x).eq_or_lt with h | h
  · exfalso; exact hx (dotProduct_self_eq_zero.1 h.symm)
  · exact h

variable {m : ℕ} {ν : Type*} [Fintype ν] [DecidableEq ν]

omit [DecidableEq ν] in
private lemma perp_bound {P Ph : Matrix ν ν ℝ} {Q Û : Matrix ν (Fin m) ℝ} {K : Matrix (Fin m) (Fin
    m) ℝ}
    {ε : ℝ} (hP : P = Q * K * Qᵀ) (hdev : IsOpNormLE (Ph - P) ε)
    (hU : IsTopLeftSingular Ph Û) (y : ν → ℝ) (hy : Ûᵀ *ᵥ y = 0) :
    l2n (Phᵀ *ᵥ y) ≤ ε * l2n y := by
  classical
  obtain ⟨hUU, s, hC, hs⟩ := hU
  by_cases hy0 : y = 0
  · subst hy0; simp [l2n]
  -- the extended frame
  let Wh : Matrix ν (Option (Fin m)) ℝ := Matrix.of fun r o => o.elim (y r) (fun i => Û r i)
  obtain ⟨v, hv0, hv⟩ := exists_null m (Qᵀ * Wh)
  set a : Fin m → ℝ := fun i => v (some i) with ha
  set β : ℝ := v none with hβ
  have hw : Wh *ᵥ v = Û *ᵥ a + β • y := by
    funext r
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Wh, of_apply, Option.elim]
    ring
  set w := Wh *ᵥ v with hwdef
  have hQw : Qᵀ *ᵥ w = 0 := by rw [hwdef, Matrix.mulVec_mulVec]; exact hv
  have hPw : Pᵀ *ᵥ w = 0 := by
    have : Pᵀ = Q * Kᵀ * Qᵀ := by
      rw [hP]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [this, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQw]
    simp
  have hPhw : Phᵀ *ᵥ w = (Ph - P)ᵀ *ᵥ w := by
    rw [Matrix.transpose_sub, Matrix.sub_mulVec, hPw, sub_zero]
  have hb := opn_mulVec (opn_transpose hdev) w
  rw [← hPhw] at hb
  have hε : 0 ≤ ε := hdev.1
  set C := Ph * Phᵀ with hCdef
  have hCsymm : Cᵀ = C := by simp [hCdef, Matrix.transpose_mul]
  have hdotC : ∀ z : ν → ℝ, z ⬝ᵥ (C *ᵥ z) = (Phᵀ *ᵥ z) ⬝ᵥ (Phᵀ *ᵥ z) := by
    intro z
    rw [hCdef, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hdotU : ∀ b c : Fin m → ℝ, (Û *ᵥ b) ⬝ᵥ (Û *ᵥ c) = b ⬝ᵥ c := by
    intro b c
    rw [Matrix.dotProduct_mulVec (Û *ᵥ b) Û c, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hUU, Matrix.one_mulVec]
  have hperp : ∀ b : Fin m → ℝ, y ⬝ᵥ (Û *ᵥ b) = 0 := by
    intro b
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hy, zero_dotProduct]
  have hCU : ∀ b : Fin m → ℝ, C *ᵥ (Û *ᵥ b) = Û *ᵥ (fun i => s i * b i) := by
    intro b
    rw [Matrix.mulVec_mulVec, hC, ← Matrix.mulVec_mulVec]
    congr 1
    funext i
    rw [Matrix.mulVec_diagonal]
  have hCsym : ∀ z z' : ν → ℝ, z ⬝ᵥ (C *ᵥ z') = (C *ᵥ z) ⬝ᵥ z' := by
    intro z z'
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hCsymm]
  have hperp' : ∀ b : Fin m → ℝ, (Û *ᵥ b) ⬝ᵥ y = 0 := fun b => by
    rw [dotProduct_comm]; exact hperp b
  have hq : w ⬝ᵥ (C *ᵥ w) = (a ⬝ᵥ fun i => s i * a i) + β ^ 2 * (y ⬝ᵥ (C *ᵥ y)) := by
    have h1 : (Û *ᵥ a) ⬝ᵥ (C *ᵥ y) = 0 := by rw [hCsym, hCU]; exact hperp' _
    simp only [hw, Matrix.mulVec_add, Matrix.mulVec_smul, hCU, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, hdotU, hperp, h1, smul_eq_mul]
    ring
  have hww : w ⬝ᵥ w = a ⬝ᵥ a + β ^ 2 * (y ⬝ᵥ y) := by
    simp only [hw, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hdotU, hperp,
      hperp', smul_eq_mul]
    ring
  -- final inequality
  have hr : 0 < y ⬝ᵥ y := dot_self_pos' hy0
  have hwpos : 0 < w ⬝ᵥ w := by
    rw [hww]
    by_cases hβ0 : β = 0
    · have ha0 : a ≠ 0 := by
        intro h0
        apply hv0
        funext o
        cases o with
        | none => simpa [hβ] using hβ0
        | some i => simpa [ha] using congrFun h0 i
      have : 0 < a ⬝ᵥ a := dot_self_pos' ha0
      nlinarith [sq_nonneg β]
    · have : 0 < β ^ 2 := by positivity
      nlinarith [dot_self_nonneg' a, mul_pos this hr]
  have hsi : ∀ i, (y ⬝ᵥ (C *ᵥ y)) ≤ s i * (y ⬝ᵥ y) := fun i => hs i y hy
  have hsum : (y ⬝ᵥ (C *ᵥ y)) * (a ⬝ᵥ a) ≤ (a ⬝ᵥ fun i => s i * a i) * (y ⬝ᵥ y) := by
    set q := y ⬝ᵥ (C *ᵥ y) with hqdef
    set r := y ⬝ᵥ y with hrdef
    calc q * (a ⬝ᵥ a) = ∑ i, q * (a i * a i) := by simp [dotProduct, Finset.mul_sum]
      _ ≤ ∑ i, (a i * (s i * a i)) * r := Finset.sum_le_sum fun i _ => by
          nlinarith [hsi i, sq_nonneg (a i)]
      _ = (a ⬝ᵥ fun i => s i * a i) * r := by simp [dotProduct, Finset.sum_mul]
  have hmain : (y ⬝ᵥ (C *ᵥ y)) * (w ⬝ᵥ w) ≤ (y ⬝ᵥ y) * (w ⬝ᵥ (C *ᵥ w)) := by
    rw [hww, hq]
    nlinarith [hsum]
  have hbound : w ⬝ᵥ (C *ᵥ w) ≤ ε ^ 2 * (w ⬝ᵥ w) := by
    rw [hdotC, ← l2n_sq_dot, ← l2n_sq_dot, ← mul_pow]
    exact pow_le_pow_left₀ (l2n_nonneg _) hb 2
  have hfin : (y ⬝ᵥ (C *ᵥ y)) ≤ ε ^ 2 * (y ⬝ᵥ y) := by
    have h1 : (y ⬝ᵥ (C *ᵥ y)) * (w ⬝ᵥ w) ≤ (ε ^ 2 * (y ⬝ᵥ y)) * (w ⬝ᵥ w) := by
      calc _ ≤ (y ⬝ᵥ y) * (w ⬝ᵥ (C *ᵥ w)) := hmain
        _ ≤ (y ⬝ᵥ y) * (ε ^ 2 * (w ⬝ᵥ w)) := mul_le_mul_of_nonneg_left hbound hr.le
        _ = _ := by ring
    exact le_of_mul_le_mul_right h1 hwpos
  rw [hdotC, ← l2n_sq_dot, ← l2n_sq_dot, ← mul_pow] at hfin
  exact (pow_le_pow_iff_left₀ (l2n_nonneg _) (mul_nonneg hε (l2n_nonneg _)) two_ne_zero).1 hfin

end Sub

end

/-! ### Residuals of projections -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Sub2

variable {m : ℕ} {ν : Type*} [Fintype ν] [DecidableEq ν]

private lemma resid_bound {P Ph : Matrix ν ν ℝ} {Q Û : Matrix ν (Fin m) ℝ} {K : Matrix (Fin m) (Fin
    m) ℝ}
    {ε σ : ℝ} (hP : P = Q * K * Qᵀ) (hQ : Qᵀ * Q = 1) (hdev : IsOpNormLE (Ph - P) ε)
    (hU : IsTopLeftSingular Ph Û) (hσ : 0 < σ) (hK : LowB Kᵀ σ) :
    IsOpNormLE ((1 - Û * Ûᵀ) * Q) (2 * ε / σ) := by
  have hUU := hU.1
  have hε : 0 ≤ ε := hdev.1
  have hQt : ∀ y : ν → ℝ, Ûᵀ *ᵥ y = 0 → l2n (Qᵀ *ᵥ y) ≤ (2 * ε / σ) * l2n y := by
    intro y hy
    have h1 := perp_bound hP hdev hU y hy
    have h2 : l2n (Pᵀ *ᵥ y) ≤ 2 * ε * l2n y := by
      have e : Pᵀ *ᵥ y = Phᵀ *ᵥ y - (Ph - P)ᵀ *ᵥ y := by
        rw [Matrix.transpose_sub, Matrix.sub_mulVec]; abel
      have h3 := opn_mulVec (opn_transpose hdev) y
      have := l2n_add_le (Phᵀ *ᵥ y) (-((Ph - P)ᵀ *ᵥ y))
      rw [e, sub_eq_add_neg]
      calc l2n (Phᵀ *ᵥ y + -((Ph - P)ᵀ *ᵥ y)) ≤ _ := this
        _ ≤ 2 * ε * l2n y := by rw [l2n_neg]; linarith
    have e2 : Pᵀ *ᵥ y = Q *ᵥ (Kᵀ *ᵥ (Qᵀ *ᵥ y)) := by
      have : Pᵀ = Q * Kᵀ * Qᵀ := by
        rw [hP]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [this, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hQo : ∀ z : Fin m → ℝ, l2n (Q *ᵥ z) = l2n z := l2n_orth hQ
    rw [e2, hQo] at h2
    have h4 := hK.2 (Qᵀ *ᵥ y)
    rw [div_mul_eq_mul_div, le_div_iff₀ hσ]
    linarith
  rw [isOpNormLE_iff]
  refine ⟨by positivity, fun x => ?_⟩
  set y := ((1 - Û * Ûᵀ) * Q) *ᵥ x with hy
  have hperp : Ûᵀ *ᵥ y = 0 := by
    have h0 : Ûᵀ * (1 - Û * Ûᵀ) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hUU, Matrix.one_mul, sub_self]
    have : Ûᵀ * ((1 - Û * Ûᵀ) * Q) = 0 := by
      rw [← Matrix.mul_assoc, h0, Matrix.zero_mul]
    rw [hy, Matrix.mulVec_mulVec, this, Matrix.zero_mulVec]
  have hyy : y ⬝ᵥ y = (Qᵀ *ᵥ y) ⬝ᵥ x := by
    have e : y = Q *ᵥ x - Û *ᵥ (Ûᵀ *ᵥ (Q *ᵥ x)) := by
      rw [hy, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec,
        Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec _ Û Ûᵀ]
    have h1 : y ⬝ᵥ (Û *ᵥ (Ûᵀ *ᵥ (Q *ᵥ x))) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hperp, zero_dotProduct]
    have h2 : y ⬝ᵥ y = y ⬝ᵥ (Q *ᵥ x) := by
      calc y ⬝ᵥ y = y ⬝ᵥ (Q *ᵥ x - Û *ᵥ (Ûᵀ *ᵥ (Q *ᵥ x))) := by rw [← e]
        _ = y ⬝ᵥ (Q *ᵥ x) := by rw [dotProduct_sub, h1, sub_zero]
    rw [h2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h5 := hQt y hperp
  have h6 : (Qᵀ *ᵥ y) ⬝ᵥ x ≤ l2n (Qᵀ *ᵥ y) * l2n x := dot_le_l2n _ _
  have h7 : l2n y ^ 2 ≤ (2 * ε / σ) * l2n y * l2n x := by
    rw [l2n_sq_dot, hyy]
    calc _ ≤ _ := h6
      _ ≤ (2 * ε / σ * l2n y) * l2n x :=
          mul_le_mul_of_nonneg_right h5 (l2n_nonneg _)
      _ = _ := by ring
  rcases (l2n_nonneg y).eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg (by positivity) (l2n_nonneg _)
  · nlinarith

private lemma proj_eq (Q Û : Matrix ν (Fin m) ℝ) (x : Fin m → ℝ) :
    ((1 - Û * Ûᵀ) * Q) *ᵥ x = Q *ᵥ x - Û *ᵥ (Ûᵀ *ᵥ (Q *ᵥ x)) := by
  rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]

omit [DecidableEq ν] in
private lemma perp_part {Û : Matrix ν (Fin m) ℝ} (hUU : Ûᵀ * Û = 1) (z : ν → ℝ) :
    Ûᵀ *ᵥ (z - Û *ᵥ (Ûᵀ *ᵥ z)) = 0 := by
  classical
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec, sub_self]

private lemma gamma_lowB {Q Û : Matrix ν (Fin m) ℝ} (hUU : Ûᵀ * Û = 1) (hQ : Qᵀ * Q = 1) {s : ℝ}
    (hs : IsOpNormLE ((1 - Û * Ûᵀ) * Q) s) (hs1 : s ≤ 1) : LowB (Ûᵀ * Q) (1 - s ^ 2) := by
  have hs0 : 0 ≤ s := hs.1
  have hc0 : 0 ≤ 1 - s ^ 2 := by nlinarith
  refine ⟨hc0, fun x => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, u = Û *ᵥ (Ûᵀ *ᵥ (Q *ᵥ x)) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = Q *ᵥ x - u := ⟨_, rfl⟩
  have hperp : Ûᵀ *ᵥ y = 0 := by rw [hy, hu]; exact perp_part hUU _
  have e : Q *ᵥ x = u + y := by rw [hy]; abel
  have huy : u ⬝ᵥ y = 0 := by
    rw [hu, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hperp,
      zero_dotProduct]
  have hn : l2n (Q *ᵥ x) ^ 2 = l2n u ^ 2 + l2n y ^ 2 := by
    rw [l2n_sq_dot, l2n_sq_dot, l2n_sq_dot, e, add_dotProduct, dotProduct_add, dotProduct_add,
      huy, dotProduct_comm y u, huy]
    ring
  have hu2 : l2n u = l2n ((Ûᵀ * Q) *ᵥ x) := by
    rw [hu, l2n_orth hUU, Matrix.mulVec_mulVec]
  have hx : l2n (Q *ᵥ x) = l2n x := l2n_orth hQ x
  have hy2 : l2n y ≤ s * l2n x := by
    have := opn_mulVec hs x
    rwa [proj_eq, ← hu, ← hy] at this
  have hy3 : l2n y ^ 2 ≤ s ^ 2 * l2n x ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (l2n_nonneg _) hy2 2
  have hfin : ((1 - s ^ 2) * l2n x) ^ 2 ≤ l2n ((Ûᵀ * Q) *ᵥ x) ^ 2 := by
    rw [← hu2]
    have h1 : l2n u ^ 2 = l2n x ^ 2 - l2n y ^ 2 := by rw [hx] at hn; linarith
    rw [h1, mul_pow]
    have hx2 := sq_nonneg (l2n x)
    nlinarith [mul_nonneg hc0 hx2, mul_nonneg hc0 (mul_nonneg hc0 hx2), mul_nonneg hs0 hs0]
  exact (pow_le_pow_iff_left₀ (mul_nonneg hc0 (l2n_nonneg _)) (l2n_nonneg _) two_ne_zero).1 hfin

end Sub2

end

/-! ### Singular values of projected frames -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Frame

variable {ν κ : Type*} [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
private lemma lowB_of_frame {k : ℕ} (hk : Fintype.card κ =
    k) {K : Matrix κ κ ℝ} {F : Matrix κ (Fin k) ℝ}
    {c : ℝ} (hc : 0 < c) (hF : IsOpNormLE F 1) (h : LowB (K * F) c) : LowB K c := by
  classical
  have hinj : Function.Injective (Matrix.mulVecLin F) := by
    intro x y hxy
    have hxy' : F *ᵥ x = F *ᵥ y := hxy
    have h1 := h.2 (x - y)
    have e : (K * F) *ᵥ (x - y) = 0 := by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hxy', sub_self, Matrix.mulVec_zero]
    rw [e] at h1
    have h0 : l2n (0 : κ → ℝ) = 0 := by unfold l2n; simp
    rw [h0] at h1
    have h2 : l2n (x - y) ≤ 0 := by nlinarith [l2n_nonneg (x - y)]
    have h3 : l2n (x - y) = 0 := le_antisymm h2 (l2n_nonneg _)
    have h5 : ∑ z, (x - y) z ^ 2 = 0 := by
      have := l2n_sq (x - y)
      rw [h3] at this; simpa using this.symm
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => sq_nonneg _)).1 h5
    funext z
    have := this z (Finset.mem_univ z)
    simpa [sub_eq_zero] using this
  have hsurj : Function.Surjective (Matrix.mulVecLin F) := by
    have hd : Module.finrank ℝ (Fin k → ℝ) = Module.finrank ℝ (κ → ℝ) := by
      simp [Module.finrank_fintype_fun_eq_card, hk]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hinj
  refine ⟨hc.le, fun y => ?_⟩
  obtain ⟨x, hx⟩ := hsurj y
  have hx' : F *ᵥ x = y := hx
  have h1 := h.2 x
  rw [← Matrix.mulVec_mulVec, hx'] at h1
  have h2 := opn_mulVec hF x
  rw [hx', one_mul] at h2
  calc c * l2n y ≤ c * l2n x := mul_le_mul_of_nonneg_left h2 hc.le
    _ ≤ _ := h1

omit [DecidableEq ν] in
private lemma lowB_K_of_singular {k : ℕ} (hk : Fintype.card κ = k) {P : Matrix ν ν ℝ}
    {Q : Matrix ν κ ℝ} {K : Matrix κ κ ℝ} {σ : ℝ} (hσ : 0 < σ) (hP : P = Q * K * Qᵀ)
    (hQ : Qᵀ * Q = 1) (h : IsSingularLowerBound P k σ) : LowB K σ := by
  classical
  obtain ⟨E, hE, hlow⟩ := h
  refine lowB_of_frame hk hσ (F := Qᵀ * E) ?_ ?_
  · simpa using opn_mul (opn_transpose (opn_orth hQ)) (opn_orth hE)
  · refine ⟨hσ.le, fun x => ?_⟩
    have h1 := hlow x
    have e1 : √(x ⬝ᵥ x) = l2n x := sqrt_dot_eq x
    rw [e1, sqrt_dot_eq] at h1
    have e2 : P *ᵥ (E *ᵥ x) = Q *ᵥ (K *ᵥ (Qᵀ *ᵥ (E *ᵥ x))) := by
      rw [hP, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [e2, l2n_orth hQ] at h1
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact h1

end Frame

end

/-! ### Orthogonal factors -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section OrthFactor

variable {ν κ : Type*} [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ν] in
private lemma exists_orth_factor (O : Matrix ν κ ℝ) {c : ℝ} (hc : 0 < c) (h : LowB O c) :
    ∃ Q : Matrix ν κ ℝ, ∃ Z : Matrix κ κ ℝ, Qᵀ * Q = 1 ∧ O = Q * Z ∧
      ∀ x, l2n (Z *ᵥ x) = l2n (O *ᵥ x) := by
  classical
  have hG : (Oᵀ * O)ᵀ = Oᵀ * O := by simp [Matrix.transpose_mul]
  have hlow : ∀ x : κ → ℝ, c ^ 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((Oᵀ * O) *ᵥ x) := by
    intro x
    have e : x ⬝ᵥ ((Oᵀ * O) *ᵥ x) = (O *ᵥ x) ⬝ᵥ (O *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose]
    rw [e, ← l2n_sq_dot, ← l2n_sq_dot, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hc.le (l2n_nonneg _)) (h.2 x) 2
  obtain ⟨S, hS, hSG⟩ := exists_halfInv hG (by positivity) hlow
  have h1 : S * (S * (Oᵀ * O)) = 1 := mul_eq_one_comm.1 hSG
  have hQ : (O * S)ᵀ * (O * S) = 1 := by
    have : (O * S)ᵀ * (O * S) = S * (Oᵀ * O) * S := by
      rw [Matrix.transpose_mul, hS]; simp only [Matrix.mul_assoc]
    rw [this]; exact hSG
  have hO : O = O * S * (Sᵀ * Oᵀ * O) := by
    calc O = O * (S * (S * (Oᵀ * O))) := by rw [h1, Matrix.mul_one]
      _ = O * S * (Sᵀ * Oᵀ * O) := by rw [hS]; simp only [Matrix.mul_assoc]
  refine ⟨O * S, Sᵀ * Oᵀ * O, hQ, hO, fun x => ?_⟩
  calc l2n ((Sᵀ * Oᵀ * O) *ᵥ x) = l2n ((O * S) *ᵥ ((Sᵀ * Oᵀ * O) *ᵥ x)) := (l2n_orth hQ _).symm
    _ = l2n ((O * S * (Sᵀ * Oᵀ * O)) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
    _ = l2n (O *ᵥ x) := by rw [← hO]

end OrthFactor

end

/-! ### Perturbation of the symmetrizers -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section SymPert

variable {ν ι μ κ : Type*} [Fintype ν] [Fintype ι] [Fintype μ] [Fintype κ] [DecidableEq ν]
  [DecidableEq ι] [DecidableEq μ] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [DecidableEq ν] in
private lemma opn_mul3 {A : Matrix ν ι ℝ} {B : Matrix ι κ ℝ} {C : Matrix κ μ ℝ} {a b c : ℝ}
    (hA : IsOpNormLE A a) (hB : IsOpNormLE B b) (hC : IsOpNormLE C c) :
    IsOpNormLE (A * B * C) (a * b * c) := opn_mul (opn_mul hA hB) hC

omit [DecidableEq ι] [DecidableEq μ] [DecidableEq ν] in
private lemma sym_pert (U : Matrix ν μ ℝ) (UH : Matrix ι κ ℝ) (hU : IsOpNormLE U 1)
    (hUH : IsOpNormLE UH 1) {P13 P13h : Matrix ι ι ℝ} {P23 P23h : Matrix ν ι ℝ} {s ε : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hε : ε ≤ s / 2) (hlow : LowB (UHᵀ * P13 * UH) s)
    (h13 : IsOpNormLE (P13h - P13) ε) (h23 : IsOpNormLE (P23h - P23) ε)
    (hP23 : IsOpNormLE P23 1) :
    IsOpNormLE (symmetrizer1 U UH P23h P13h - symmetrizer1 U UH P23 P13) (4 * ε / s ^ 2) ∧
      IsOpNormLE (symmetrizer1 U UH P23h P13h) (3 / s) := by
  classical
  have hε0 : 0 ≤ ε := h13.1
  set a := UHᵀ * P13 * UH with ha
  set ah := UHᵀ * P13h * UH with hah
  set b := Uᵀ * P23 * UH with hb
  set bh := Uᵀ * P23h * UH with hbh
  have hUt := opn_transpose hU
  have hUHt := opn_transpose hUH
  have hda : IsOpNormLE (a - ah) ε := by
    have : a - ah = UHᵀ * (-(P13h - P13)) * UH := by
      simp only [ha, hah, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul]; abel
    rw [this]
    have := opn_mul3 hUHt (opn_neg h13) hUH
    simpa using this
  have hdb : IsOpNormLE (bh - b) ε := by
    have : bh - b = Uᵀ * (P23h - P23) * UH := by
      simp only [hb, hbh, Matrix.mul_sub, Matrix.sub_mul]
    rw [this]
    have := opn_mul3 hUt h23 hUH
    simpa using this
  have hbn : IsOpNormLE b 1 := by
    have := opn_mul3 hUt hP23 hUH
    simpa using this
  have hlowh : LowB ah (s - ε) := by
    have e : ah = a + (ah - a) := by abel
    rw [e]
    refine lowB_perturb hlow ?_ (by linarith)
    have : ah - a = -(a - ah) := by abel
    rw [this]; exact opn_neg hda
  have hs2 : 0 < s - ε := by linarith
  have hdeta := lowB_det hlow hs
  have hdetah := lowB_det hlowh hs2
  have hainv := lowB_inv hlow hs
  have hahinv := lowB_inv hlowh hs2
  have hahinv' : IsOpNormLE ah⁻¹ (2 / s) := by
    refine opn_mono hahinv ?_
    rw [div_le_div_iff₀ hs2 hs]; linarith
  have hdiff : ah⁻¹ - a⁻¹ = ah⁻¹ * (a - ah) * a⁻¹ := inv_sub_inv hdeta hdetah
  have hdiffn : IsOpNormLE (ah⁻¹ - a⁻¹) (2 / s * ε * (1 / s)) := by
    rw [hdiff]; exact opn_mul3 hahinv' hda hainv
  have hS : symmetrizer1 U UH P23h P13h - symmetrizer1 U UH P23 P13 =
      (bh - b) * ah⁻¹ + b * (ah⁻¹ - a⁻¹) := by
    simp only [symmetrizer1, ← ha, ← hah, ← hb, ← hbh]
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  constructor
  · rw [hS]
    have := opn_add (opn_mul hdb hahinv') (opn_mul hbn hdiffn)
    refine opn_mono this ?_
    have hs2' : 0 < s ^ 2 := by positivity
    rw [show 4 * ε / s ^ 2 = 4 * ε / s ^ 2 from rfl]
    have e : ε * (2 / s) + 1 * (2 / s * ε * (1 / s)) = (2 * s * ε + 2 * ε) / s ^ 2 := by
      field_simp
    rw [e, div_le_div_iff_of_pos_right hs2']
    nlinarith
  · simp only [symmetrizer1, ← hah, ← hbh]
    have hbhn : IsOpNormLE bh (1 + ε) := by
      have : bh = b + (bh - b) := by abel
      rw [this]; exact opn_add hbn hdb
    have := opn_mul hbhn hahinv'
    refine opn_mono this ?_
    have e : (1 + ε) * (2 / s) = (2 + 2 * ε) / s := by field_simp
    rw [e, div_le_div_iff_of_pos_right hs]
    linarith

end SymPert

end

/-! ### Perturbation of the symmetrized moments -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section SymPert2

variable {ν ι μ κ : Type*} [Fintype ν] [Fintype ι] [Fintype μ] [Fintype κ] [DecidableEq ν]
  [DecidableEq ι] [DecidableEq μ] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [DecidableEq ν] in
private lemma pair_pert (U : Matrix ν μ ℝ) (UH : Matrix ι κ ℝ) (hU : IsOpNormLE U 1)
    (hUH : IsOpNormLE UH 1) {S S' : Matrix μ κ ℝ} {P12 P12h : Matrix ι ν ℝ} {ξ ζ ρ ε : ℝ}
    (hS : IsOpNormLE (S' - S) ξ) (hS0 : IsOpNormLE S ζ) (hP : IsOpNormLE (P12h - P12) ε)
    (hPh : IsOpNormLE P12h ρ) :
    IsOpNormLE (symmetrizedPair U UH S' P12h - symmetrizedPair U UH S P12) (ξ * ρ + ζ * ε) := by
  classical
  have hUHt := opn_transpose hUH
  have hX : ∀ (T : Matrix μ κ ℝ) (P : Matrix ι ν ℝ), (UH * Tᵀ)ᵀ * P * U = T * UHᵀ * P * U := by
    intro T P; simp [Matrix.transpose_mul]
  have hZ : IsOpNormLE ((S' * UHᵀ * P12h * U) - (S * UHᵀ * P12 * U)) (ξ * ρ + ζ * ε) := by
    have e : (S' * UHᵀ * P12h * U) - (S * UHᵀ * P12 * U) =
        (S' - S) * UHᵀ * P12h * U + S * UHᵀ * (P12h - P12) * U := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [e]
    have h1 := opn_mul (opn_mul (opn_mul hS hUHt) hPh) hU
    have h2 := opn_mul (opn_mul (opn_mul hS0 hUHt) hP) hU
    have := opn_add h1 h2
    simpa using this
  have e : symmetrizedPair U UH S' P12h - symmetrizedPair U UH S P12 =
      (1 / 2 : ℝ) • ((S' * UHᵀ * P12h * U) - (S * UHᵀ * P12 * U) +
        ((S' * UHᵀ * P12h * U) - (S * UHᵀ * P12 * U))ᵀ) := by
    unfold symmetrizedPair
    rw [hX, hX, Matrix.transpose_sub, ← smul_sub]
    congr 1
    abel
  rw [e]
  have h3 := opn_smul (1 / 2 : ℝ) (opn_add hZ (opn_transpose hZ))
  refine opn_mono h3 ?_
  have : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  rw [this]; linarith

private lemma tensorApply_sub_P {α β γ ι₁ ι₂ ι₃ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P P' : α → β → γ → ℝ) (A : Matrix α ι₁ ℝ) (B : Matrix β ι₂ ℝ) (C : Matrix γ ι₃ ℝ) :
    tensorApply (fun a b c => P' a b c - P a b c) A B C =
      fun i j k => tensorApply P' A B C i j k - tensorApply P A B C i j k := by
  funext i j k
  simp only [tensorApply, sub_mul, ← Finset.sum_sub_distrib]

private lemma tensorApply_sub_A {α β γ ι₁ ι₂ ι₃ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : α → β → γ → ℝ) (A A' : Matrix α ι₁ ℝ) (B : Matrix β ι₂ ℝ) (C : Matrix γ ι₃ ℝ) :
    tensorApply P (A' - A) B C =
      fun i j k => tensorApply P A' B C i j k - tensorApply P A B C i j k := by
  funext i j k
  simp only [tensorApply, Matrix.sub_apply, mul_sub, sub_mul, ← Finset.sum_sub_distrib]

private lemma tensorApply_sub_C {α β γ ι₁ ι₂ ι₃ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : α → β → γ → ℝ) (A : Matrix α ι₁ ℝ) (B : Matrix β ι₂ ℝ) (C C' : Matrix γ ι₃ ℝ) :
    tensorApply P A B (C' - C) =
      fun i j k => tensorApply P A B C' i j k - tensorApply P A B C i j k := by
  funext i j k
  simp only [tensorApply, Matrix.sub_apply, mul_sub, ← Finset.sum_sub_distrib]

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [DecidableEq ν] in
private lemma triple_pert (U : Matrix ν μ ℝ) (UH : Matrix ι κ ℝ) (hU : IsOpNormLE U 1)
    (hUH : IsOpNormLE UH 1) {S1 S1' S3 S3' : Matrix μ κ ℝ} {P P' : ι → ν → ι → ℝ}
    {ε ρ ξ1 ξ3 ζ1 ζ1' ζ3' : ℝ} (hP : IsTensorOpNormLE (fun a b c => P' a b c - P a b c) ε)
    (hP0 : IsTensorOpNormLE P ρ) (h1 : IsOpNormLE (S1' - S1) ξ1) (h3 : IsOpNormLE (S3' - S3) ξ3)
    (hS1 : IsOpNormLE S1 ζ1) (hS1' : IsOpNormLE S1' ζ1') (hS3' : IsOpNormLE S3' ζ3') :
    IsTensorOpNormLE (fun i j k => symmetrizedTriple U UH S1' S3' P' i j k -
        symmetrizedTriple U UH S1 S3 P i j k) (ε * ζ1' * 1 * ζ3' + ρ * ξ1 * 1 * ζ3' + ρ * ζ1 * 1 *
            ξ3) := by
  classical
  have hA' : IsOpNormLE (UH * S1'ᵀ) (1 * ζ1') := opn_mul hUH (opn_transpose hS1')
  have hC' : IsOpNormLE (UH * S3'ᵀ) (1 * ζ3') := opn_mul hUH (opn_transpose hS3')
  have hdA : IsOpNormLE (UH * S1'ᵀ - UH * S1ᵀ) (1 * ξ1) := by
    have : UH * S1'ᵀ - UH * S1ᵀ = UH * (S1' - S1)ᵀ := by
      rw [Matrix.transpose_sub, Matrix.mul_sub]
    rw [this]; exact opn_mul hUH (opn_transpose h1)
  have hdC : IsOpNormLE (UH * S3'ᵀ - UH * S3ᵀ) (1 * ξ3) := by
    have : UH * S3'ᵀ - UH * S3ᵀ = UH * (S3' - S3)ᵀ := by
      rw [Matrix.transpose_sub, Matrix.mul_sub]
    rw [this]; exact opn_mul hUH (opn_transpose h3)
  have hA : IsOpNormLE (UH * S1ᵀ) (1 * ζ1) := opn_mul hUH (opn_transpose hS1)
  have e : (fun i j k => symmetrizedTriple U UH S1' S3' P' i j k -
        symmetrizedTriple U UH S1 S3 P i j k) =
      fun i j k => (tensorApply (fun a b c => P' a b c - P a b c) (UH * S1'ᵀ) U (UH * S3'ᵀ) i j k +
        tensorApply P (UH * S1'ᵀ - UH * S1ᵀ) U (UH * S3'ᵀ) i j k) +
        tensorApply P (UH * S1ᵀ) U (UH * S3'ᵀ - UH * S3ᵀ) i j k := by
    funext i j k
    rw [tensorApply_sub_P, tensorApply_sub_A, tensorApply_sub_C]
    simp only [symmetrizedTriple]
    ring
  rw [e]
  have t1 := tn_apply hP hA' hU hC'
  have t2 := tn_apply hP0 hdA hU hC'
  have t3 := tn_apply hP0 hA hU hdC
  have := tn_add (tn_add t1 t2) t3
  refine tn_mono this ?_
  nlinarith

end SymPert2

end

/-! ### Whitening -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Whiten

variable {μ : Type*} [Fintype μ] [DecidableEq μ]

private lemma whiten_facts {M2 W : Matrix μ μ ℝ} (hW : IsWhitening M2 W) {ℓ w ω : ℝ} (hℓ : 0 < ℓ)
    (hlow : ∀ x : μ → ℝ, ℓ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M2 *ᵥ x))
    (hup : IsOpNormLE M2 (ω ^ 2)) (hw0 : 0 ≤ w) (hω0 : 0 ≤ ω) (hw : 1 ≤ w ^ 2 * ℓ) :
    Wᵀ * M2 * W = 1 ∧ IsUnit Wᵀ.det ∧ IsOpNormLE W w ∧ IsOpNormLE (Wᵀ)⁻¹ ω := by
  obtain ⟨E, d, hE, hM, hWE⟩ := hW
  have hEE : E * Eᵀ = 1 := mul_eq_one_comm.1 hE
  -- eigenvalue bounds
  have hdbd : ∀ i, ℓ ≤ d i ∧ d i ≤ ω ^ 2 := by
    intro i
    set e : μ → ℝ := E *ᵥ Pi.single i 1 with he
    have hee : e ⬝ᵥ e = 1 := by
      have h : e ⬝ᵥ e = (Pi.single i 1 : μ → ℝ) ⬝ᵥ (Pi.single i 1 : μ → ℝ) := by
        rw [he, Matrix.dotProduct_mulVec (E *ᵥ Pi.single i 1) E _, ← Matrix.mulVec_transpose,
          Matrix.mulVec_mulVec, hE, Matrix.one_mulVec]
      rw [h]; simp
    have hMe : M2 *ᵥ e = d i • e := by
      have hD : (diagonal d) *ᵥ (Pi.single i 1 : μ → ℝ) = d i • (Pi.single i 1 : μ → ℝ) := by
        funext j
        rw [Matrix.mulVec_diagonal]
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      have hME : M2 * E = E * diagonal d := by
        rw [hM, Matrix.mul_assoc, Matrix.mul_assoc, hE, Matrix.mul_one]
      rw [he, Matrix.mulVec_mulVec, hME, ← Matrix.mulVec_mulVec, hD, Matrix.mulVec_smul]
    have hq : e ⬝ᵥ (M2 *ᵥ e) = d i := by rw [hMe, dotProduct_smul, hee]; simp
    constructor
    · have := hlow e; rw [hee, mul_one, hq] at this; exact this
    · have h1 := dot_le_l2n e (M2 *ᵥ e)
      have h2 := opn_mulVec hup e
      have hn : l2n e = 1 := by
        have := l2n_sq_dot e; rw [hee] at this; nlinarith [l2n_nonneg e]
      rw [hq, hn, one_mul] at h1
      rw [hn, mul_one] at h2
      linarith
  have hpos : ∀ i, 0 < d i := fun i => lt_of_lt_of_le hℓ (hdbd i).1
  have hs0 : ∀ i, 0 < √(d i) := fun i => Real.sqrt_pos.2 (hpos i)
  have hss : ∀ i, √(d i) * √(d i) = d i := fun i => Real.mul_self_sqrt (hpos i).le
  set Dm : Matrix μ μ ℝ := diagonal fun i => (√(d i))⁻¹ with hDm
  set Ds : Matrix μ μ ℝ := diagonal fun i => √(d i) with hDs
  have hDD : Dm * Ds = 1 := by
    rw [hDm, hDs, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact inv_mul_cancel₀ (hs0 i).ne'
  have hDsDm : Ds * Dm = 1 := mul_eq_one_comm.1 hDD
  have hDmt : Dmᵀ = Dm := by rw [hDm, diagonal_transpose]
  have hWt : Wᵀ = Dm * Eᵀ := by rw [hWE, Matrix.transpose_mul, hDmt]
  have hWM : Wᵀ * M2 * W = 1 := by
    rw [hWt, hWE, hM]
    have : Dm * Eᵀ * (E * diagonal d * Eᵀ) * (E * Dm) = Dm * diagonal d * Dm := by
      simp only [Matrix.mul_assoc]
      have key : ∀ X : Matrix μ μ ℝ, Eᵀ * (E * X) = X := fun X => by
        rw [← Matrix.mul_assoc, hE, Matrix.one_mul]
      rw [key, ← Matrix.mul_assoc Eᵀ E, hE, Matrix.one_mul]
    rw [this, hDm, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    have := hss i
    field_simp
    rw [Real.sq_sqrt (hpos i).le, div_self (hpos i).ne']
  have hinv : Wᵀ * (E * Ds) = 1 := by
    rw [hWt, Matrix.mul_assoc, ← Matrix.mul_assoc Eᵀ E, hE, Matrix.one_mul, hDD]
  have hdet : IsUnit Wᵀ.det := by
    refine isUnit_det_of_right_inverse (B := E * Ds) hinv
  have hinv' : (Wᵀ)⁻¹ = E * Ds := Matrix.inv_eq_right_inv hinv
  refine ⟨hWM, hdet, ?_, ?_⟩
  · rw [hWE]
    have h1 := opn_orth hE
    have h2 : IsOpNormLE Dm w := by
      refine opn_diagonal hw0 fun i => ?_
      rw [abs_of_pos (inv_pos.2 (hs0 i)), inv_eq_one_div, div_le_iff₀ (hs0 i)]
      by_contra hcon
      push Not at hcon
      have h5 : 0 ≤ w * √(d i) := mul_nonneg hw0 (hs0 i).le
      have h6 : (w * √(d i)) ^ 2 < 1 := by nlinarith
      have h7 : (w * √(d i)) ^ 2 = w ^ 2 * d i := by rw [mul_pow, Real.sq_sqrt (hpos i).le]
      have h8 : w ^ 2 * ℓ ≤ w ^ 2 * d i := mul_le_mul_of_nonneg_left (hdbd i).1 (sq_nonneg w)
      linarith
    simpa using opn_mul h1 h2
  · rw [hinv']
    have h1 := opn_orth hE
    have h2 : IsOpNormLE Ds ω := by
      refine opn_diagonal hω0 fun i => ?_
      rw [abs_of_pos (hs0 i)]
      exact Real.sqrt_le_iff.mpr ⟨hω0, (hdbd i).2⟩
    simpa using opn_mul h1 h2

end Whiten

end

/-! ### Approximately orthogonal matrices -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section OrthApprox

variable {μ : Type*} [Fintype μ] [DecidableEq μ]

private lemma orth_approx (Y : Matrix μ μ ℝ) {γ : ℝ} (hγ : γ ≤ 1 / 2) (hΓ : IsOpNormLE (Y * Yᵀ -
    1) γ) :
    ∃ V : Matrix μ μ ℝ, Vᵀ * V = 1 ∧ IsOpNormLE (V - Y) (4 * γ) ∧ IsOpNormLE Y 2 := by
  have hγ0 : 0 ≤ γ := hΓ.1
  have hsymm : (Y * Yᵀ)ᵀ = Y * Yᵀ := by simp [Matrix.transpose_mul]
  have hΓ' : IsOpNormLE (Y * Yᵀ - 1) γ := hΓ
  obtain ⟨S, hS, hSG, hS1⟩ := exists_polar hsymm hγ hΓ'
  have hYt : IsOpNormLE Yᵀ 2 := by
    rw [isOpNormLE_iff]
    refine ⟨by norm_num, fun x => ?_⟩
    have h1 : l2n (Yᵀ *ᵥ x) ^ 2 = x ⬝ᵥ ((Y * Yᵀ) *ᵥ x) := by
      rw [l2n_sq_dot, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x Y,
          ← Matrix.mulVec_transpose]
    have h2 : x ⬝ᵥ ((Y * Yᵀ) *ᵥ x) = x ⬝ᵥ x + x ⬝ᵥ ((Y * Yᵀ - 1) *ᵥ x) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]; ring
    have h3 : x ⬝ᵥ ((Y * Yᵀ - 1) *ᵥ x) ≤ γ * l2n x ^ 2 := by
      have := dot_le_l2n x ((Y * Yᵀ - 1) *ᵥ x)
      have h4 := opn_mulVec hΓ x
      calc _ ≤ l2n x * l2n ((Y * Yᵀ - 1) *ᵥ x) := this
        _ ≤ l2n x * (γ * l2n x) := mul_le_mul_of_nonneg_left h4 (l2n_nonneg _)
        _ = γ * l2n x ^ 2 := by ring
    have h5 : l2n (Yᵀ *ᵥ x) ^ 2 ≤ (2 * l2n x) ^ 2 := by
      rw [h1, h2, ← l2n_sq_dot]
      nlinarith [sq_nonneg (l2n x)]
    exact (pow_le_pow_iff_left₀ (l2n_nonneg _) (by positivity [l2n_nonneg x]) two_ne_zero).1 h5
  have hY2 : IsOpNormLE Y 2 := by simpa using opn_transpose hYt
  refine ⟨S * Y, ?_, ?_, hY2⟩
  · have h1 : (S * Y) * (S * Y)ᵀ = 1 := by
      rw [Matrix.transpose_mul, hS]
      calc S * Y * (Yᵀ * S) = S * (Y * Yᵀ) * S := by simp only [Matrix.mul_assoc]
        _ = 1 := hSG
    have h2 : (S * Y)ᵀ * (S * Y) = 1 := mul_eq_one_comm.1 h1
    exact h2
  · have e : S * Y - Y = (S - 1) * Y := by rw [Matrix.sub_mul, Matrix.one_mul]
    rw [e]
    have := opn_mul hS1 hY2
    refine opn_mono this ?_
    linarith

end OrthApprox

end

/-! ### Perturbation of orthogonal triple products -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section TensorClose

variable {μ : Type*} [Fintype μ] [DecidableEq μ]

private lemma tripleProduct_diag {α β γ : Type*} (X : Matrix α μ ℝ) (Y : Matrix β μ ℝ) (Z : Matrix γ
    μ ℝ)
    (a b c : μ → ℝ) :
    tripleProduct (X * diagonal a) (Y * diagonal b) (Z * diagonal c) =
      tripleProduct (X * diagonal fun h => a h * b h * c h) Y Z := by
  funext i j k
  simp only [tripleProduct, Matrix.mul_diagonal]
  refine Finset.sum_congr rfl fun h _ => ?_
  ring

omit [DecidableEq μ] in
private lemma tripleProduct_sub_X {α β γ : Type*} (X X' : Matrix α μ ℝ) (Y : Matrix β μ ℝ)
    (Z : Matrix γ μ ℝ) :
    tripleProduct (X' - X) Y Z = fun i j k => tripleProduct X' Y Z i j k -
        tripleProduct X Y Z i j k := by
  classical
  funext i j k
  simp only [tripleProduct, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq μ] in
private lemma tripleProduct_sub_Y {α β γ : Type*} (X : Matrix α μ ℝ) (Y Y' : Matrix β μ ℝ)
    (Z : Matrix γ μ ℝ) :
    tripleProduct X (Y' - Y) Z = fun i j k => tripleProduct X Y' Z i j k -
        tripleProduct X Y Z i j k := by
  classical
  funext i j k
  simp only [tripleProduct, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq μ] in
private lemma tripleProduct_sub_Z {α β γ : Type*} (X : Matrix α μ ℝ) (Y : Matrix β μ ℝ)
    (Z Z' : Matrix γ μ ℝ) :
    tripleProduct X Y (Z' - Z) = fun i j k => tripleProduct X Y Z' i j k -
        tripleProduct X Y Z i j k := by
  classical
  funext i j k
  simp only [tripleProduct, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma tripleProduct_close {Y V : Matrix μ μ ℝ} {ρ Λ : ℝ} {lam : μ → ℝ} (hY : IsOpNormLE Y 2)
    (hV : IsOpNormLE V 1) (hYV : IsOpNormLE (Y - V) ρ) (hΛ : 0 ≤ Λ) (hlam : ∀ i, |lam i| ≤ Λ) :
    IsTensorOpNormLE (fun a b c => tripleProduct (Y * diagonal lam) Y Y a b c -
      tripleProduct (V * diagonal lam) V V a b c) (7 * Λ * ρ) := by
  have hD : IsOpNormLE (diagonal lam : Matrix μ μ ℝ) Λ := opn_diagonal hΛ hlam
  have hVD : IsOpNormLE (V * diagonal lam) (1 * Λ) := opn_mul hV hD
  have hYVD : IsOpNormLE ((Y - V) * diagonal lam) (ρ * Λ) := opn_mul hYV hD
  have hYV' : IsOpNormLE (Y - V) ρ := hYV
  have e : (fun a b c => tripleProduct (Y * diagonal lam) Y Y a b c -
      tripleProduct (V * diagonal lam) V V a b c) =
      fun a b c => (tripleProduct ((Y - V) * diagonal lam) Y Y a b c +
        tripleProduct (V * diagonal lam) (Y - V) Y a b c) +
        tripleProduct (V * diagonal lam) V (Y - V) a b c := by
    funext a b c
    have h1 := congrFun (congrFun (congrFun (tripleProduct_sub_X (V * diagonal lam) (Y *
        diagonal lam) Y Y) a) b) c
    have h2 := congrFun (congrFun (congrFun (tripleProduct_sub_Y (V * diagonal lam) V Y Y) a) b) c
    have h3 := congrFun (congrFun (congrFun (tripleProduct_sub_Z (V * diagonal lam) V V Y) a) b) c
    rw [Matrix.sub_mul]
    rw [h1, h2, h3]
    ring
  rw [e]
  have t1 := tn_triple hYVD hY hY
  have t2 := tn_triple hVD hYV' hY
  have t3 := tn_triple hVD hV hYV'
  have := tn_add (tn_add t1 t2) t3
  refine tn_mono this ?_
  nlinarith [mul_nonneg hΛ hYV.1]

end TensorClose

end

/-! ### Tensor forms -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section VecStep

variable {μ : Type*} [Fintype μ] [DecidableEq μ]

/-- Trilinear form. -/
private def tf (G : μ → μ → μ → ℝ) (x y z : μ → ℝ) : ℝ := ∑ a, ∑ b, ∑ c, G a b c * x a * y b * z c

omit [DecidableEq μ] in
private lemma tf_sub_left (G : μ → μ → μ → ℝ) (x x' y z : μ → ℝ) :
    tf G (fun a => x a - x' a) y z = tf G x y z - tf G x' y z := by
  classical
  simp only [tf, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
  ring

omit [DecidableEq μ] in
private lemma tf_sub_mid (G : μ → μ → μ → ℝ) (x y y' z : μ → ℝ) :
    tf G x (fun a => y a - y' a) z = tf G x y z - tf G x y' z := by
  classical
  simp only [tf, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
  ring

omit [DecidableEq μ] in
private lemma tf_sub_right (G : μ → μ → μ → ℝ) (x y z z' : μ → ℝ) :
    tf G x y (fun a => z a - z' a) = tf G x y z - tf G x y z' := by
  classical
  simp only [tf, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
  ring

omit [DecidableEq μ] in
private lemma tensorEval_eq_tf (G : μ → μ → μ → ℝ) (v : μ → ℝ) : tensorEval G v = tf G v v v := rfl

omit [DecidableEq μ] in
private lemma tf_le {G : μ → μ → μ → ℝ} {N : ℝ} (hG : IsTensorOpNormLE G N) (x y z : μ → ℝ) :
    |tf G x y z| ≤ N * l2n x * l2n y * l2n z := by
  classical
  have := (tn_iff G N).1 hG
  exact this.2 x y z

omit [DecidableEq μ] in
private lemma cubic_diff {G : μ → μ → μ → ℝ} {N : ℝ} (hG : IsTensorOpNormLE G N) (x y : μ →
    ℝ) {r : ℝ}
    (hxy : l2n (fun a => x a - y a) ≤ r) (hx : l2n x ≤ 2) (hy : l2n y ≤ 1) :
    |tensorEval G x - tensorEval G y| ≤ 7 * N * r := by
  classical
  have hN := ((tn_iff G N).1 hG).1
  have e : tensorEval G x - tensorEval G y =
      tf G (fun a => x a - y a) x x + tf G y (fun a => x a - y a) x +
        tf G y y (fun a => x a - y a) := by
    rw [tensorEval_eq_tf, tensorEval_eq_tf, tf_sub_left, tf_sub_mid, tf_sub_right]
    ring
  rw [e]
  have h1 := tf_le hG (fun a => x a - y a) x x
  have h2 := tf_le hG y (fun a => x a - y a) x
  have h3 := tf_le hG y y (fun a => x a - y a)
  have hd := l2n_nonneg (fun a => x a - y a)
  have hx0 := l2n_nonneg x
  have hy0 := l2n_nonneg y
  calc _ ≤ |tf G (fun a => x a - y a) x x| + |tf G y (fun a => x a - y a) x| +
        |tf G y y (fun a => x a - y a)| := by
          have := abs_add_le (tf G (fun a => x a - y a) x x) (tf G y (fun a => x a - y a) x)
          have := abs_add_le (tf G (fun a => x a - y a) x x + tf G y (fun a => x a - y a) x)
            (tf G y y (fun a => x a - y a))
          linarith
    _ ≤ N * l2n (fun a => x a - y a) * l2n x * l2n x + N * l2n y * l2n (fun a => x a - y a) *
        l2n x +
        N * l2n y * l2n y * l2n (fun a => x a - y a) := add_le_add (add_le_add h1 h2) h3
    _ ≤ 7 * N * r := by
        have hrd : l2n (fun a => x a - y a) ≤ r := hxy
        nlinarith [mul_nonneg hN hd, mul_nonneg (mul_nonneg hN hd) hx0, mul_nonneg hN hy0,
          mul_nonneg (mul_nonneg hN hd) hy0, mul_nonneg (mul_nonneg hN hy0) hx0,
          mul_nonneg (mul_nonneg hN hd) (mul_nonneg hx0 hx0)]

omit [DecidableEq μ] in
private lemma l2n_add3 (x y z : μ → ℝ) : l2n (fun a => x a + y a + z a) ≤ l2n x + l2n y + l2n z :=
    by
  classical
  have h1 := l2n_add_le (fun a => x a + y a) z
  have h2 := l2n_add_le x y
  linarith

omit [DecidableEq μ] in
private lemma vec_step {G : μ → μ → μ → ℝ} {N : ℝ} (hG : IsTensorOpNormLE G N) (v vt y : μ → ℝ)
    (lam EG r ρ : ℝ) (hv : l2n (fun a => v a - vt a) ≤ r) (hr1 : r ≤ 1) (hvt : l2n vt = 1)
    (hgt : |tensorEval G vt - lam| ≤ EG) (hy : l2n (fun a => vt a - y a) ≤ ρ) (hlam : 0 ≤ lam) :
    l2n (fun a => tensorEval G v * v a - lam * y a) ≤
      (lam + (EG + 7 * N * r)) * r + (EG + 7 * N * r) + lam * ρ := by
  classical
  have hr0 : 0 ≤ r := (l2n_nonneg _).trans hv
  have hv2 : l2n v ≤ 2 := by
    have := l2n_add_le (fun a => v a - vt a) vt
    have e : (fun a => (v a - vt a) + vt a) = v := by funext a; ring
    simp only [e] at this
    linarith
  have hcub := cubic_diff hG v vt hv hv2 hvt.le
  set g := tensorEval G v with hg
  have hgl : |g - lam| ≤ EG + 7 * N * r := by
    calc |g - lam| = |(tensorEval G v - tensorEval G vt) + (tensorEval G vt - lam)| := by
          congr 1; ring
      _ ≤ |tensorEval G v - tensorEval G vt| + |tensorEval G vt - lam| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hgabs : |g| ≤ lam + (EG + 7 * N * r) := by
    calc |g| = |(g - lam) + lam| := by congr 1; ring
      _ ≤ |g - lam| + |lam| := abs_add_le _ _
      _ ≤ _ := by rw [abs_of_nonneg hlam]; linarith
  have e : (fun a => g * v a - lam * y a) = fun a => g * (v a - vt a) + (g - lam) * vt a +
      lam * (vt a - y a) := by funext a; ring
  rw [e]
  have h1 := l2n_add3 (fun a => g * (v a - vt a)) (fun a => (g - lam) * vt a)
    (fun a => lam * (vt a - y a))
  have hs1 : l2n (fun a => g * (v a - vt a)) = |g| * l2n (fun a => v a - vt a) := by
    exact l2n_smul g (fun a => v a - vt a)
  have hs2 : l2n (fun a => (g - lam) * vt a) = |g - lam| * l2n vt := by
    exact l2n_smul (g - lam) vt
  have hs3 : l2n (fun a => lam * (vt a - y a)) = |lam| * l2n (fun a => vt a - y a) := by
    exact l2n_smul lam (fun a => vt a - y a)
  rw [hs1, hs2, hs3, hvt, abs_of_nonneg hlam] at h1
  have hd1 := l2n_nonneg (fun a => v a - vt a)
  have hd3 := l2n_nonneg (fun a => vt a - y a)
  calc _ ≤ _ := h1
    _ ≤ (lam + (EG + 7 * N * r)) * r + (EG + 7 * N * r) * 1 + lam * ρ := by
        have hEG : 0 ≤ EG := (abs_nonneg _).trans hgt
        have hN : 0 ≤ N := hG.1
        have := mul_le_mul hgabs hv hd1 (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left hy hlam, abs_nonneg (g - lam), abs_nonneg g,
          mul_nonneg (abs_nonneg g) hd1]
    _ = _ := by ring

end VecStep

end

/-! ### Recovery of a column -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section ColBound

variable {μ : Type*} [Fintype μ] [DecidableEq μ]

private lemma l2n_single (i : μ) : l2n (Pi.single i (1 : ℝ) : μ → ℝ) = 1 := by
  have h1 : (Pi.single i (1 : ℝ) : μ → ℝ) ⬝ᵥ (Pi.single i (1 : ℝ) : μ → ℝ) = 1 := by simp
  have h2 := l2n_sq_dot (Pi.single i (1 : ℝ) : μ → ℝ)
  rw [h1] at h2
  nlinarith [l2n_nonneg (Pi.single i (1 : ℝ) : μ → ℝ)]

private lemma col_bound {G : μ → μ → μ → ℝ} {V Y Wi : Matrix μ μ ℝ} {lam : μ → ℝ}
    {Λ EG C₀ ρ ω : ℝ} (i : μ) (v : μ → ℝ) (hVV : Vᵀ * V = 1)
    (hG1 : IsTensorOpNormLE (fun a b c => G a b c - tripleProduct (V * diagonal lam) V V a b c) EG)
    (hlam1 : ∀ j, 1 ≤ lam j) (hlamΛ : ∀ j, lam j ≤ Λ) (hEG0 : 0 ≤ EG) (hC₀ : 0 ≤ C₀)
    (hE2 : C₀ * EG ≤ 1) (hE1 : EG ≤ 1)
    (hv : IsVecNormLE (fun a => v a - V a i) (C₀ * EG / lam i))
    (hVY : IsOpNormLE (V - Y) ρ) (hWi : IsOpNormLE Wi ω) :
    l2n (Wi *ᵥ (fun a => tensorEval G v * v a - lam i * Y a i)) ≤
      ω * (EG * (C₀ + 2 + 28 * Λ * C₀) + Λ * ρ) := by
  set vt : μ → ℝ := fun a => V a i with hvt
  have hρ0 : 0 ≤ ρ := hVY.1
  have hΛ1 : 1 ≤ Λ := (hlam1 i).trans (hlamΛ i)
  have hlam0 : 0 < lam i := lt_of_lt_of_le one_pos (hlam1 i)
  have hvt1 : l2n vt = 1 := by
    have h1 : vt ⬝ᵥ vt = 1 := by
      have := congrFun (congrFun hVV i) i
      simpa [Matrix.mul_apply, dotProduct, hvt, Matrix.one_apply_eq] using this
    have := l2n_sq_dot vt
    rw [h1] at this
    nlinarith [l2n_nonneg vt]
  have hVtv : Vᵀ *ᵥ vt = Pi.single i 1 := by
    funext h
    have := congrFun (congrFun hVV h) i
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hvt, this, Matrix.one_apply]
    by_cases hh : h = i
    · subst hh; simp
    · simp [hh]
  have hTV : tensorEval (tripleProduct (V * diagonal lam) V V) vt = lam i := by
    rw [tensorEval_tripleProduct]
    have e1 : (V * diagonal lam)ᵀ *ᵥ vt = fun h => lam h * (Pi.single i (1 : ℝ) : μ → ℝ) h := by
      rw [Matrix.transpose_mul, diagonal_transpose, ← Matrix.mulVec_mulVec, hVtv]
      funext h
      rw [Matrix.mulVec_diagonal]
    rw [e1, hVtv]
    rw [Finset.sum_eq_single i]
    · simp
    · intro h _ hh; simp [hh]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hgt : |tensorEval G vt - lam i| ≤ EG := by
    have e : tensorEval G vt - lam i = tensorEval (fun a b c => G a b c -
        tripleProduct (V * diagonal lam) V V a b c) vt := by
      rw [← hTV]
      simp only [tensorEval, sub_mul, Finset.sum_sub_distrib]
    rw [e]
    have := tn_eval hG1 vt
    rw [hvt1] at this
    simpa using this
  have hGn : IsTensorOpNormLE G (Λ + EG) := by
    have e : G = fun a b c => tripleProduct (V * diagonal lam) V V a b c +
        (G a b c - tripleProduct (V * diagonal lam) V V a b c) := by
      funext a b c; ring
    have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ1
    have hlamΛ' : ∀ j, |lam j| ≤ Λ := fun j => by
      rw [abs_of_pos (lt_of_lt_of_le one_pos (hlam1 j))]; exact hlamΛ j
    have h1 : IsTensorOpNormLE (tripleProduct (V * diagonal lam) V V) (1 * Λ * 1 * 1) :=
      tn_triple (opn_mul (opn_orth hVV) (opn_diagonal hΛ0 hlamΛ')) (opn_orth hVV) (opn_orth hVV)
    have := tn_add h1 hG1
    rw [e]
    refine tn_mono this ?_
    linarith
  have hrr : 0 ≤ C₀ * EG / lam i := hv.1
  have hv1 : l2n (fun a => v a - vt a) ≤ C₀ * EG / lam i := by
    have h1 : l2n (fun a => v a - vt a) ^ 2 ≤ (C₀ * EG / lam i) ^ 2 := by
      rw [l2n_sq_dot]; exact hv.2
    exact (pow_le_pow_iff_left₀ (l2n_nonneg _) hrr two_ne_zero).1 h1
  have hr1 : C₀ * EG / lam i ≤ C₀ * EG := by
    rw [div_le_iff₀ hlam0]
    nlinarith [mul_nonneg hC₀ hEG0, hlam1 i]
  have hr2 : C₀ * EG / lam i ≤ 1 := hr1.trans hE2
  have hy1 : l2n (fun a => vt a - Y a i) ≤ ρ := by
    have h := opn_mulVec hVY (Pi.single i 1)
    have e : (V - Y) *ᵥ (Pi.single i 1 : μ → ℝ) = fun a => vt a - Y a i := by
      funext a; simp [hvt]
    rw [e, l2n_single, mul_one] at h
    exact h
  have hstep := vec_step hGn v vt (fun a => Y a i) (lam i) EG (C₀ * EG / lam i) ρ hv1 hr2 hvt1
    hgt hy1 hlam0.le
  have hmain := opn_mulVec hWi (fun a => tensorEval G v * v a - lam i * Y a i)
  refine hmain.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hWi.1
  refine hstep.trans ?_
  -- numeric part
  set r := C₀ * EG / lam i with hr
  have hlr : lam i * r = C₀ * EG := by rw [hr]; field_simp
  have hΛ0 : 0 ≤ Λ := by linarith
  have hΔ0 : 0 ≤ EG + 7 * (Λ + EG) * r := by positivity
  have hΔ2 : EG + 7 * (Λ + EG) * r ≤ EG * (1 + 28 * Λ * C₀) := by
    have h2 : 7 * (Λ + EG) * r ≤ 28 * Λ * (C₀ * EG) := by
      have : Λ + EG ≤ 2 * Λ := by linarith
      calc 7 * (Λ + EG) * r ≤ 7 * (2 * Λ) * r := by
            apply mul_le_mul_of_nonneg_right _ hrr
            linarith
        _ ≤ 7 * (2 * Λ) * (C₀ * EG) := mul_le_mul_of_nonneg_left hr1 (by linarith)
        _ = 14 * Λ * (C₀ * EG) := by ring
        _ ≤ 28 * Λ * (C₀ * EG) := by nlinarith [mul_nonneg hC₀ hEG0,
                                       mul_nonneg hΛ0 (mul_nonneg hC₀ hEG0)]
    nlinarith
  set Δ := EG + 7 * (Λ + EG) * r with hΔdef
  have hr3 : r ≤ 1 := hr2
  calc (lam i + Δ) * r + Δ + lam i * ρ = lam i * r + Δ * r + Δ + lam i * ρ := by ring
    _ ≤ C₀ * EG + Δ + Δ + Λ * ρ := by
        rw [hlr]
        have h1 : Δ * r ≤ Δ := by nlinarith
        have h2 : lam i * ρ ≤ Λ * ρ := mul_le_mul_of_nonneg_right (hlamΛ i) hρ0
        linarith
    _ ≤ EG * (C₀ + 2 + 28 * Λ * C₀) + Λ * ρ := by nlinarith [mul_nonneg hC₀ hEG0]

end ColBound

end

/-! ### Marginals along a path of the tree -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Model

variable {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ} (M : TreeHMM V m n)

private lemma prod_mem_ite {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (f : ι → ℝ) :
    ∏ v ∈ S, f v = ∏ v, if v ∈ S then f v else 1 := by
  rw [← Finset.prod_filter]; simp

private lemma emit_marg (z : V → Fin m) (S : Finset V) (b : V → Fin n) :
    ∑ x : V → Fin n, M.emitWeight z x * ∏ v ∈ S, (if x v = b v then (1 : ℝ) else 0) =
      ∏ v ∈ S, M.O v (b v) (z v) := by
  have e : ∀ x : V → Fin n, M.emitWeight z x * ∏ v ∈ S, (if x v = b v then (1 : ℝ) else 0) =
      ∏ v, (M.O v (x v) (z v) * if v ∈ S then (if x v = b v then (1 : ℝ) else 0) else 1) := by
    intro x
    rw [Finset.prod_mul_distrib, ← prod_mem_ite S (fun v => if x v = b v then (1 : ℝ) else 0)]
    rfl
  rw [Finset.sum_congr rfl fun x _ => e x, ← Fintype.prod_sum fun (v : V) (a : Fin n) =>
    M.O v a (z v) * if v ∈ S then (if a = b v then (1 : ℝ) else 0) else 1,
    prod_mem_ite S (fun v => M.O v (b v) (z v))]
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases hv : v ∈ S
  · simp [hv]
  · simp [hv, M.sum_O]

private lemma emit_marg_zero (hn : 0 < n) (z : V → Fin m) : ∑ x : V → Fin n,
    M.emitWeight z x = 1 := by
  have := emit_marg M z ∅ (fun _ => ⟨0, by omega⟩)
  simpa using this

private lemma trans_row_sum (z : V → Fin m) : ∑ z', M.transWeight z z' = 1 := by
  have := sum_filter_prod_kernel M.depth (fun v a y => M.T v (z v) ((M.parent v).map y) a)
    (fun v y => M.sum_T _ _ _) univ
    (fun v _ w hvw a b y => by simp only [M.map_parent_update hvw]) z
  simpa [TreeHMM.transWeight] using this

private lemma init_sum (hm : 0 < m) : ∑ z, M.initWeight z = 1 := by
  have := sum_filter_prod_kernel M.depth (fun v a y => M.W v ((M.parent v).map y) a)
    (fun v y => M.sum_W _ _) univ
    (fun v _ w hvw a b y => by simp only [M.map_parent_update hvw]) (fun _ => ⟨0, hm⟩)
  simpa [TreeHMM.initWeight] using this

private lemma sum_four_swap {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (F : A → B → C → D → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ p : A × B × C × D, F p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ c, ∑ d, ∑ a, ∑ b, F a b c d =
      ∑ q : C × D × A × B, F q.2.2.1 q.2.2.2 q.1 q.2.1 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    ⟨fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1), fun q => (q.2.2.1, q.2.2.2, q.1, q.2.1),
     fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

/-- Expansion of `rootPairLaw`. -/
private lemma sum_rootPair (u : V) (f : Fin m → Fin m → ℝ) :
    ∑ z₁, ∑ z₂, M.initWeight z₁ * M.transWeight z₁ z₂ * f (z₂ u) (z₁ u) =
      ∑ i, ∑ k, M.rootPairLaw u i k * f i k := by
  have e : ∀ i k, M.rootPairLaw u i k * f i k = ∑ z₁, ∑ z₂, M.initWeight z₁ *
      M.transWeight z₁ z₂ * (((if z₂ u = i then (1 : ℝ) else 0) * (if z₁ u = k then 1 else 0)) *
        f i k) := by
    intro i k
    simp only [TreeHMM.rootPairLaw, Matrix.of_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => ?_
    ring
  simp only [e]
  rw [sum_four_swap]
  refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => ?_
  simp [ite_mul, mul_ite, Finset.sum_ite_eq]

private lemma moment_obsLaw_eq (g₁ g₂ g₃ : (V → Fin n) → ℝ) :
    moment M.obsLaw (fun x => g₁ x.1 * g₂ x.2.1 * g₃ x.2.2) =
      ∑ z₁, ∑ z₂, ∑ z₃, M.initWeight z₁ * M.transWeight z₁ z₂ * M.transWeight z₂ z₃ *
        ((∑ x, M.emitWeight z₁ x * g₁ x) * (∑ x, M.emitWeight z₂ x * g₂ x) *
          (∑ x, M.emitWeight z₃ x * g₃ x)) := by
  unfold moment TreeHMM.obsLaw
  conv_lhs => simp only [Fintype.sum_prod_type, Finset.sum_mul]
  have e : ∀ (x₁ x₂ x₃ : V → Fin n) (z₁ z₂ z₃ : V → Fin m),
      M.initWeight z₁ * M.transWeight z₁ z₂ * M.transWeight z₂ z₃ *
        (M.emitWeight z₁ x₁ * M.emitWeight z₂ x₂ * M.emitWeight z₃ x₃) * (g₁ x₁ * g₂ x₂ * g₃ x₃) =
      M.initWeight z₁ * M.transWeight z₁ z₂ * M.transWeight z₂ z₃ *
        ((M.emitWeight z₁ x₁ * g₁ x₁) * (M.emitWeight z₂ x₂ * g₂ x₂) *
          (M.emitWeight z₃ x₃ * g₃ x₃)) := by intros; ring
  conv_lhs => simp only [e]
  rw [sum_six]
  refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ =>
    Finset.sum_congr rfl fun z₃ _ => ?_
  rw [sum_mul_sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]

private lemma nodeMoment12_obsLaw (hn : 0 < n) (u : V) :
    nodeMoment12 M.obsLaw u = M.O u * (M.rootPairLaw u)ᵀ * (M.O u)ᵀ := by
  ext b b'
  have h1 : nodeMoment12 M.obsLaw u b b' = moment M.obsLaw (fun x =>
      (fun y : V → Fin n => if y u = b then (1 : ℝ) else 0) x.1 *
        (fun y : V → Fin n => if y u = b' then (1 : ℝ) else 0) x.2.1 *
          (fun _ : V → Fin n => (1 : ℝ)) x.2.2) := by
    simp [nodeMoment12]
  rw [h1, moment_obsLaw_eq M (fun y : V → Fin n => if y u = b then (1 : ℝ) else 0)
    (fun y : V → Fin n => if y u = b' then (1 : ℝ) else 0) (fun _ : V → Fin n => (1 : ℝ))]
  have hA : ∀ (z : V → Fin m) (c : Fin n), ∑ x, M.emitWeight z x * (fun y : V → Fin n =>
      if y u = c then (1 : ℝ) else 0) x = M.O u c (z u) := by
    intro z c
    have := emit_marg M z {u} (fun _ => c)
    simpa using this
  have hB : ∀ z : V → Fin m, ∑ x, M.emitWeight z x * (fun _ : V → Fin n => (1 : ℝ)) x = 1 := by
    intro z; simpa using emit_marg_zero M hn z
  simp only [hA, emit_marg_zero M hn, mul_one]
  have hC : ∀ z₁ z₂ : V → Fin m, ∑ z₃, M.initWeight z₁ * M.transWeight z₁ z₂ *
      M.transWeight z₂ z₃ * (M.O u b (z₁ u) * M.O u b' (z₂ u)) =
      M.initWeight z₁ * M.transWeight z₁ z₂ * (M.O u b (z₁ u) * M.O u b' (z₂ u)) := by
    intro z₁ z₂
    have := trans_row_sum M z₂
    calc _ = M.initWeight z₁ * M.transWeight z₁ z₂ * (M.O u b (z₁ u) * M.O u b' (z₂ u)) *
          ∑ z₃, M.transWeight z₂ z₃ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z₃ _ => by ring
      _ = _ := by rw [this, mul_one]
  simp only [hC]
  have hD := sum_rootPair M u (fun i k => M.O u b' i * M.O u b k)
  have hR : (M.O u * (M.rootPairLaw u)ᵀ * (M.O u)ᵀ) b b' =
      ∑ i, ∑ k, M.rootPairLaw u i k * (M.O u b' i * M.O u b k) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hR, ← hD]
  refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => ?_
  ring

private lemma sum_initLaw (r : V) (f : Fin m → ℝ) :
    ∑ z, M.initWeight z * f (z r) = ∑ i, M.initLaw r i * f i := by
  simp only [TreeHMM.initLaw, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [mul_ite, ite_mul, Finset.sum_ite_eq]

private lemma sum_three_swap {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (F : A → B → C →
    ℝ) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c := by
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private lemma sum_five_swap {A B C D E : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype E] (F : A → B → C → D → E → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e = ∑ d, ∑ e, ∑ a, ∑ b, ∑ c, F a b c d e := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e =
      ∑ p : A × B × C × D × E, F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ d, ∑ e, ∑ a, ∑ b, ∑ c, F a b c d e =
      ∑ q : D × E × A × B × C, F q.2.2.1 q.2.2.2.1 q.2.2.2.2 q.1 q.2.1 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    ⟨fun p => (p.2.2.2.1, p.2.2.2.2, p.1, p.2.1, p.2.2.1),
     fun q => (q.2.2.1, q.2.2.2.1, q.2.2.2.2, q.1, q.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
    fun _ => rfl

private lemma sum_initPair (u w : V) (f : Fin m → Fin m → ℝ) :
    ∑ z, M.initWeight z * f (z u) (z w) = ∑ i, ∑ j, M.initPairLaw u w i j * f i j := by
  have e : ∀ i j, M.initPairLaw u w i j * f i j = ∑ z, M.initWeight z *
      (((if z u = i then (1 : ℝ) else 0) * (if z w = j then 1 else 0)) * f i j) := by
    intro i j
    simp only [TreeHMM.initPairLaw, Matrix.of_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by ring
  simp only [e]
  rw [sum_three_swap]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [ite_mul, mul_ite, Finset.sum_ite_eq]

private lemma sum_transTriple (u w : V) (f : Fin m → Fin m → Fin m → ℝ) :
    ∑ z₁, ∑ z₂, M.initWeight z₁ * M.transWeight z₁ z₂ * f (z₂ u) (z₂ w) (z₁ u) =
      ∑ i, ∑ j, ∑ k, M.transTripleLaw u w i j k * f i j k := by
  have e : ∀ i j k, M.transTripleLaw u w i j k * f i j k = ∑ z₁, ∑ z₂, M.initWeight z₁ *
      M.transWeight z₁ z₂ * (((if z₂ u = i then (1 : ℝ) else 0) * (if z₂ w = j then 1 else 0) *
        (if z₁ u = k then 1 else 0)) * f i j k) := by
    intro i j k
    simp only [TreeHMM.transTripleLaw, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => by ring
  simp only [e]
  rw [sum_five_swap]
  refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => ?_
  simp [ite_mul, mul_ite, Finset.sum_ite_eq]

private lemma emit_marg_pair {u w : V} (huw : u ≠ w) (z : V → Fin m) (b b' : Fin n) :
    ∑ x : V → Fin n, M.emitWeight z x *
      ((if x u = b then (1 : ℝ) else 0) * (if x w = b' then (1 : ℝ) else 0)) =
      M.O u b (z u) * M.O w b' (z w) := by
  have := emit_marg M z {u, w} (fun v => if v = u then b else b')
  simp only [Finset.prod_pair huw] at this
  simpa [huw.symm] using this

private lemma rootInit_pop (hn : 0 < n) (_hm : 0 < m) (r : V) :
    (fun b => moment M.obsLaw fun x : ObsTriple V n => if x.1 r = b then (1 : ℝ) else 0) =
      M.O r *ᵥ M.initLaw r := by
  funext b
  have h1 : (moment M.obsLaw fun x : ObsTriple V n => if x.1 r = b then (1 : ℝ) else 0) =
      moment M.obsLaw (fun x => (fun y : V → Fin n => if y r = b then (1 : ℝ) else 0) x.1 *
        (fun _ : V → Fin n => (1 : ℝ)) x.2.1 * (fun _ : V → Fin n => (1 : ℝ)) x.2.2) := by
    simp [moment]
  rw [h1, moment_obsLaw_eq M (fun y : V → Fin n => if y r = b then (1 : ℝ) else 0)
    (fun _ : V → Fin n => (1 : ℝ)) (fun _ : V → Fin n => (1 : ℝ))]
  have hA : ∀ z : V → Fin m, ∑ x, M.emitWeight z x * (fun y : V → Fin n =>
      if y r = b then (1 : ℝ) else 0) x = M.O r b (z r) := by
    intro z
    have := emit_marg M z {r} (fun _ => b)
    simpa using this
  simp only [hA, emit_marg_zero M hn, mul_one]
  have hC : ∀ z₁ z₂ : V → Fin m, ∑ z₃, M.initWeight z₁ * M.transWeight z₁ z₂ *
      M.transWeight z₂ z₃ * M.O r b (z₁ r) = M.initWeight z₁ * M.transWeight z₁ z₂ *
        M.O r b (z₁ r) := by
    intro z₁ z₂
    calc _ = M.initWeight z₁ * M.transWeight z₁ z₂ * M.O r b (z₁ r) *
          ∑ z₃, M.transWeight z₂ z₃ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z₃ _ => by ring
      _ = _ := by rw [trans_row_sum M z₂, mul_one]
  simp only [hC]
  have hD : ∀ z₁ : V → Fin m, ∑ z₂, M.initWeight z₁ * M.transWeight z₁ z₂ * M.O r b (z₁ r) =
      M.initWeight z₁ * M.O r b (z₁ r) := by
    intro z₁
    calc _ = M.initWeight z₁ * M.O r b (z₁ r) * ∑ z₂, M.transWeight z₁ z₂ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z₂ _ => by ring
      _ = _ := by rw [trans_row_sum M z₁, mul_one]
  simp only [hD]
  have := sum_initLaw M r (fun i => M.O r b i)
  rw [this]
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma initPair_pop (hn : 0 < n) {u w : V} (huw : u ≠ w) :
    (Matrix.of fun b b' : Fin n => moment M.obsLaw fun x : ObsTriple V n =>
      (if x.1 u = b then (1 : ℝ) else 0) * (if x.1 w = b' then (1 : ℝ) else 0)) =
      M.O u * M.initPairLaw u w * (M.O w)ᵀ := by
  ext b b'
  have h1 : (moment M.obsLaw fun x : ObsTriple V n =>
      (if x.1 u = b then (1 : ℝ) else 0) * (if x.1 w = b' then (1 : ℝ) else 0)) =
      moment M.obsLaw (fun x => (fun y : V → Fin n => (if y u = b then (1 : ℝ) else 0) *
        (if y w = b' then (1 : ℝ) else 0)) x.1 * (fun _ : V → Fin n => (1 : ℝ)) x.2.1 *
          (fun _ : V → Fin n => (1 : ℝ)) x.2.2) := by
    simp [moment]
  simp only [Matrix.of_apply]
  rw [h1, moment_obsLaw_eq M (fun y : V → Fin n => (if y u = b then (1 : ℝ) else 0) *
        (if y w = b' then (1 : ℝ) else 0)) (fun _ : V → Fin n => (1 : ℝ))
        (fun _ : V → Fin n => (1 : ℝ))]
  simp only [emit_marg_pair M huw, emit_marg_zero M hn, mul_one]
  have hC : ∀ z₁ : V → Fin m, ∑ z₂, ∑ z₃, M.initWeight z₁ * M.transWeight z₁ z₂ *
      M.transWeight z₂ z₃ * (M.O u b (z₁ u) * M.O w b' (z₁ w)) =
      M.initWeight z₁ * (M.O u b (z₁ u) * M.O w b' (z₁ w)) := by
    intro z₁
    calc _ = ∑ z₂, M.initWeight z₁ * (M.O u b (z₁ u) * M.O w b' (z₁ w)) * M.transWeight z₁ z₂ *
          ∑ z₃, M.transWeight z₂ z₃ := by
          refine Finset.sum_congr rfl fun z₂ _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z₃ _ => by ring
      _ = ∑ z₂, M.initWeight z₁ * (M.O u b (z₁ u) * M.O w b' (z₁ w)) * M.transWeight z₁ z₂ := by
          simp only [trans_row_sum M, mul_one]
      _ = _ := by
          rw [← Finset.mul_sum, trans_row_sum M z₁, mul_one]
  simp only [hC]
  have hD := sum_initPair M u w (fun i j => M.O u b i * M.O w b' j)
  have hR : (M.O u * M.initPairLaw u w * (M.O w)ᵀ) b b' =
      ∑ i, ∑ j, M.initPairLaw u w i j * (M.O u b i * M.O w b' j) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hR, ← hD]

private lemma transTriple_pop (hn : 0 < n) {u w : V} (huw : u ≠ w) :
    (fun (b b' a : Fin n) => moment M.obsLaw fun x : ObsTriple V n =>
      (if x.2.1 u = b then (1 : ℝ) else 0) * (if x.2.1 w = b' then (1 : ℝ) else 0) *
        (if x.1 u = a then (1 : ℝ) else 0)) =
      tensorApply (M.transTripleLaw u w) (M.O u)ᵀ (M.O w)ᵀ (M.O u)ᵀ := by
  funext b b' a
  have h1 : (moment M.obsLaw fun x : ObsTriple V n =>
      (if x.2.1 u = b then (1 : ℝ) else 0) * (if x.2.1 w = b' then (1 : ℝ) else 0) *
        (if x.1 u = a then (1 : ℝ) else 0)) =
      moment M.obsLaw (fun x => (fun y : V → Fin n => if y u = a then (1 : ℝ) else 0) x.1 *
        (fun y : V → Fin n => (if y u = b then (1 : ℝ) else 0) *
          (if y w = b' then (1 : ℝ) else 0)) x.2.1 * (fun _ : V → Fin n => (1 : ℝ)) x.2.2) := by
    unfold moment
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [h1, moment_obsLaw_eq M (fun y : V → Fin n => if y u = a then (1 : ℝ) else 0)
    (fun y : V → Fin n => (if y u = b then (1 : ℝ) else 0) * (if y w = b' then (1 : ℝ) else 0))
    (fun _ : V → Fin n => (1 : ℝ))]
  have hA : ∀ z : V → Fin m, ∑ x, M.emitWeight z x * (fun y : V → Fin n =>
      if y u = a then (1 : ℝ) else 0) x = M.O u a (z u) := by
    intro z
    have := emit_marg M z {u} (fun _ => a)
    simpa using this
  simp only [hA, emit_marg_pair M huw, emit_marg_zero M hn, mul_one]
  have hC : ∀ z₁ z₂ : V → Fin m, ∑ z₃, M.initWeight z₁ * M.transWeight z₁ z₂ *
      M.transWeight z₂ z₃ * (M.O u a (z₁ u) * (M.O u b (z₂ u) * M.O w b' (z₂ w))) =
      M.initWeight z₁ * M.transWeight z₁ z₂ *
        (M.O u a (z₁ u) * (M.O u b (z₂ u) * M.O w b' (z₂ w))) := by
    intro z₁ z₂
    calc _ = M.initWeight z₁ * M.transWeight z₁ z₂ *
          (M.O u a (z₁ u) * (M.O u b (z₂ u) * M.O w b' (z₂ w))) * ∑ z₃, M.transWeight z₂ z₃ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z₃ _ => by ring
      _ = _ := by rw [trans_row_sum M z₂, mul_one]
  simp only [hC]
  have hD := sum_transTriple M u w (fun i j k => M.O u b i * M.O w b' j * M.O u a k)
  have hR : tensorApply (M.transTripleLaw u w) (M.O u)ᵀ (M.O w)ᵀ (M.O u)ᵀ b b' a =
      ∑ i, ∑ j, ∑ k, M.transTripleLaw u w i j k * (M.O u b i * M.O w b' j * M.O u a k) := by
    simp only [tensorApply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  rw [hR, ← hD]
  refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => ?_
  ring

end Model

end

/-! ### Node state laws and the symmetrized populations -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Model2

variable {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ} (M : TreeHMM V m n)

private lemma nodeStateLaw_eq (u : V) (i : Fin m) :
    M.nodeStateLaw u i = ∑ z₁, ∑ z₂, M.initWeight z₁ * M.transWeight z₁ z₂ *
      (if z₂ u = i then (1 : ℝ) else 0) := by
  set φ : (M.path u → Fin m) → ℝ := fun h => if h ⟨u, M.mem_path_self u⟩ = i then 1 else 0 with hφ
  have e1 : ∀ z₁ z₂ : V → Fin m, M.initWeight z₁ * M.transWeight z₁ z₂ *
      (if z₂ u = i then (1 : ℝ) else 0) =
      M.initWeight z₁ * (M.transWeight z₁ z₂ * φ (Finset.restrict (M.path u) z₂)) := by
    intro z₁ z₂
    simp only [hφ, Finset.restrict]
    rw [mul_assoc]
    rfl
  simp only [e1, ← Finset.mul_sum]
  simp only [M.sum_transWeight_mul u _ φ]
  rw [M.sum_initWeight_mul u (fun h => (M.pathTrans (M.path u) *ᵥ φ) h)]
  simp only [TreeHMM.nodeStateLaw, TreeHMM.pathStateLaw, Matrix.mulVec, dotProduct]
  rw [Finset.sum_filter]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hh : h ⟨u, M.mem_path_self u⟩ = i
  · simp only [hh, ite_true, hφ]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  · simp only [hh, ite_false, hφ]
    simp

private lemma sum_nodeStateLaw (hm : 0 < m) (u : V) : ∑ i, M.nodeStateLaw u i = 1 := by
  simp only [nodeStateLaw_eq M u]
  rw [Finset.sum_comm]
  have : ∀ z₁ : V → Fin m, ∑ i, ∑ z₂, M.initWeight z₁ * M.transWeight z₁ z₂ *
      (if z₂ u = i then (1 : ℝ) else 0) = M.initWeight z₁ := by
    intro z₁
    rw [Finset.sum_comm]
    calc _ = ∑ z₂, M.initWeight z₁ * M.transWeight z₁ z₂ := by
          refine Finset.sum_congr rfl fun z₂ _ => ?_
          simp [mul_ite, Finset.sum_ite_eq]
      _ = M.initWeight z₁ := by
          rw [← Finset.mul_sum, trans_row_sum M z₁, mul_one]
  simp only [this]
  exact init_sum M hm

private lemma nodeStateLaw_le_one (hm : 0 < m) (u : V) {πmin : ℝ} (hπmin : 0 < πmin)
    (hπ : ∀ i, πmin ≤ M.nodeStateLaw u i) (i : Fin m) : M.nodeStateLaw u i ≤ 1 := by
  rw [← sum_nodeStateLaw M hm u]
  exact Finset.single_le_sum (f := fun i => M.nodeStateLaw u i)
    (fun j _ => hπmin.le.trans (hπ j)) (Finset.mem_univ i)

omit [DecidableEq V] in
private lemma nodeEmitPath_left' (u : V) (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (h : M.path u → Fin m) :
    (X * M.nodeEmitPath u) i h = (X * M.O u) i (h ⟨u, M.mem_path_self u⟩) := by
  simp only [Matrix.mul_apply, TreeHMM.nodeEmitPath, Matrix.of_apply]

private lemma sum_node_fiber' (u : V) (F : Fin m → ℝ) :
    ∑ h : M.path u → Fin m, F (h ⟨u, M.mem_path_self u⟩) * M.pathStateLaw u h =
      ∑ s, F s * M.nodeStateLaw u s := by
  rw [← Finset.sum_fiberwise univ (fun h : M.path u → Fin m => h ⟨u, M.mem_path_self u⟩)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [TreeHMM.nodeStateLaw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [(mem_filter.mp hh).2]

private theorem symPair_pop (u : V) (U : V → Matrix (Fin n) (Fin m) ℝ)
    (hA : IsUnit ((finsetKron (M.path u) U)ᵀ * M.forwardMatrix u).det)
    (hC : IsUnit ((finsetKron (M.path u) U)ᵀ * M.backwardMatrix u).det) :
    symmetrizedPair (U u) (finsetKron (M.path u) U)
        (symmetrizer1 (U u) (finsetKron (M.path u) U) (moment23 M.obsLaw u (M.path u))
          (pathMoment13 M.obsLaw (M.path u))) (moment12 M.obsLaw (M.path u) u) =
      (U u)ᵀ * M.O u * diagonal (M.nodeStateLaw u) * ((U u)ᵀ * M.O u)ᵀ := by
  rw [M.moment23_obsLaw, M.pathMoment13_obsLaw, M.moment12_obsLaw,
    symmetrizedPair_eq _ _ _ _ _ _ hA hC]
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply, nodeEmitPath_left']
  have e : ∀ h : M.path u → Fin m,
      ((U u)ᵀ * M.O u) i (h ⟨u, M.mem_path_self u⟩) * M.pathStateLaw u h *
        ((U u)ᵀ * M.O u) j (h ⟨u, M.mem_path_self u⟩) =
      (fun s => ((U u)ᵀ * M.O u) i s * ((U u)ᵀ * M.O u) j s) (h ⟨u, M.mem_path_self u⟩) *
        M.pathStateLaw u h := fun h => by
    beta_reduce
    ring
  rw [Finset.sum_congr rfl fun h _ => e h]
  refine (sum_node_fiber' M u fun s => ((U u)ᵀ * M.O u) i s * ((U u)ᵀ * M.O u) j s).trans ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

private theorem symTriple_pop (u : V) (U : V → Matrix (Fin n) (Fin m) ℝ)
    (hA : IsUnit ((finsetKron (M.path u) U)ᵀ * M.forwardMatrix u).det)
    (hC : IsUnit ((finsetKron (M.path u) U)ᵀ * M.backwardMatrix u).det) :
    symmetrizedTriple (U u) (finsetKron (M.path u) U)
        (symmetrizer1 (U u) (finsetKron (M.path u) U) (moment23 M.obsLaw u (M.path u))
          (pathMoment13 M.obsLaw (M.path u)))
        (symmetrizer3 (U u) (finsetKron (M.path u) U) (moment21 M.obsLaw u (M.path u))
          (pathMoment13 M.obsLaw (M.path u))ᵀ)
        (moment123 M.obsLaw (M.path u) u) =
      tripleProduct ((U u)ᵀ * M.O u * diagonal (M.nodeStateLaw u)) ((U u)ᵀ * M.O u)
        ((U u)ᵀ * M.O u) := by
  rw [M.moment23_obsLaw, M.moment21_obsLaw, M.pathMoment13_obsLaw, M.moment123_obsLaw,
    transpose_mul, transpose_transpose, symmetrizedTriple_eq _ _ _ _ _ _ hA hC]
  funext a b c
  simp only [tripleProduct, mul_diagonal, nodeEmitPath_left']
  have e : ∀ h : M.path u → Fin m,
      ((U u)ᵀ * M.O u) a (h ⟨u, M.mem_path_self u⟩) * M.pathStateLaw u h *
        ((U u)ᵀ * M.O u) b (h ⟨u, M.mem_path_self u⟩) *
          ((U u)ᵀ * M.O u) c (h ⟨u, M.mem_path_self u⟩) =
      (fun s => ((U u)ᵀ * M.O u) a s * ((U u)ᵀ * M.O u) b s * ((U u)ᵀ * M.O u) c s)
        (h ⟨u, M.mem_path_self u⟩) * M.pathStateLaw u h := fun h => by
    beta_reduce
    ring
  rw [Finset.sum_congr rfl fun h _ => e h]
  refine (sum_node_fiber' M u fun s => ((U u)ᵀ * M.O u) a s * ((U u)ᵀ * M.O u) b s *
    ((U u)ᵀ * M.O u) c s).trans ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

end Model2

end

/-! ### Orthogonality and singular values along a path -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section PathLow

variable {V : Type*} [Fintype V] [DecidableEq V] {n m : ℕ}

omit [Fintype V] in
private lemma finsetKron_orth (H : Finset V) (U : V → Matrix (Fin n) (Fin m) ℝ)
    (hU : ∀ v, (U v)ᵀ * U v = 1) : (finsetKron H U)ᵀ * finsetKron H U = 1 := by
  rw [finsetKron_transpose, finsetKron_mul_finsetKron]
  simp only [hU]
  exact finsetKron_one H

omit [Fintype V] in
private lemma path_lowB (H : Finset V) (Û Q : V → Matrix (Fin n) (Fin m) ℝ)
    (_hU : ∀ v, (Û v)ᵀ * Û v = 1) {s σ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hΓ : ∀ v, LowB ((Û v)ᵀ * Q v) (1 - s ^ 2)) (hHs : (H.card : ℝ) * s ^ 2 ≤ 1 / 2)
    {K : Matrix (H → Fin m) (H → Fin m) ℝ} (hσ : 0 < σ) (hK : LowB K σ)
    {P : Matrix (H → Fin n) (H → Fin n) ℝ} (hP : P = finsetKron H Q * K * (finsetKron H Q)ᵀ) :
    LowB ((finsetKron H Û)ᵀ * P * finsetKron H Û) (σ / 4) := by
  have hΓH : LowB (finsetKron H fun v => (Û v)ᵀ * Q v) (1 / 2) := by
    have h1 := lowB_kr (J := ↥H) (X := fun v : H => (Û v)ᵀ * Q v) (c := fun _ => 1 - s ^ 2)
      (fun v => hΓ v)
    have e : (∏ _j : ↥H, (1 - s ^ 2)) = (1 - s ^ 2) ^ H.card := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [e] at h1
    have h2 : 1 / 2 ≤ (1 - s ^ 2) ^ H.card := by
      have := one_add_mul_le_pow (a := -(s ^ 2)) (by nlinarith) H.card
      have e2 : (1 + -(s ^ 2)) = 1 - s ^ 2 := by ring
      rw [e2] at this
      nlinarith
    exact lowB_mono h1 (by norm_num) h2
  have e : (finsetKron H Û)ᵀ * P * finsetKron H Û =
      finsetKron H (fun v => (Û v)ᵀ * Q v) * K * (finsetKron H (fun v => (Û v)ᵀ * Q v))ᵀ := by
    have h1 : finsetKron H (fun v => (Û v)ᵀ * Q v) = (finsetKron H Û)ᵀ * finsetKron H Q := by
      rw [finsetKron_transpose, finsetKron_mul_finsetKron]
    rw [h1, hP, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  rw [e]
  have h3 := lowB_transpose hΓH (by norm_num)
  have := lowB_mul (lowB_mul hΓH hK) h3
  refine lowB_mono this (by positivity) (le_of_eq ?_)
  ring

end PathLow

end

/-! ### Singular values from the model assumptions -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section NodeData

variable {n m : ℕ}

private lemma lowB_of_singular {A : Matrix (Fin n) (Fin m) ℝ} {s : ℝ} (hs : 0 ≤ s)
    (h : IsSingularLowerBound A m s) : LowB A s := by
  obtain ⟨E, hE, hlow⟩ := h
  have hEE : E * Eᵀ = 1 := mul_eq_one_comm.1 hE
  refine ⟨hs, fun y => ?_⟩
  have h1 := hlow (Eᵀ *ᵥ y)
  have e1 : E *ᵥ (Eᵀ *ᵥ y) = y := by rw [Matrix.mulVec_mulVec, hEE, Matrix.one_mulVec]
  rw [e1, sqrt_dot_eq, sqrt_dot_eq] at h1
  have hEt : Eᵀᵀ * Eᵀ = 1 := by rw [Matrix.transpose_transpose]; exact hEE
  rw [l2n_orth hEt y] at h1
  exact h1

private lemma node_data {σ₁ σ₂ ε₀ : ℝ} (O : Matrix (Fin n) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Ph : Matrix (Fin n) (Fin n) ℝ) (Û : Matrix (Fin n) (Fin m) ℝ) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hO : IsSingularLowerBound O m σ₁) (hP : IsSingularLowerBound (O * R * Oᵀ) m σ₂)
    (hdev : IsOpNormLE (Ph - O * R * Oᵀ) ε₀) (hU : IsTopLeftSingular Ph Û)
    (hs : 2 * ε₀ / σ₂ ≤ 1) :
    ∃ (Q : Matrix (Fin n) (Fin m) ℝ) (Z : Matrix (Fin m) (Fin m) ℝ),
      Qᵀ * Q = 1 ∧ O = Q * Z ∧ (∀ x, l2n (Z *ᵥ x) = l2n (O *ᵥ x)) ∧ LowB Z σ₁ ∧
      IsOpNormLE ((1 - Û * Ûᵀ) * Q) (2 * ε₀ / σ₂) ∧
      LowB (Ûᵀ * Q) (1 - (2 * ε₀ / σ₂) ^ 2) ∧
      ∃ K : Matrix (Fin m) (Fin m) ℝ, O * R * Oᵀ = Q * K * Qᵀ ∧ LowB K σ₂ := by
  have hOl : LowB O σ₁ := lowB_of_singular hσ₁.le hO
  obtain ⟨Q, Z, hQ, hOQ, hZ⟩ := exists_orth_factor O hσ₁ hOl
  have hZl : LowB Z σ₁ := ⟨hσ₁.le, fun x => by rw [hZ]; exact hOl.2 x⟩
  have hPK : O * R * Oᵀ = Q * (Z * R * Zᵀ) * Qᵀ := by
    conv_lhs => rw [hOQ]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hKl : LowB (Z * R * Zᵀ) σ₂ :=
    lowB_K_of_singular (by simp) hσ₂ hPK hQ hP
  have hKt : LowB (Z * R * Zᵀ)ᵀ σ₂ := lowB_transpose hKl hσ₂
  have hres := resid_bound hPK hQ hdev hU hσ₂ hKt
  refine ⟨Q, Z, hQ, hOQ, hZ, hZl, hres, gamma_lowB hU.1 hQ hres hs, Z * R * Zᵀ, hPK, hKl⟩

end NodeData

end

/-! ### Moments as averages of features -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section ProbMoments

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

private lemma sumsq_le_one_of_prob {ι : Type*} [Fintype ι] (q : ι → ℝ) (h0 : ∀ i, 0 ≤ q i)
    (h1 : ∑ i, q i = 1) : ∑ i, q i ^ 2 ≤ 1 := by
  calc ∑ i, q i ^ 2 ≤ ∑ i, q i * 1 := Finset.sum_le_sum fun i _ => by
        have : q i ≤ 1 := by
          rw [← h1]
          exact Finset.single_le_sum (f := q) (fun j _ => h0 j) (Finset.mem_univ i)
        nlinarith [h0 i]
    _ = 1 := by simp [h1]

variable {Y : Type*} [Fintype Y]

private lemma pphi_eq_moment2 {A B : Type*} [DecidableEq A] [DecidableEq B]
    (p : Y → ℝ) (f : Y → A) (g : Y → B) (a : A) (b : B) :
    pphi p (fun x => (f x, g x)) (a, b) =
      ∑ x, p x * ((if f x = a then (1 : ℝ) else 0) * (if g x = b then (1 : ℝ) else 0)) := by
  unfold pphi
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h1 : f x = a <;> by_cases h2 : g x = b <;> simp [h1, h2, Prod.ext_iff]

private lemma pphi_eq_moment3 {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (p : Y → ℝ) (f : Y → A) (g : Y → B) (h : Y → C)
    (a : A) (b : B) (c : C) :
    pphi p (fun x => (f x, g x, h x)) (a, b, c) =
      ∑ x, p x * ((if f x = a then (1 : ℝ) else 0) * (if g x = b then (1 : ℝ) else 0) *
        (if h x = c then (1 : ℝ) else 0)) := by
  unfold pphi
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h1 : f x = a <;> by_cases h2 : g x = b <;> by_cases h3 : h x = c <;>
    simp [h1, h2, h3, Prod.ext_iff]

private lemma opn_of_pphi {A B : Type*} [Fintype A] [Fintype B]
    (E : Matrix A B ℝ) (v : A × B → ℝ) (hE : ∀ a b, E a b = v (a, b)) :
    IsOpNormLE E (l2n v) := by
  classical
  refine opn_of_frob (l2n_nonneg _) ?_
  rw [l2n_sq, Fintype.sum_prod_type]
  exact le_of_eq (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hE])

private lemma tn_of_pphi {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (T : A → B → C → ℝ) (v : A × B × C → ℝ)
    (hT : ∀ a b c, T a b c = v (a, b, c)) : IsTensorOpNormLE T (l2n v) := by
  classical
  refine tn_of_frob (l2n_nonneg _) ?_
  rw [l2n_sq, Fintype.sum_prod_type]
  refine le_of_eq (Finset.sum_congr rfl fun a _ => ?_)
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by rw [hT]

private lemma l2n_pphi_le_one {Z : Type*} [Fintype Z] [DecidableEq Z] (p : Y → ℝ) (hp0 : ∀ x,
    0 ≤ p x)
    (hp1 : ∑ x, p x = 1) (φ : Y → Z) : l2n (pphi p φ) ≤ 1 := by
  have h := sumsq_le_one_of_prob (pphi p φ) (pphi_nonneg p hp0 φ) (by rw [sum_pphi, hp1])
  unfold l2n
  calc √(∑ z, pphi p φ z ^ 2) ≤ √1 := Real.sqrt_le_sqrt h
    _ = 1 := Real.sqrt_one

private lemma dev_opn {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (φ : Y → A × B) (p q : Y → ℝ) (Mp Mq : Matrix A B ℝ)
    (hp : ∀ a b, Mp a b = pphi p φ (a, b)) (hq : ∀ a b, Mq a b = pphi q φ (a, b)) :
    IsOpNormLE (Mp - Mq) (l2n (fun z => pphi p φ z - pphi q φ z)) :=
  opn_of_pphi _ (fun z => pphi p φ z - pphi q φ z) fun a b => by
    simp only [Matrix.sub_apply, hp, hq]

private lemma dev_tn {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A]
    [DecidableEq B]
    [DecidableEq C] (φ : Y → A × B × C) (p q : Y → ℝ) (Tp Tq : A → B → C → ℝ)
    (hp : ∀ a b c, Tp a b c = pphi p φ (a, b, c)) (hq : ∀ a b c, Tq a b c = pphi q φ (a, b, c)) :
    IsTensorOpNormLE (fun a b c => Tp a b c - Tq a b c)
      (l2n (fun z => pphi p φ z - pphi q φ z)) :=
  tn_of_pphi _ (fun z => pphi p φ z - pphi q φ z) fun a b c => by
    simp only [hp, hq]

private lemma bound_opn {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (φ : Y → A × B) (p : Y → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (Mp : Matrix A B ℝ)
    (hp : ∀ a b, Mp a b = pphi p φ (a, b)) : IsOpNormLE Mp 1 :=
  opn_mono (opn_of_pphi Mp (pphi p φ) hp) (l2n_pphi_le_one p hp0 hp1 φ)

private lemma bound_tn {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A]
    [DecidableEq B] [DecidableEq C] (φ : Y → A × B × C) (p : Y → ℝ) (hp0 : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) (Tp : A → B → C → ℝ) (hp : ∀ a b c, Tp a b c = pphi p φ (a, b, c)) :
    IsTensorOpNormLE Tp 1 :=
  tn_mono (tn_of_pphi Tp (pphi p φ) hp) (l2n_pphi_le_one p hp0 hp1 φ)

end ProbMoments

end

/-! ### Features of the moments -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Phis

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- Features of an observation triple. -/
private def phiNode (v : V) : ObsTriple V n → Fin n × Fin n := fun x => (x.1 v, x.2.1 v)
private def phiP13 (H : Finset V) : ObsTriple V n → (H → Fin n) × (H → Fin n) :=
  fun x => (Finset.restrict H x.1, Finset.restrict H x.2.2)
private def phi23 (u : V) (H : Finset V) : ObsTriple V n → Fin n × (H → Fin n) :=
  fun x => (x.2.1 u, Finset.restrict H x.2.2)
private def phi21 (u : V) (H : Finset V) : ObsTriple V n → Fin n × (H → Fin n) :=
  fun x => (x.2.1 u, Finset.restrict H x.1)
private def phi12 (H : Finset V) (u : V) : ObsTriple V n → (H → Fin n) × Fin n :=
  fun x => (Finset.restrict H x.1, x.2.1 u)
private def phi123 (H : Finset V) (u : V) : ObsTriple V n → (H → Fin n) × Fin n × (H → Fin n) :=
  fun x => (Finset.restrict H x.1, x.2.1 u, Finset.restrict H x.2.2)
private def phiInitPair (u w : V) : ObsTriple V n → Fin n × Fin n := fun x => (x.1 u, x.1 w)
private def phiTrans (u w : V) : ObsTriple V n → Fin n × Fin n × Fin n :=
  fun x => (x.2.1 u, x.2.1 w, x.1 u)
private def phiRoot (r : V) : ObsTriple V n → Fin n := fun x => x.1 r

private lemma nodeMoment12_pphi (p : ObsTriple V n → ℝ) (v : V) (b b' : Fin n) :
    nodeMoment12 p v b b' = pphi p (phiNode v) (b, b') :=
  (pphi_eq_moment2 p (fun x => x.1 v) (fun x => x.2.1 v) b b').symm

private lemma pathMoment13_pphi (p : ObsTriple V n → ℝ) (H : Finset V) (a c : H → Fin n) :
    pathMoment13 p H a c = pphi p (phiP13 H) (a, c) :=
  (pphi_eq_moment2 p (fun x => Finset.restrict H x.1) (fun x => Finset.restrict H x.2.2) a c).symm

private lemma moment23_pphi (p : ObsTriple V n → ℝ) (u : V) (H : Finset V) (b : Fin n) (c : H →
    Fin n) :
    moment23 p u H b c = pphi p (phi23 u H) (b, c) :=
  (pphi_eq_moment2 p (fun x => x.2.1 u) (fun x => Finset.restrict H x.2.2) b c).symm

private lemma moment21_pphi (p : ObsTriple V n → ℝ) (u : V) (H : Finset V) (b : Fin n) (a : H →
    Fin n) :
    moment21 p u H b a = pphi p (phi21 u H) (b, a) :=
  (pphi_eq_moment2 p (fun x => x.2.1 u) (fun x => Finset.restrict H x.1) b a).symm

private lemma moment12_pphi (p : ObsTriple V n → ℝ) (H : Finset V) (u : V) (a : H →
    Fin n) (b : Fin n) :
    moment12 p H u a b = pphi p (phi12 H u) (a, b) :=
  (pphi_eq_moment2 p (fun x => Finset.restrict H x.1) (fun x => x.2.1 u) a b).symm

private lemma moment123_pphi (p : ObsTriple V n → ℝ) (H : Finset V) (u : V) (a : H →
    Fin n) (b : Fin n)
    (c : H → Fin n) : moment123 p H u a b c = pphi p (phi123 H u) (a, b, c) :=
  (pphi_eq_moment3 p (fun x => Finset.restrict H x.1) (fun x => x.2.1 u)
    (fun x => Finset.restrict H x.2.2) a b c).symm

private lemma initPair_pphi (p : ObsTriple V n → ℝ) (u w : V) (b b' : Fin n) :
    (Matrix.of fun b b' : Fin n => moment p fun x : ObsTriple V n =>
      (if x.1 u = b then (1 : ℝ) else 0) * (if x.1 w = b' then (1 : ℝ) else 0)) b b' =
      pphi p (phiInitPair u w) (b, b') :=
  (pphi_eq_moment2 p (fun x => x.1 u) (fun x => x.1 w) b b').symm

private lemma trans_pphi (p : ObsTriple V n → ℝ) (u w : V) (b b' a : Fin n) :
    moment p (fun x : ObsTriple V n => (if x.2.1 u = b then (1 : ℝ) else 0) *
      (if x.2.1 w = b' then (1 : ℝ) else 0) * (if x.1 u = a then (1 : ℝ) else 0)) =
      pphi p (phiTrans u w) (b, b', a) :=
  (pphi_eq_moment3 p (fun x => x.2.1 u) (fun x => x.2.1 w) (fun x => x.1 u) b b' a).symm

private lemma root_pphi (p : ObsTriple V n → ℝ) (r : V) (b : Fin n) :
    (moment p fun x : ObsTriple V n => if x.1 r = b then (1 : ℝ) else 0) =
      pphi p (phiRoot r) b := by
  unfold pphi moment phiRoot
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x.1 r = b <;> simp [h]

end Phis

end

/-! ### Gram matrices and pseudoinverses -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Pinv

variable {ν μ : Type*} [Fintype ν] [Fintype μ] [DecidableEq ν] [DecidableEq μ]

omit [DecidableEq μ] [DecidableEq ν] in
private lemma lowB_gram {B : Matrix ν μ ℝ} {c : ℝ} (hc : 0 < c) (hB : LowB B c) :
    LowB (Bᵀ * B) (c ^ 2) := by
  classical
  refine ⟨by positivity, fun x => ?_⟩
  have h1 : x ⬝ᵥ ((Bᵀ * B) *ᵥ x) = l2n (B *ᵥ x) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose, ← l2n_sq_dot]
  have h2 : (c * l2n x) ^ 2 ≤ x ⬝ᵥ ((Bᵀ * B) *ᵥ x) := by
    rw [h1]; exact pow_le_pow_left₀ (mul_nonneg hc.le (l2n_nonneg _)) (hB.2 x) 2
  have h3 := dot_le_l2n x ((Bᵀ * B) *ᵥ x)
  rcases (l2n_nonneg x).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact l2n_nonneg _
  · have : c ^ 2 * l2n x * l2n x ≤ l2n ((Bᵀ * B) *ᵥ x) * l2n x := by nlinarith
    exact le_of_mul_le_mul_right this hpos

omit [DecidableEq ν] in
private lemma pinv_facts {B : Matrix ν μ ℝ} {c : ℝ} (hc : 0 < c) (hB : LowB B c) :
    leftPinv B * B = 1 ∧ IsOpNormLE (leftPinv B) (1 / c) := by
  classical
  have hG := lowB_gram hc hB
  have hdet := lowB_det hG (by positivity)
  constructor
  · rw [leftPinv, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]
  · rw [isOpNormLE_iff]
    refine ⟨by positivity, fun y => ?_⟩
    set u := leftPinv B *ᵥ y with hu
    have hGu : (Bᵀ * B) *ᵥ u = Bᵀ *ᵥ y := by
      rw [hu, leftPinv, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
        Matrix.one_mul]
    have h1 : l2n (B *ᵥ u) ^ 2 ≤ l2n (B *ᵥ u) * l2n y := by
      rw [l2n_sq_dot]
      have : (B *ᵥ u) ⬝ᵥ (B *ᵥ u) = (B *ᵥ u) ⬝ᵥ y := by
        calc (B *ᵥ u) ⬝ᵥ (B *ᵥ u) = (Bᵀ *ᵥ (B *ᵥ u)) ⬝ᵥ u := by
              rw [Matrix.dotProduct_mulVec (B *ᵥ u) B u, ← Matrix.mulVec_transpose]
          _ = (Bᵀ *ᵥ y) ⬝ᵥ u := by rw [Matrix.mulVec_mulVec, hGu]
          _ = (B *ᵥ u) ⬝ᵥ y := by
              rw [dotProduct_comm (B *ᵥ u) y, Matrix.dotProduct_mulVec y B u,
                ← Matrix.mulVec_transpose]
      rw [this]; exact dot_le_l2n _ _
    have h2 : l2n (B *ᵥ u) ≤ l2n y := by
      rcases (l2n_nonneg (B *ᵥ u)).eq_or_lt with h0 | hpos
      · rw [← h0]; exact l2n_nonneg _
      · nlinarith
    have h3 := hB.2 u
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hc]
    linarith

end Pinv

end

/-! ### Estimation through left pseudoinverses -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Est

variable {ν μ : Type*} [Fintype ν] [Fintype μ] [DecidableEq ν] [DecidableEq μ]

omit [DecidableEq ν] in
private lemma leftPinv_submatrix (A : Matrix ν μ ℝ) (e : μ ≃ μ) :
    leftPinv (A.submatrix id e) = (leftPinv A).submatrix e id := by
  classical
  unfold leftPinv
  rw [Matrix.transpose_submatrix]
  have h1 : (Aᵀ.submatrix e id) * (A.submatrix id e) = (Aᵀ * A).submatrix e e := by
    have := Matrix.submatrix_mul_equiv Aᵀ A e (Equiv.refl ν) e
    simpa using this
  rw [h1, Matrix.inv_submatrix_equiv]
  have := Matrix.submatrix_mul_equiv (Aᵀ * A)⁻¹ Aᵀ e e (Equiv.refl ν)
  simp at this ⊢

private lemma tensorApply_comp {α β γ ι₁ ι₂ ι₃ κ₁ κ₂ κ₃ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (T : α → β → γ → ℝ)
    (A : Matrix α ι₁ ℝ) (B : Matrix β ι₂ ℝ) (C : Matrix γ ι₃ ℝ)
    (A' : Matrix ι₁ κ₁ ℝ) (B' : Matrix ι₂ κ₂ ℝ) (C' : Matrix ι₃ κ₃ ℝ) :
    tensorApply (tensorApply T A B C) A' B' C' = tensorApply T (A * A') (B * B') (C * C') := by
  classical
  funext i j k
  have e1 : ∀ a b c : _, T a b c * (A * A') a i * (B * B') b j * (C * C') c k =
      ∑ a', ∑ b', ∑ c', T a b c * A a a' * B b b' * C c c' * A' a' i * B' b' j * C' c' k := by
    intro a b c
    have : T a b c * (A * A') a i * (B * B') b j * (C * C') c k =
        T a b c * ((∑ a', A a a' * A' a' i) * (∑ b', B b b' * B' b' j) *
          (∑ c', C c c' * C' c' k)) := by
      simp only [Matrix.mul_apply]; ring
    rw [this, sum_mul_sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c' _ => by ring
  simp only [tensorApply, e1, Finset.sum_mul]
  rw [sum_six]

private lemma tensorApply_one {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α]
    [DecidableEq β] [DecidableEq γ] (T : α → β → γ → ℝ) :
    tensorApply T (1 : Matrix α α ℝ) (1 : Matrix β β ℝ) (1 : Matrix γ γ ℝ) = T := by
  funext i j k
  simp [tensorApply, Matrix.one_apply, mul_ite]

omit [DecidableEq ν] in
private lemma est_vec {L : Matrix μ ν ℝ} {B : Matrix ν μ ℝ} {δ ℓ ωw ε₀ : ℝ}
    (hLB : IsOpNormLE (L * B - 1) δ) (hL : IsOpNormLE L ℓ) (p p' : ν → ℝ) (w : μ → ℝ)
    (hp : p = B *ᵥ w) (hε : l2n (fun b => p' b - p b) ≤ ε₀) (hw : l2n w ≤ ωw) :
    l2n (fun i => (L *ᵥ p') i - w i) ≤ ℓ * ε₀ + δ * ωw := by
  classical
  have e : (fun i => (L *ᵥ p') i - w i) = fun i => (L *ᵥ (fun b => p' b - p b)) i +
      ((L * B - 1) *ᵥ w) i := by
    funext i
    have h : (L *ᵥ fun b => p' b - p b) = L *ᵥ p' - L *ᵥ p := Matrix.mulVec_sub L p' p
    rw [h, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← hp]
    simp only [Pi.sub_apply]
    ring
  rw [e]
  refine (l2n_add_le _ _).trans ?_
  have h1 := opn_mulVec hL (fun b => p' b - p b)
  have h2 := opn_mulVec hLB w
  have hℓ := hL.1
  have hδ := hLB.1
  nlinarith [mul_le_mul_of_nonneg_left hε hℓ, mul_le_mul_of_nonneg_left hw hδ, l2n_nonneg w,
    l2n_nonneg (fun b => p' b - p b)]

omit [DecidableEq ν] in
private lemma est_mat {L L' : Matrix μ ν ℝ} {B B' : Matrix ν μ ℝ} {δ δ' ℓ ℓ' q ε₀ : ℝ}
    (hLB : IsOpNormLE (L * B - 1) δ) (hLB' : IsOpNormLE (L' * B' - 1) δ')
    (hL : IsOpNormLE L ℓ) (hL' : IsOpNormLE L' ℓ') {P P' : Matrix ν ν ℝ} {Q : Matrix μ μ ℝ}
    (hP : P = B * Q * B'ᵀ) (hε : IsOpNormLE (P' - P) ε₀) (hQ : IsOpNormLE Q q) :
    IsOpNormLE (L * P' * L'ᵀ - Q) (ℓ * ε₀ * ℓ' + (δ * q + q * δ' + δ * q * δ')) := by
  classical
  have e : L * P' * L'ᵀ - Q = L * (P' - P) * L'ᵀ + ((L * B - 1) * Q + Q * (L' * B' - 1)ᵀ +
      (L * B - 1) * Q * (L' * B' - 1)ᵀ) := by
    have h1 : L * P * L'ᵀ = (L * B) * Q * (L' * B')ᵀ := by
      rw [hP]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    have h2 : L * P' * L'ᵀ - L * P * L'ᵀ = L * (P' - P) * L'ᵀ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]
    have h3 : (L * B) * Q * (L' * B')ᵀ - Q = (L * B - 1) * Q + Q * (L' * B' - 1)ᵀ +
        (L * B - 1) * Q * (L' * B' - 1)ᵀ := by
      simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one]
      abel
    calc L * P' * L'ᵀ - Q = (L * P' * L'ᵀ - L * P * L'ᵀ) + ((L * B) * Q * (L' * B')ᵀ - Q) := by
          rw [h1]; abel
      _ = _ := by rw [h2, h3]
  rw [e]
  have t1 := opn_mul (opn_mul hL hε) (opn_transpose hL')
  have t2 := opn_mul hLB hQ
  have t3 := opn_mul hQ (opn_transpose hLB')
  have t4 := opn_mul (opn_mul hLB hQ) (opn_transpose hLB')
  exact opn_add t1 (opn_add (opn_add t2 t3) t4)

private lemma tensorApply_sub_B' {α β γ ι₁ ι₂ ι₃ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : α → β → γ → ℝ) (A : Matrix α ι₁ ℝ) (B B' : Matrix β ι₂ ℝ) (C : Matrix γ ι₃ ℝ) :
    tensorApply P A (B' - B) C =
      fun i j k => tensorApply P A B' C i j k - tensorApply P A B C i j k := by
  funext i j k
  simp only [tensorApply, Matrix.sub_apply, mul_sub, sub_mul, ← Finset.sum_sub_distrib]

omit [DecidableEq ν] in
private lemma est_tens {L L' : Matrix μ ν ℝ} {B B' : Matrix ν μ ℝ} {δ δ' ℓ ℓ' q ε₀ : ℝ}
    (hLB : IsOpNormLE (L * B - 1) δ) (hLB' : IsOpNormLE (L' * B' - 1) δ')
    (hL : IsOpNormLE L ℓ) (hL' : IsOpNormLE L' ℓ') {P P' : ν → ν → ν → ℝ} {Q : μ → μ → μ → ℝ}
    (hP : P = tensorApply Q Bᵀ B'ᵀ Bᵀ) (hε : IsTensorOpNormLE (fun a b c => P' a b c - P a b c) ε₀)
    (hQ : IsTensorOpNormLE Q q) :
    IsTensorOpNormLE (fun i j k => tensorApply P' Lᵀ L'ᵀ Lᵀ i j k - Q i j k)
      (ε₀ * ℓ * ℓ' * ℓ + q * (δ * (1 + δ') * (1 + δ) + δ' * (1 + δ) + δ)) := by
  classical
  have hd := hLB.1
  have hd' := hLB'.1
  have hX1 : IsOpNormLE (L * B)ᵀ (1 + δ) := by
    have e : (L * B)ᵀ = 1 + (L * B - 1)ᵀ := by
      rw [Matrix.transpose_sub, Matrix.transpose_one]; abel
    rw [e]; exact opn_add opn_one (opn_transpose hLB)
  have hX2 : IsOpNormLE (L' * B')ᵀ (1 + δ') := by
    have e : (L' * B')ᵀ = 1 + (L' * B' - 1)ᵀ := by
      rw [Matrix.transpose_sub, Matrix.transpose_one]; abel
    rw [e]; exact opn_add opn_one (opn_transpose hLB')
  have hD1 : IsOpNormLE ((L * B)ᵀ - 1) δ := by
    have e : (L * B)ᵀ - 1 = (L * B - 1)ᵀ := by
      rw [Matrix.transpose_sub, Matrix.transpose_one]
    rw [e]; exact opn_transpose hLB
  have hD2 : IsOpNormLE ((L' * B')ᵀ - 1) δ' := by
    have e : (L' * B')ᵀ - 1 = (L' * B' - 1)ᵀ := by
      rw [Matrix.transpose_sub, Matrix.transpose_one]
    rw [e]; exact opn_transpose hLB'
  have hcomp : tensorApply P Lᵀ L'ᵀ Lᵀ = tensorApply Q (L * B)ᵀ (L' * B')ᵀ (L * B)ᵀ := by
    rw [hP, tensorApply_comp, Matrix.transpose_mul, Matrix.transpose_mul]
  have e : (fun i j k => tensorApply P' Lᵀ L'ᵀ Lᵀ i j k - Q i j k) =
      fun i j k => tensorApply (fun a b c => P' a b c - P a b c) Lᵀ L'ᵀ Lᵀ i j k +
        ((tensorApply Q ((L * B)ᵀ - 1) (L' * B')ᵀ (L * B)ᵀ i j k +
          tensorApply Q 1 ((L' * B')ᵀ - 1) (L * B)ᵀ i j k) +
          tensorApply Q 1 1 ((L * B)ᵀ - 1) i j k) := by
    funext i j k
    rw [tensorApply_sub_P, tensorApply_sub_A, tensorApply_sub_B', tensorApply_sub_C]
    have h := congrFun (congrFun (congrFun hcomp i) j) k
    have h1 := congrFun (congrFun (congrFun (tensorApply_one Q) i) j) k
    simp only []
    rw [h, h1]
    ring
  rw [e]
  have t1 := tn_apply hε (opn_transpose hL) (opn_transpose hL') (opn_transpose hL)
  have t2 := tn_apply hQ hD1 hX2 hX1
  have t3 := tn_apply hQ (opn_one : IsOpNormLE (1 : Matrix μ μ ℝ) 1) hD2 hX1
  have t4 := tn_apply hQ (opn_one : IsOpNormLE (1 : Matrix μ μ ℝ) 1)
    (opn_one : IsOpNormLE (1 : Matrix μ μ ℝ) 1) hD1
  have := tn_add t1 (tn_add (tn_add t2 t3) t4)
  refine tn_mono this ?_
  nlinarith [hQ.1]

end Est

end

/-! ### Singular values of the path moment -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section PathStuff

variable {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ} (M : TreeHMM V m n)

private lemma path_stuff (u : V) (Û Q : V → Matrix (Fin n) (Fin m) ℝ) (Z : V →
    Matrix (Fin m) (Fin m) ℝ)
    (hUU : ∀ v, (Û v)ᵀ * Û v = 1) (hQ : ∀ v, (Q v)ᵀ * Q v = 1)
    (hOQ : ∀ v, M.O v = Q v * Z v) {s σ₃ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hΓ : ∀ v, LowB ((Û v)ᵀ * Q v) (1 - s ^ 2))
    (hHs : ((M.path u).card : ℝ) * s ^ 2 ≤ 1 / 2) (hΘ : ∀ v, IsUnit ((Û v)ᵀ * M.O v).det)
    (hσ₃ : 0 < σ₃)
    (hP3 : IsSingularLowerBound (pathMoment13 M.obsLaw (M.path u))
      (Fintype.card (M.path u → Fin m)) σ₃) :
    LowB ((finsetKron (M.path u) Û)ᵀ * pathMoment13 M.obsLaw (M.path u) *
        finsetKron (M.path u) Û) (σ₃ / 4) ∧
      IsUnit ((finsetKron (M.path u) Û)ᵀ * M.forwardMatrix u).det ∧
      IsUnit ((finsetKron (M.path u) Û)ᵀ * M.backwardMatrix u).det := by
  set H := M.path u with hH
  set OH : Matrix (H → Fin n) (H → Fin m) ℝ := M.pathEmit H with hOH
  have hOHQ : OH = finsetKron H Q * finsetKron H Z := by
    rw [hOH, TreeHMM.pathEmit, finsetKron_mul_finsetKron]
    congr 1
    funext v
    exact hOQ v
  set Tm := M.pathTrans H with hTm
  set ρ := diagonal (M.pathInit H) with hρ
  have hP13 : pathMoment13 M.obsLaw H = OH * (ρ * Tm * Tm) * OHᵀ := by
    rw [M.pathMoment13_obsLaw, TreeHMM.forwardMatrix, TreeHMM.backwardMatrix]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rfl
  have hP13Q : pathMoment13 M.obsLaw H = finsetKron H Q *
      (finsetKron H Z * (ρ * Tm * Tm) * (finsetKron H Z)ᵀ) * (finsetKron H Q)ᵀ := by
    rw [hP13, hOHQ, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hQH : (finsetKron H Q)ᵀ * finsetKron H Q = 1 := finsetKron_orth H Q hQ
  have hK : LowB (finsetKron H Z * (ρ * Tm * Tm) * (finsetKron H Z)ᵀ) σ₃ :=
    lowB_K_of_singular rfl hσ₃ hP13Q hQH hP3
  refine ⟨path_lowB H Û Q hUU hs0 hs1 hΓ hHs hσ₃ hK hP13Q, ?_, ?_⟩
  all_goals
    have hKd := lowB_det hK hσ₃
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hKd
    obtain ⟨hKd1, hKdZ⟩ := IsUnit.mul_iff.1 hKd
    obtain ⟨_, hX⟩ := IsUnit.mul_iff.1 hKd1
    obtain ⟨hX1, hT⟩ := IsUnit.mul_iff.1 hX
    obtain ⟨hρd, hT'⟩ := IsUnit.mul_iff.1 hX1
    have hU1 : (finsetKron H Û)ᵀ * OH = finsetKron H (fun v => (Û v)ᵀ * M.O v) := by
      rw [hOH, TreeHMM.pathEmit, finsetKron_transpose, finsetKron_mul_finsetKron]
    have hU2 : IsUnit ((finsetKron H Û)ᵀ * OH).det := by
      rw [hU1]; exact isUnit_det_finsetKron H _ hΘ
  · rw [TreeHMM.forwardMatrix, ← hOH, ← hρ, ← hTm, ← Matrix.mul_assoc, Matrix.det_mul,
      Matrix.det_mul]
    exact hU2.mul (hρd.mul hT')
  · rw [TreeHMM.backwardMatrix, ← hOH, ← hTm, ← Matrix.mul_assoc, Matrix.det_mul,
      Matrix.det_transpose]
    exact hU2.mul hT'

end PathStuff

end

/-! ### Absolute bounds for the symmetrized moments -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section SymChain

variable {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ} (M : TreeHMM V m n)

private lemma sym_chain (u : V) (p : ObsTriple V n → ℝ) (Û : V → Matrix (Fin n) (Fin m) ℝ)
    (hUU : ∀ v, (Û v)ᵀ * Û v = 1)
    (hA : IsUnit ((finsetKron (M.path u) Û)ᵀ * M.forwardMatrix u).det)
    (hC : IsUnit ((finsetKron (M.path u) Û)ᵀ * M.backwardMatrix u).det)
    {s ε₀ : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hε : ε₀ ≤ s / 2)
    (hlow : LowB ((finsetKron (M.path u) Û)ᵀ * pathMoment13 M.obsLaw (M.path u) *
      finsetKron (M.path u) Û) s)
    (h13 : IsOpNormLE (pathMoment13 p (M.path u) - pathMoment13 M.obsLaw (M.path u)) ε₀)
    (h23 : IsOpNormLE (moment23 p u (M.path u) - moment23 M.obsLaw u (M.path u)) ε₀)
    (h21 : IsOpNormLE (moment21 p u (M.path u) - moment21 M.obsLaw u (M.path u)) ε₀)
    (h12 : IsOpNormLE (moment12 p (M.path u) u - moment12 M.obsLaw (M.path u) u) ε₀)
    (h123 : IsTensorOpNormLE (fun a b c => moment123 p (M.path u) u a b c -
      moment123 M.obsLaw (M.path u) u a b c) ε₀)
    (hP23 : IsOpNormLE (moment23 M.obsLaw u (M.path u)) 1)
    (hP21 : IsOpNormLE (moment21 M.obsLaw u (M.path u)) 1)
    (hp12 : IsOpNormLE (moment12 p (M.path u) u) 1)
    (hP123 : IsTensorOpNormLE (moment123 M.obsLaw (M.path u) u) 1) :
    IsOpNormLE (symmetrizedPair (Û u) (finsetKron (M.path u) Û)
        (symmetrizer1 (Û u) (finsetKron (M.path u) Û) (moment23 p u (M.path u))
          (pathMoment13 p (M.path u))) (moment12 p (M.path u) u) -
        (Û u)ᵀ * M.O u * diagonal (M.nodeStateLaw u) * ((Û u)ᵀ * M.O u)ᵀ) (7 * ε₀ / s ^ 2) ∧
      IsTensorOpNormLE (fun a b c => symmetrizedTriple (Û u) (finsetKron (M.path u) Û)
        (symmetrizer1 (Û u) (finsetKron (M.path u) Û) (moment23 p u (M.path u))
          (pathMoment13 p (M.path u)))
        (symmetrizer3 (Û u) (finsetKron (M.path u) Û) (moment21 p u (M.path u))
          (pathMoment13 p (M.path u))ᵀ) (moment123 p (M.path u) u) a b c -
        tripleProduct ((Û u)ᵀ * M.O u * diagonal (M.nodeStateLaw u)) ((Û u)ᵀ * M.O u)
          ((Û u)ᵀ * M.O u) a b c) (33 * ε₀ / s ^ 3) := by
  set H := M.path u with hH
  set UH := finsetKron H Û with hUH
  have hUHo : IsOpNormLE UH 1 := opn_orth (finsetKron_orth H Û hUU)
  have hUo : IsOpNormLE (Û u) 1 := opn_orth (hUU u)
  have hε0 : 0 ≤ ε₀ := h13.1
  -- population symmetrizers
  have hzero13 : IsOpNormLE (pathMoment13 M.obsLaw H - pathMoment13 M.obsLaw H) 0 := by
    rw [sub_self]; exact opn_zero
  have hzero23 : IsOpNormLE (moment23 M.obsLaw u H - moment23 M.obsLaw u H) 0 := by
    rw [sub_self]; exact opn_zero
  have hzero21 : IsOpNormLE (moment21 M.obsLaw u H - moment21 M.obsLaw u H) 0 := by
    rw [sub_self]; exact opn_zero
  have hlowT : LowB (UHᵀ * (pathMoment13 M.obsLaw H)ᵀ * UH) s := by
    have := lowB_transpose hlow hs
    have e : (UHᵀ * pathMoment13 M.obsLaw H * UH)ᵀ = UHᵀ * (pathMoment13 M.obsLaw H)ᵀ * UH := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rwa [e] at this
  obtain ⟨hD1, hS1h⟩ := sym_pert (Û u) UH hUo hUHo hs hs1 hε hlow h13 h23 hP23
  obtain ⟨_, hS1⟩ := sym_pert (Û u) UH hUo hUHo hs hs1 (by linarith) hlow hzero13 hzero23 hP23
  have h13T : IsOpNormLE ((pathMoment13 p H)ᵀ - (pathMoment13 M.obsLaw H)ᵀ) ε₀ := by
    rw [← Matrix.transpose_sub]; exact opn_transpose h13
  have hzero13T : IsOpNormLE ((pathMoment13 M.obsLaw H)ᵀ - (pathMoment13 M.obsLaw H)ᵀ) 0 := by
    rw [sub_self]; exact opn_zero
  obtain ⟨hD3, hS3h⟩ := sym_pert (Û u) UH hUo hUHo hs hs1 hε hlowT h13T h21 hP21
  obtain ⟨_, hS3⟩ := sym_pert (Û u) UH hUo hUHo hs hs1 (by linarith) hlowT hzero13T hzero21 hP21
  rw [← symPair_pop M u Û hA hC, ← symTriple_pop M u Û hA hC]
  constructor
  · have := pair_pert (Û u) UH hUo hUHo hD1 hS1 h12 hp12
    refine opn_mono this ?_
    have h1 : 3 / s * ε₀ ≤ 3 * ε₀ / s ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hs (by positivity)]
      nlinarith [mul_nonneg hε0 hs.le]
    have h2 : 7 * ε₀ / s ^ 2 = 4 * ε₀ / s ^ 2 + 3 * ε₀ / s ^ 2 := by ring
    rw [h2]
    linarith
  · have := triple_pert (Û u) UH hUo hUHo h123 hP123 hD1 hD3 hS1 hS1h hS3h
    refine tn_mono this ?_
    have h1 : 9 * ε₀ / s ^ 2 ≤ 9 * ε₀ / s ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hε0 (mul_nonneg hs.le hs.le), mul_nonneg hε0 (pow_nonneg hs.le 3)]
    have e : ε₀ * (3 / s) * 1 * (3 / s) + 1 * (4 * ε₀ / s ^ 2) * 1 * (3 / s) +
        1 * (3 / s) * 1 * (4 * ε₀ / s ^ 2) = 9 * ε₀ / s ^ 2 + 24 * ε₀ / s ^ 3 := by
      field_simp; ring
    rw [e]
    have e2 : 33 * ε₀ / s ^ 3 = 9 * ε₀ / s ^ 3 + 24 * ε₀ / s ^ 3 := by ring
    rw [e2]
    linarith

end SymChain

end

/-! ### Family data and constants -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Family

variable {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ} (M : TreeHMM V m n)

private lemma family_data (hn : 0 < n) {σ₁ σ₂ ε₀ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hO : ∀ v, IsSingularLowerBound (M.O v) m σ₁)
    (hP2 : ∀ v, IsSingularLowerBound (nodeMoment12 M.obsLaw v) m σ₂)
    (p : ObsTriple V n → ℝ) (Û : V → Matrix (Fin n) (Fin m) ℝ)
    (hd2 : ∀ v, IsOpNormLE (nodeMoment12 p v - nodeMoment12 M.obsLaw v) ε₀)
    (hU : ∀ v, IsTopLeftSingular (nodeMoment12 p v) (Û v)) (hs : 2 * ε₀ / σ₂ ≤ 1) :
    ∃ (Q : V → Matrix (Fin n) (Fin m) ℝ) (Z : V → Matrix (Fin m) (Fin m) ℝ),
      (∀ v, (Q v)ᵀ * Q v = 1) ∧ (∀ v, M.O v = Q v * Z v) ∧
      (∀ v x, l2n (Z v *ᵥ x) = l2n (M.O v *ᵥ x)) ∧ (∀ v, LowB (Z v) σ₁) ∧
      (∀ v, IsOpNormLE ((1 - Û v * (Û v)ᵀ) * Q v) (2 * ε₀ / σ₂)) ∧
      (∀ v, LowB ((Û v)ᵀ * Q v) (1 - (2 * ε₀ / σ₂) ^ 2)) := by
  have h : ∀ v, ∃ (Q : Matrix (Fin n) (Fin m) ℝ) (Z : Matrix (Fin m) (Fin m) ℝ),
      Qᵀ * Q = 1 ∧ M.O v = Q * Z ∧ (∀ x, l2n (Z *ᵥ x) = l2n (M.O v *ᵥ x)) ∧ LowB Z σ₁ ∧
      IsOpNormLE ((1 - Û v * (Û v)ᵀ) * Q) (2 * ε₀ / σ₂) ∧
      LowB ((Û v)ᵀ * Q) (1 - (2 * ε₀ / σ₂) ^ 2) := by
    intro v
    have e := nodeMoment12_obsLaw M hn v
    have hP : IsSingularLowerBound (M.O v * (M.rootPairLaw v)ᵀ * (M.O v)ᵀ) m σ₂ := by
      rw [← e]; exact hP2 v
    have hdev : IsOpNormLE (nodeMoment12 p v - M.O v * (M.rootPairLaw v)ᵀ * (M.O v)ᵀ) ε₀ := by
      rw [← e]; exact hd2 v
    obtain ⟨Q, Z, hQ, hOQ, hZ, hZl, hres, hΓ, _⟩ :=
      node_data (M.O v) (M.rootPairLaw v)ᵀ (nodeMoment12 p v) (Û v) hσ₁ hσ₂ (hO v) hP hdev
        (hU v) hs
    exact ⟨Q, Z, hQ, hOQ, hZ, hZl, hres, hΓ⟩
  choose Q Z hQ hOQ hZ hZl hres hΓ using h
  exact ⟨Q, Z, hQ, hOQ, hZ, hZl, hres, hΓ⟩

end Family

/-- Quantities of the deterministic analysis. -/
private noncomputable def qEta2 (ε₀ σ₃ : ℝ) : ℝ := 7 * ε₀ / (σ₃ / 4) ^ 2
private noncomputable def qW (πmin σ₁ : ℝ) : ℝ := √(8 / (πmin * σ₁ ^ 2))
private noncomputable def qLam (πmin : ℝ) : ℝ := (√πmin)⁻¹
private lemma opn_node_O {V : Type*} {m n : ℕ} (M : TreeHMM V m n) (v : V) :
    IsOpNormLE (M.O v) (√(m : ℝ)) := by
  classical
  refine opn_of_frob (Real.sqrt_nonneg _) ?_
  rw [Real.sq_sqrt (Nat.cast_nonneg m)]
  rw [Finset.sum_comm]
  calc ∑ i, ∑ b, M.O v b i ^ 2 ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        have := sumsq_le_one_of_prob (fun b => M.O v b i) (fun b => M.O_nonneg v b i) (M.sum_O v i)
        simpa using this
    _ = m := by simp

end

/-! ### Setup of the estimates of Algorithm 2 -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Alg2

variable {n m : ℕ}

private lemma est_setup {O B : Matrix (Fin n) (Fin m) ℝ} {σ₁ ρ : ℝ} (hσ₁ : 0 < σ₁) (hO : LowB O σ₁)
    (hB : IsOpNormLE (O - B) ρ) (hρ : ρ ≤ σ₁ / 2) :
    leftPinv B * B = 1 ∧ IsOpNormLE (leftPinv B) (2 / σ₁) ∧
      IsOpNormLE (leftPinv B * O - 1) (2 * ρ / σ₁) := by
  have hB' : IsOpNormLE (B - O) ρ := by
    have : B - O = -(O - B) := by abel
    rw [this]; exact opn_neg hB
  have hlow : LowB B (σ₁ - ρ) := by
    have e : B = O + (B - O) := by abel
    rw [e]; exact lowB_perturb hO hB' (by linarith)
  have hpos : 0 < σ₁ - ρ := by linarith
  obtain ⟨h1, h2⟩ := pinv_facts hpos hlow
  refine ⟨h1, ?_, ?_⟩
  · refine opn_mono h2 ?_
    rw [div_le_div_iff₀ hpos hσ₁]; linarith
  · have e : leftPinv B * O - 1 = leftPinv B * (O - B) := by
      rw [Matrix.mul_sub, h1]
    rw [e]
    have := opn_mul (opn_mono h2 (show 1 / (σ₁ - ρ) ≤ 2 / σ₁ by
      rw [div_le_div_iff₀ hpos hσ₁]; linarith)) hB
    refine opn_mono this ?_
    have e2 : 2 / σ₁ * ρ = 2 * ρ / σ₁ := by ring
    rw [e2]

private lemma Q_norm_mat {O O' : Matrix (Fin n) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {Q : Matrix (Fin m) (Fin m) ℝ} {σ₁ : ℝ} (hσ₁ : 0 < σ₁) (hO : LowB O σ₁) (hO' : LowB O' σ₁)
    (hP : P = O * Q * O'ᵀ) (hPn : IsOpNormLE P 1) : IsOpNormLE Q (1 / σ₁ * 1 * (1 / σ₁)) := by
  obtain ⟨h1, h2⟩ := pinv_facts hσ₁ hO
  obtain ⟨h1', h2'⟩ := pinv_facts hσ₁ hO'
  have e : Q = leftPinv O * P * (leftPinv O')ᵀ := by
    rw [hP]
    calc Q = (leftPinv O * O) * Q * (leftPinv O' * O')ᵀ := by
          rw [h1, h1', Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [e]
  exact opn_mul (opn_mul h2 hPn) (opn_transpose h2')

private lemma Q_norm_tens {O O' : Matrix (Fin n) (Fin m) ℝ} {P : Fin n → Fin n → Fin n → ℝ}
    {Q : Fin m → Fin m → Fin m → ℝ} {σ₁ : ℝ} (hσ₁ : 0 < σ₁) (hO : LowB O σ₁)
    (hO' : LowB O' σ₁) (hP : P = tensorApply Q Oᵀ O'ᵀ Oᵀ) (hPn : IsTensorOpNormLE P 1) :
    IsTensorOpNormLE Q (1 * (1 / σ₁) * (1 / σ₁) * (1 / σ₁)) := by
  obtain ⟨h1, h2⟩ := pinv_facts hσ₁ hO
  obtain ⟨h1', h2'⟩ := pinv_facts hσ₁ hO'
  have e : Q = tensorApply P (leftPinv O)ᵀ (leftPinv O')ᵀ (leftPinv O)ᵀ := by
    rw [hP, tensorApply_comp]
    have a1 : Oᵀ * (leftPinv O)ᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    have a2 : O'ᵀ * (leftPinv O')ᵀ = 1 := by rw [← Matrix.transpose_mul, h1', Matrix.transpose_one]
    rw [a1, a2, tensorApply_one]
  rw [e]
  exact tn_apply hPn (opn_transpose h2) (opn_transpose h2') (opn_transpose h2)

end Alg2

end

/-! ### Arithmetic of Algorithm 2 -/

section

private lemma arith_vec {t ε ε₀ ρ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hε : 0 < ε) (hε₀ : ε₀ ≤ ε *
    t ^ 3 / 16)
    (hρ : ρ ≤ ε * t ^ 4 / 28) :
    2 / t * ε₀ + 2 * ρ / t * (1 / t) ≤ ε := by
  have h1 : 2 / t * ε₀ ≤ ε / 8 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ht]
    nlinarith [mul_pos hε (pow_pos ht 2), mul_pos hε (pow_pos ht 3), mul_pos hε ht]
  have h2 : 2 * ρ / t * (1 / t) ≤ ε / 14 := by
    rw [mul_one_div, div_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hε (pow_pos ht 2), mul_pos hε (pow_pos ht 3), mul_pos hε (pow_pos ht 4)]
  linarith

private lemma arith_mat {t ε ε₀ ρ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hε : 0 < ε) (hε₀ : ε₀ ≤ ε *
    t ^ 3 / 16)
    (hρ : ρ ≤ ε * t ^ 4 / 28) (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ t / 2) :
    2 / t * ε₀ * (2 / t) + (2 * ρ / t * (1 / t * 1 * (1 / t)) + 1 / t * 1 * (1 / t) * (2 * ρ / t) +
      2 * ρ / t * (1 / t * 1 * (1 / t)) * (2 * ρ / t)) ≤ ε := by
  have hδ : 2 * ρ / t ≤ 1 := by rw [div_le_one ht]; linarith
  have h1 : 2 / t * ε₀ * (2 / t) ≤ ε / 4 := by
    have : 2 / t * ε₀ * (2 / t) = 4 * ε₀ / t ^ 2 := by field_simp; ring
    rw [this, div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hε (pow_pos ht 2), mul_pos hε (pow_pos ht 3), mul_pos hε ht]
  have hq : 0 ≤ 1 / t * 1 * (1 / t) := by positivity
  have h2 : 2 * ρ / t * (1 / t * 1 * (1 / t)) + 1 / t * 1 * (1 / t) * (2 * ρ / t) +
      2 * ρ / t * (1 / t * 1 * (1 / t)) * (2 * ρ / t) ≤ 3 * (2 * ρ / t * (1 / t * 1 * (1 / t))) :=
          by
    have h3 : 2 * ρ / t * (1 / t * 1 * (1 / t)) * (2 * ρ / t) ≤
        2 * ρ / t * (1 / t * 1 * (1 / t)) * 1 :=
      mul_le_mul_of_nonneg_left hδ (by positivity)
    nlinarith
  have h4 : 3 * (2 * ρ / t * (1 / t * 1 * (1 / t))) ≤ ε / 2 := by
    have : 3 * (2 * ρ / t * (1 / t * 1 * (1 / t))) = 6 * ρ / t ^ 3 := by field_simp; ring
    rw [this, div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hε (pow_pos ht 2), mul_pos hε (pow_pos ht 3), mul_pos hε (pow_pos ht 4),
      mul_pos hε ht]
  linarith

private lemma arith_tens {t ε ε₀ ρ : ℝ} (ht : 0 < t) (_ht1 : t ≤ 1) (hε : 0 < ε)
    (hε₀ : ε₀ ≤ ε * t ^ 3 / 16) (hρ : ρ ≤ ε * t ^ 4 / 28) (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ t / 2)
    (_hε₀0 : 0 ≤ ε₀) :
    ε₀ * (2 / t) * (2 / t) * (2 / t) + 1 * (1 / t) * (1 / t) * (1 / t) *
      (2 * ρ / t * (1 + 2 * ρ / t) * (1 + 2 * ρ / t) + 2 * ρ / t * (1 + 2 * ρ / t) +
        2 * ρ / t) ≤ ε := by
  have hδ : 2 * ρ / t ≤ 1 := by rw [div_le_one ht]; linarith
  have hδ0 : 0 ≤ 2 * ρ / t := by positivity
  have h1 : ε₀ * (2 / t) * (2 / t) * (2 / t) ≤ ε / 2 := by
    have : ε₀ * (2 / t) * (2 / t) * (2 / t) = 8 * ε₀ / t ^ 3 := by field_simp; ring
    rw [this, div_le_iff₀ (by positivity)]
    have e3 := mul_pos hε (pow_pos ht 3)
    nlinarith [e3]
  have h2 : 2 * ρ / t * (1 + 2 * ρ / t) * (1 + 2 * ρ / t) + 2 * ρ / t * (1 + 2 * ρ / t) +
      2 * ρ / t ≤ 7 * (2 * ρ / t) := by
    generalize 2 * ρ / t = d at hδ hδ0 ⊢
    nlinarith [mul_nonneg (mul_nonneg hδ0 (sub_nonneg.2 hδ)) (by linarith : 0 ≤ d + 3),
      mul_nonneg hδ0 (sub_nonneg.2 hδ)]
  have h3 : 1 * (1 / t) * (1 / t) * (1 / t) * (7 * (2 * ρ / t)) ≤ ε / 2 := by
    have : 1 * (1 / t) * (1 / t) * (1 / t) * (7 * (2 * ρ / t)) = 14 * ρ / t ^ 4 := by
      field_simp; ring
    rw [this, div_le_iff₀ (by positivity)]
    have e4 := mul_pos hε (pow_pos ht 4)
    nlinarith [e4]
  have h4 : 1 * (1 / t) * (1 / t) * (1 / t) * (2 * ρ / t * (1 + 2 * ρ / t) *
      (1 + 2 * ρ / t) + 2 * ρ / t * (1 + 2 * ρ / t) + 2 * ρ / t) ≤
      1 * (1 / t) * (1 / t) * (1 / t) * (7 * (2 * ρ / t)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

end

/-! ### Estimates of Algorithm 2 -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Alg2Final

variable {n m : ℕ}

private lemma alg2_vec_final {O B : Matrix (Fin n) (Fin m) ℝ} {σ₁ ρ ε ε₀ : ℝ} (hσ₁ : 0 < σ₁)
    (hσ₁1 : σ₁ ≤ 1) (hε : 0 < ε) (hO : LowB O σ₁) (hB : IsOpNormLE (O - B) ρ)
    (hρ2 : ρ ≤ σ₁ / 2) (hρ : ρ ≤ ε * σ₁ ^ 4 / 28) (hε₀ : ε₀ ≤ ε * σ₁ ^ 3 / 16)
    (p p' : Fin n → ℝ) (w : Fin m → ℝ) (hp : p = O *ᵥ w) (hp1 : l2n p ≤ 1)
    (hdev : l2n (fun b => p' b - p b) ≤ ε₀) :
    l2n (fun i => (leftPinv B *ᵥ p') i - w i) ≤ ε := by
  obtain ⟨h1, h2, h3⟩ := est_setup hσ₁ hO hB hρ2
  have hw : l2n w ≤ 1 / σ₁ := by
    have := hO.2 w
    rw [← hp] at this
    rw [le_div_iff₀ hσ₁]
    nlinarith
  have := est_vec h3 h2 p p' w hp hdev hw
  refine this.trans ?_
  exact arith_vec hσ₁ hσ₁1 hε hε₀ hρ

private lemma alg2_mat_final {O O' B B' : Matrix (Fin n) (Fin m) ℝ} {σ₁ ρ ε ε₀ : ℝ} (hσ₁ : 0 < σ₁)
    (hσ₁1 : σ₁ ≤ 1) (hε : 0 < ε) (hO : LowB O σ₁) (hO' : LowB O' σ₁)
    (hB : IsOpNormLE (O - B) ρ) (hB' : IsOpNormLE (O' - B') ρ) (hρ2 : ρ ≤ σ₁ / 2)
    (hρ : ρ ≤ ε * σ₁ ^ 4 / 28) (hε₀ : ε₀ ≤ ε * σ₁ ^ 3 / 16)
    {P P' : Matrix (Fin n) (Fin n) ℝ} {Q : Matrix (Fin m) (Fin m) ℝ} (hP : P = O * Q * O'ᵀ)
    (hPn : IsOpNormLE P 1) (hdev : IsOpNormLE (P' - P) ε₀) :
    IsOpNormLE (leftPinv B * P' * (leftPinv B')ᵀ - Q) ε := by
  obtain ⟨_, h2, h3⟩ := est_setup hσ₁ hO hB hρ2
  obtain ⟨_, h2', h3'⟩ := est_setup hσ₁ hO' hB' hρ2
  have hQ := Q_norm_mat hσ₁ hO hO' hP hPn
  have := est_mat h3 h3' h2 h2' hP hdev hQ
  refine opn_mono this ?_
  exact arith_mat hσ₁ hσ₁1 hε hε₀ hρ hB.1 hρ2

private lemma alg2_tens_final {O O' B B' : Matrix (Fin n) (Fin m) ℝ} {σ₁ ρ ε ε₀ : ℝ} (hσ₁ : 0 < σ₁)
    (hσ₁1 : σ₁ ≤ 1) (hε : 0 < ε) (hO : LowB O σ₁) (hO' : LowB O' σ₁)
    (hB : IsOpNormLE (O - B) ρ) (hB' : IsOpNormLE (O' - B') ρ) (hρ2 : ρ ≤ σ₁ / 2)
    (hρ : ρ ≤ ε * σ₁ ^ 4 / 28) (hε₀ : ε₀ ≤ ε * σ₁ ^ 3 / 16)
    {P P' : Fin n → Fin n → Fin n → ℝ} {Q : Fin m → Fin m → Fin m → ℝ}
    (hP : P = tensorApply Q Oᵀ O'ᵀ Oᵀ) (hPn : IsTensorOpNormLE P 1)
    (hdev : IsTensorOpNormLE (fun a b c => P' a b c - P a b c) ε₀) :
    IsTensorOpNormLE (fun i j k => tensorApply P' (leftPinv B)ᵀ (leftPinv B')ᵀ (leftPinv B)ᵀ i j k -
      Q i j k) ε := by
  obtain ⟨_, h2, h3⟩ := est_setup hσ₁ hO hB hρ2
  obtain ⟨_, h2', h3'⟩ := est_setup hσ₁ hO' hB' hρ2
  have hQ := Q_norm_tens hσ₁ hO hO' hP hPn
  have := est_tens h3 h3' h2 h2' hP hdev hQ
  refine tn_mono this ?_
  exact arith_tens hσ₁ hσ₁1 hε hε₀ hρ hB.1 hρ2 hdev.1

end Alg2Final

end

/-! ### Estimates of the root, pair and transition laws -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Alg2Concl

variable {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ} (M : TreeHMM V m n)

private lemma submatrix_sandwich {a b c : Type*} [Fintype b]
    (A : Matrix a b ℝ) (P : Matrix b b ℝ) (B : Matrix c b ℝ) (e : a ≃ a) (e' : c ≃ c) :
    (A * P * Bᵀ).submatrix e e' = A.submatrix e id * P * (B.submatrix e' id)ᵀ := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, id]

private lemma pinv_sub (Ohat : Matrix (Fin n) (Fin m) ℝ) (σ : Equiv.Perm (Fin m)) :
    leftPinv (Ohat.submatrix id σ) = (leftPinv Ohat).submatrix σ id :=
  leftPinv_submatrix Ohat σ

private lemma rootPair_est (hn : 0 < n) (_hm : 0 < m) {σ₁ ρ ε ε₀ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁1 : σ₁ ≤ 1)
    (hε : 0 < ε) (u : V) (hO : LowB (M.O u) σ₁) (p : ObsTriple V n →
        ℝ) (Ohat : Matrix (Fin n) (Fin m) ℝ)
    (σ : Equiv.Perm (Fin m)) (hB : IsOpNormLE (M.O u - Ohat.submatrix id σ) ρ) (hρ2 : ρ ≤ σ₁ / 2)
    (hρ : ρ ≤ ε * σ₁ ^ 4 / 28) (hε₀ : ε₀ ≤ ε * σ₁ ^ 3 / 16)
    (hdev : IsOpNormLE (nodeMoment12 p u - nodeMoment12 M.obsLaw u) ε₀)
    (hPn : IsOpNormLE (nodeMoment12 M.obsLaw u) 1) :
    IsOpNormLE ((rootPairEstimate p Ohat u).submatrix σ σ - M.rootPairLaw u) ε := by
  have e1 : (rootPairEstimate p Ohat u).submatrix σ σ =
      leftPinv (Ohat.submatrix id σ) * (nodeMoment12 p u)ᵀ * (leftPinv (Ohat.submatrix id σ))ᵀ := by
    unfold rootPairEstimate
    rw [submatrix_sandwich, pinv_sub]
  rw [e1]
  have hP : (nodeMoment12 M.obsLaw u)ᵀ = M.O u * M.rootPairLaw u * (M.O u)ᵀ := by
    rw [nodeMoment12_obsLaw M hn u]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  refine alg2_mat_final hσ₁ hσ₁1 hε hO hO hB hB hρ2 hρ hε₀ hP (opn_transpose hPn) ?_
  rw [← Matrix.transpose_sub]; exact opn_transpose hdev

private lemma rootInit_est (hn : 0 < n) (hm : 0 < m) {σ₁ ρ ε ε₀ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁1 : σ₁ ≤ 1)
    (hε : 0 < ε) (u : V) (hO : LowB (M.O u) σ₁) (p : ObsTriple V n → ℝ)
    (hq0 : ∀ x, 0 ≤ M.obsLaw x) (hq1 : ∑ x, M.obsLaw x = 1)
    (Ohat : Matrix (Fin n) (Fin m) ℝ) (σ : Equiv.Perm (Fin m))
    (hB : IsOpNormLE (M.O u - Ohat.submatrix id σ) ρ) (hρ2 : ρ ≤ σ₁ / 2)
    (hρ : ρ ≤ ε * σ₁ ^ 4 / 28) (hε₀ : ε₀ ≤ ε * σ₁ ^ 3 / 16)
    (hdev : l2n (fun z => pphi p (phiRoot u) z - pphi M.obsLaw (phiRoot u) z) ≤ ε₀) :
    IsVecNormLE (fun i => rootInitEstimate p Ohat u (σ i) - M.initLaw u i) ε := by
  have hpop := rootInit_pop M hn hm u
  have hp1 : l2n (fun b => moment M.obsLaw fun x : ObsTriple V n => if x.1 u =
      b then (1 : ℝ) else 0)
      ≤ 1 := by
    have : (fun b => moment M.obsLaw fun x : ObsTriple V n => if x.1 u = b then (1 : ℝ) else 0) =
        pphi M.obsLaw (phiRoot u) := funext fun b => root_pphi M.obsLaw u b
    rw [this]; exact l2n_pphi_le_one M.obsLaw hq0 hq1 _
  have hd : l2n (fun b => (moment p fun x : ObsTriple V n => if x.1 u = b then (1 : ℝ) else 0) -
      (moment M.obsLaw fun x : ObsTriple V n => if x.1 u = b then (1 : ℝ) else 0)) ≤ ε₀ := by
    have : (fun b => (moment p fun x : ObsTriple V n => if x.1 u = b then (1 : ℝ) else 0) -
        (moment M.obsLaw fun x : ObsTriple V n => if x.1 u = b then (1 : ℝ) else 0)) =
        fun z => pphi p (phiRoot u) z - pphi M.obsLaw (phiRoot u) z :=
      funext fun b => by rw [root_pphi, root_pphi]
    rw [this]; exact hdev
  have key := alg2_vec_final hσ₁ hσ₁1 hε hO hB hρ2 hρ hε₀ _ _ (fun i => M.initLaw u i) hpop
    hp1 hd
  have e : (fun i => rootInitEstimate p Ohat u (σ i) - M.initLaw u i) =
      fun i => (leftPinv (Ohat.submatrix id σ) *ᵥ fun b => moment p fun x : ObsTriple V n =>
        if x.1 u = b then (1 : ℝ) else 0) i - M.initLaw u i := by
    funext i
    rw [pinv_sub]
    rfl
  rw [e]
  refine ⟨hε.le, ?_⟩
  rw [← l2n_sq_dot]
  exact pow_le_pow_left₀ (l2n_nonneg _) key 2

private lemma initPair_est (hn : 0 < n) {σ₁ ρ ε ε₀ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁1 : σ₁ ≤ 1)
    (hε : 0 < ε) {u w : V} (huw : u ≠ w) (hO : LowB (M.O u) σ₁) (hO' : LowB (M.O w) σ₁)
    (p : ObsTriple V n → ℝ) (hq0 : ∀ x, 0 ≤ M.obsLaw x) (hq1 : ∑ x, M.obsLaw x = 1)
    (Ohat Ohat' : Matrix (Fin n) (Fin m) ℝ) (σ σ' : Equiv.Perm (Fin m))
    (hB : IsOpNormLE (M.O u - Ohat.submatrix id σ) ρ)
    (hB' : IsOpNormLE (M.O w - Ohat'.submatrix id σ') ρ) (hρ2 : ρ ≤ σ₁ / 2)
    (hρ : ρ ≤ ε * σ₁ ^ 4 / 28) (hε₀ : ε₀ ≤ ε * σ₁ ^ 3 / 16)
    (hdev : l2n (fun z => pphi p (phiInitPair u w) z - pphi M.obsLaw (phiInitPair u w) z) ≤ ε₀) :
    IsOpNormLE ((initEstimate p Ohat Ohat' u w).submatrix σ σ' - M.initPairLaw u w) ε := by
  have e1 : (initEstimate p Ohat Ohat' u w).submatrix σ σ' =
      leftPinv (Ohat.submatrix id σ) * (Matrix.of fun b b' : Fin n =>
          moment p fun x : ObsTriple V n =>
        (if x.1 u = b then (1 : ℝ) else 0) * (if x.1 w = b' then (1 : ℝ) else 0)) *
        (leftPinv (Ohat'.submatrix id σ'))ᵀ := by
    unfold initEstimate
    rw [submatrix_sandwich, pinv_sub, pinv_sub]
  rw [e1]
  have hP := initPair_pop M hn huw
  have hPn : IsOpNormLE (Matrix.of fun b b' : Fin n => moment M.obsLaw fun x : ObsTriple V n =>
      (if x.1 u = b then (1 : ℝ) else 0) * (if x.1 w = b' then (1 : ℝ) else 0)) 1 :=
    bound_opn (phiInitPair u w) M.obsLaw hq0 hq1 _ (fun b b' => initPair_pphi M.obsLaw u w b b')
  have hd : IsOpNormLE ((Matrix.of fun b b' : Fin n => moment p fun x : ObsTriple V n =>
      (if x.1 u = b then (1 : ℝ) else 0) * (if x.1 w = b' then (1 : ℝ) else 0)) -
      (Matrix.of fun b b' : Fin n => moment M.obsLaw fun x : ObsTriple V n =>
      (if x.1 u = b then (1 : ℝ) else 0) * (if x.1 w = b' then (1 : ℝ) else 0))) ε₀ :=
    opn_mono (dev_opn (phiInitPair u w) p M.obsLaw _ _ (fun b b' => initPair_pphi p u w b b')
      (fun b b' => initPair_pphi M.obsLaw u w b b')) hdev
  exact alg2_mat_final hσ₁ hσ₁1 hε hO hO' hB hB' hρ2 hρ hε₀ hP hPn hd

private lemma trans_est (hn : 0 < n) {σ₁ ρ ε ε₀ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁1 : σ₁ ≤ 1)
    (hε : 0 < ε) {u w : V} (huw : u ≠ w) (hO : LowB (M.O u) σ₁) (hO' : LowB (M.O w) σ₁)
    (p : ObsTriple V n → ℝ) (hq0 : ∀ x, 0 ≤ M.obsLaw x) (hq1 : ∑ x, M.obsLaw x = 1)
    (Ohat Ohat' : Matrix (Fin n) (Fin m) ℝ) (σ σ' : Equiv.Perm (Fin m))
    (hB : IsOpNormLE (M.O u - Ohat.submatrix id σ) ρ)
    (hB' : IsOpNormLE (M.O w - Ohat'.submatrix id σ') ρ) (hρ2 : ρ ≤ σ₁ / 2)
    (hρ : ρ ≤ ε * σ₁ ^ 4 / 28) (hε₀ : ε₀ ≤ ε * σ₁ ^ 3 / 16)
    (hdev : l2n (fun z => pphi p (phiTrans u w) z - pphi M.obsLaw (phiTrans u w) z) ≤ ε₀) :
    IsTensorOpNormLE (fun i j k => transEstimate p Ohat Ohat' u w (σ i) (σ' j) (σ k) -
      M.transTripleLaw u w i j k) ε := by
  have e1 : (fun i j k => transEstimate p Ohat Ohat' u w (σ i) (σ' j) (σ k)) =
      tensorApply (fun b b' a : Fin n => moment p fun x : ObsTriple V n =>
        (if x.2.1 u = b then (1 : ℝ) else 0) * (if x.2.1 w = b' then (1 : ℝ) else 0) *
          (if x.1 u = a then (1 : ℝ) else 0))
        (leftPinv (Ohat.submatrix id σ))ᵀ (leftPinv (Ohat'.submatrix id σ'))ᵀ
        (leftPinv (Ohat.submatrix id σ))ᵀ := by
    funext i j k
    unfold transEstimate
    rw [pinv_sub, pinv_sub]
    simp only [tensorApply, Matrix.transpose_apply, Matrix.submatrix_apply, id]
  have hP := transTriple_pop M hn huw
  have hPn : IsTensorOpNormLE (fun b b' a : Fin n => moment M.obsLaw fun x : ObsTriple V n =>
      (if x.2.1 u = b then (1 : ℝ) else 0) * (if x.2.1 w = b' then (1 : ℝ) else 0) *
        (if x.1 u = a then (1 : ℝ) else 0)) 1 :=
    bound_tn (phiTrans u w) M.obsLaw hq0 hq1 _ (fun b b' a => trans_pphi M.obsLaw u w b b' a)
  have hd : IsTensorOpNormLE (fun b b' a : Fin n => (moment p fun x : ObsTriple V n =>
      (if x.2.1 u = b then (1 : ℝ) else 0) * (if x.2.1 w = b' then (1 : ℝ) else 0) *
        (if x.1 u = a then (1 : ℝ) else 0)) - (moment M.obsLaw fun x : ObsTriple V n =>
      (if x.2.1 u = b then (1 : ℝ) else 0) * (if x.2.1 w = b' then (1 : ℝ) else 0) *
        (if x.1 u = a then (1 : ℝ) else 0))) ε₀ :=
    tn_mono (dev_tn (phiTrans u w) p M.obsLaw _ _ (fun b b' a => trans_pphi p u w b b' a)
      (fun b b' a => trans_pphi M.obsLaw u w b b' a)) hdev
  have := alg2_tens_final hσ₁ hσ₁1 hε hO hO' hB hB' hρ2 hρ hε₀ hP hPn hd
  have e2 : (fun i j k => transEstimate p Ohat Ohat' u w (σ i) (σ' j) (σ k) -
      M.transTripleLaw u w i j k) = fun i j k => tensorApply (fun b b' a : Fin n =>
        moment p fun x : ObsTriple V n => (if x.2.1 u = b then (1 : ℝ) else 0) *
          (if x.2.1 w = b' then (1 : ℝ) else 0) * (if x.1 u = a then (1 : ℝ) else 0))
        (leftPinv (Ohat.submatrix id σ))ᵀ (leftPinv (Ohat'.submatrix id σ'))ᵀ
        (leftPinv (Ohat.submatrix id σ))ᵀ i j k - M.transTripleLaw u w i j k := by
    funext i j k
    rw [← congrFun (congrFun (congrFun e1 i) j) k]
  rw [e2]
  exact this

end Alg2Concl

end

/-! ### Good events -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Det

variable {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ} (M : TreeHMM V m n)

/-- The deviations of all empirical moments used by the algorithms are at most `ε₀`. -/
private def Good (p : ObsTriple V n → ℝ) (ε₀ : ℝ) : Prop :=
  (∀ v, l2n (fun z => pphi p (phiNode v) z - pphi M.obsLaw (phiNode v) z) ≤ ε₀) ∧
  (∀ u, l2n (fun z => pphi p (phiP13 (M.path u)) z - pphi M.obsLaw (phiP13 (M.path u)) z) ≤ ε₀) ∧
  (∀ u, l2n (fun z => pphi p (phi23 u (M.path u)) z - pphi M.obsLaw (phi23 u (M.path u)) z) ≤ ε₀) ∧
  (∀ u, l2n (fun z => pphi p (phi21 u (M.path u)) z - pphi M.obsLaw (phi21 u (M.path u)) z) ≤ ε₀) ∧
  (∀ u, l2n (fun z => pphi p (phi12 (M.path u) u) z - pphi M.obsLaw (phi12 (M.path u) u) z) ≤ ε₀) ∧
  (∀ u, l2n (fun z => pphi p (phi123 (M.path u) u) z -
    pphi M.obsLaw (phi123 (M.path u) u) z) ≤ ε₀) ∧
  (∀ u w, M.parent u = some w →
    l2n (fun z => pphi p (phiInitPair u w) z - pphi M.obsLaw (phiInitPair u w) z) ≤ ε₀ ∧
    l2n (fun z => pphi p (phiTrans u w) z - pphi M.obsLaw (phiTrans u w) z) ≤ ε₀) ∧
  (∀ r, l2n (fun z => pphi p (phiRoot r) z - pphi M.obsLaw (phiRoot r) z) ≤ ε₀)

omit [DecidableEq V] [Fintype V] in
private lemma parent_ne {u w : V} (h : M.parent u = some w) : u ≠ w := by
  classical
  rintro rfl
  have := M.depth_lt u u h
  omega

end Det

end

/-! ### Constants of the structured bound -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

private noncomputable def qQ (ε₀ σ₃ σ₁ πmin : ℝ) : ℝ := ε₀ * qW πmin σ₁ / (σ₃ / 4) ^ 2
private noncomputable def qGam (ε₀ σ₃ σ₁ πmin : ℝ) : ℝ := 14 * qQ ε₀ σ₃ σ₁ πmin
private noncomputable def qEta (ε₀ σ₃ σ₁ πmin : ℝ) : ℝ := 76 * qQ ε₀ σ₃ σ₁ πmin
private noncomputable def qEG2 (ε₀ σ₃ σ₁ πmin : ℝ) : ℝ :=
  qEta ε₀ σ₃ σ₁ πmin + 7 * qLam πmin * (4 * qGam ε₀ σ₃ σ₁ πmin)
private noncomputable def qRhoC2 (m : ℕ) (C₀ ε₀ σ₃ σ₁ πmin : ℝ) : ℝ :=
  √((m : ℝ) + 1) * (qEG2 ε₀ σ₃ σ₁ πmin * (C₀ + 2 + 28 * qLam πmin * C₀) +
    qLam πmin * (4 * qGam ε₀ σ₃ σ₁ πmin))
private noncomputable def qRhoO2 (m : ℕ) (C₀ ε₀ σ₂ σ₃ σ₁ πmin : ℝ) : ℝ :=
  √(m : ℝ) * (2 * ε₀ / σ₂) + √(m : ℝ) * qRhoC2 m C₀ ε₀ σ₃ σ₁ πmin

private lemma gam_eta_le {s ε₀ w : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hε : 0 ≤ ε₀) (hw : 0 ≤ w)
    (hQ : ε₀ * w / s ^ 2 ≤ 1 / 28) :
    w * (4 * ε₀ / s ^ 2) * (2 + 1 * ε₀ * 1 * w + 0) + 1 / s * 2 * (1 * ε₀ * 1 * w) ≤
      14 * (ε₀ * w / s ^ 2) ∧
    ε₀ * (2 / s * (2 + ε₀ * w)) * w * (2 / s * (2 + ε₀ * w)) +
        (1 * (4 * ε₀ / s ^ 2) * w) * (4 + 2 * (1 * (4 * ε₀ / s ^ 2) * w)) +
        4 * (1 * (4 * ε₀ / s ^ 2) * w) ≤ 76 * (ε₀ * w / s ^ 2) := by
  set Q := ε₀ * w / s ^ 2 with hQdef
  have hs2 : 0 < s ^ 2 := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have hE : ε₀ * w = Q * s ^ 2 := by rw [hQdef]; field_simp
  have hEle : ε₀ * w ≤ 1 / 28 := by
    rw [hE]; nlinarith [mul_nonneg hQ0 (sq_nonneg s), pow_le_one₀ hs.le hs1 (n := 2)]
  have hEn : 0 ≤ ε₀ * w := mul_nonneg hε hw
  constructor
  · have e : w * (4 * ε₀ / s ^ 2) * (2 + 1 * ε₀ * 1 * w + 0) + 1 / s * 2 * (1 * ε₀ * 1 * w) =
        4 * Q * (2 + ε₀ * w) + 2 * Q * s := by
      rw [hQdef]; field_simp; ring
    rw [e]
    nlinarith [mul_nonneg hQ0 hEn, mul_nonneg hQ0 (sub_nonneg.2 hs1)]
  · have e : ε₀ * (2 / s * (2 + ε₀ * w)) * w * (2 / s * (2 + ε₀ * w)) +
        (1 * (4 * ε₀ / s ^ 2) * w) * (4 + 2 * (1 * (4 * ε₀ / s ^ 2) * w)) +
        4 * (1 * (4 * ε₀ / s ^ 2) * w) =
        4 * Q * (2 + ε₀ * w) ^ 2 + 4 * Q * (4 + 8 * Q) + 16 * Q := by
      rw [hQdef]; field_simp; ring
    rw [e]
    have h1 : (2 + ε₀ * w) ^ 2 ≤ 5 := by nlinarith
    nlinarith [mul_nonneg hQ0 hQ0, mul_nonneg hQ0 (sub_nonneg.2 h1)]

end

/-! ### Whitening and recovery -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Recover

variable {μ : Type*} [Fintype μ] [DecidableEq μ]

private lemma quad_M2 (Θ : Matrix μ μ ℝ) (π : μ → ℝ) (x : μ → ℝ) :
    x ⬝ᵥ ((Θ * diagonal π * Θᵀ) *ᵥ x) = ∑ i, π i * (Θᵀ *ᵥ x) i ^ 2 := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x Θ,
    ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma M2_lower {Θ : Matrix μ μ ℝ} {π : μ → ℝ} {πmin σΘ : ℝ} (hπmin : 0 < πmin)
    (hπ : ∀ i, πmin ≤ π i) (hσΘ : 0 < σΘ) (hΘlow : LowB Θᵀ σΘ) (x : μ → ℝ) :
    (πmin * σΘ ^ 2) * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((Θ * diagonal π * Θᵀ) *ᵥ x) := by
  rw [quad_M2]
  have h1 : (σΘ * l2n x) ^ 2 ≤ l2n (Θᵀ *ᵥ x) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hσΘ.le (l2n_nonneg _)) (hΘlow.2 x) 2
  rw [l2n_sq] at h1
  rw [← l2n_sq_dot, mul_assoc]
  calc πmin * (σΘ ^ 2 * l2n x ^ 2) = πmin * (σΘ * l2n x) ^ 2 := by ring
    _ ≤ πmin * ∑ i, (Θᵀ *ᵥ x) i ^ 2 := mul_le_mul_of_nonneg_left h1 hπmin.le
    _ = ∑ i, πmin * (Θᵀ *ᵥ x) i ^ 2 := by rw [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hπ i) (sq_nonneg _)

private lemma M2_upper {Θ : Matrix μ μ ℝ} {π : μ → ℝ} {T : ℝ} (hπ0 : ∀ i, 0 ≤ π i) (hπ1 : ∀ i,
    π i ≤ 1)
    (hΘn : IsOpNormLE Θ T) : IsOpNormLE (Θ * diagonal π * Θᵀ) (T * 1 * T) :=
  opn_mul3 hΘn (opn_diagonal zero_le_one fun i => by rw [abs_of_nonneg (hπ0 i)]; exact hπ1 i)
    (opn_transpose hΘn)

/-- A priori whitening facts. -/
private theorem whiten_prelim (Θ : Matrix μ μ ℝ) (π : μ → ℝ) {πmin σΘ T η₂ w ω : ℝ}
    (M2h W : Matrix μ μ ℝ)
    (hπmin : 0 < πmin) (hπ : ∀ i, πmin ≤ π i) (hπ1 : ∀ i, π i ≤ 1)
    (hσΘ : 0 < σΘ) (hΘlow : LowB Θᵀ σΘ) (hΘn : IsOpNormLE Θ T)
    (hW : IsWhitening M2h W)
    (hM2 : IsOpNormLE (M2h - Θ * diagonal π * Θᵀ) η₂)
    (hw0 : 0 ≤ w) (hω0 : 0 ≤ ω) (hwℓ : 2 ≤ w ^ 2 * (πmin * σΘ ^ 2))
    (hη₂ : η₂ ≤ πmin * σΘ ^ 2 / 2) (hωT : T ^ 2 + η₂ ≤ ω ^ 2) (hγ : η₂ * w ^ 2 ≤ 1 / 2) :
    Wᵀ * M2h * W = 1 ∧ IsUnit Wᵀ.det ∧ IsOpNormLE W w ∧ IsOpNormLE (Wᵀ)⁻¹ ω ∧
      IsOpNormLE (Wᵀ * Θ * diagonal fun i => √(π i)) 2 := by
  have hη₂0 : 0 ≤ η₂ := hM2.1
  have hℓ : 0 < πmin * σΘ ^ 2 := by positivity
  -- whitening facts
  have hlow2 : ∀ x : μ → ℝ, (πmin * σΘ ^ 2 / 2) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M2h *ᵥ x) := by
    intro x
    have h1 := M2_lower hπmin hπ hσΘ hΘlow x
    have h2 : x ⬝ᵥ ((M2h - Θ * diagonal π * Θᵀ) *ᵥ x) ≥ -(η₂ * (x ⬝ᵥ x)) := by
      have := dot_le_l2n (-x) ((M2h - Θ * diagonal π * Θᵀ) *ᵥ x)
      have h3 := opn_mulVec hM2 x
      rw [neg_dotProduct, l2n_neg] at this
      have h4 : l2n x * l2n ((M2h - Θ * diagonal π * Θᵀ) *ᵥ x) ≤ l2n x * (η₂ * l2n x) :=
        mul_le_mul_of_nonneg_left h3 (l2n_nonneg _)
      rw [← l2n_sq_dot]
      nlinarith
    have e : x ⬝ᵥ (M2h *ᵥ x) = x ⬝ᵥ ((Θ * diagonal π * Θᵀ) *ᵥ x) +
        x ⬝ᵥ ((M2h - Θ * diagonal π * Θᵀ) *ᵥ x) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]; ring
    rw [e]
    have := dot_self_nonneg' x
    nlinarith
  have hup : IsOpNormLE M2h (ω ^ 2) := by
    have e : M2h = Θ * diagonal π * Θᵀ + (M2h - Θ * diagonal π * Θᵀ) := by abel
    have h1 := M2_upper (fun i => (hπmin.trans_le (hπ i)).le) hπ1 hΘn
    have := opn_add h1 hM2
    refine opn_mono (by rw [e]; exact this) ?_
    linarith
  obtain ⟨hWM, hdet, hWn, hWinv⟩ := whiten_facts hW (by positivity : 0 < πmin * σΘ ^ 2 / 2)
    hlow2 hup hw0 hω0 (by nlinarith)
  have hg0 : ∀ i, 0 < √(π i) := fun i => Real.sqrt_pos.2 (hπmin.trans_le (hπ i))
  have hgg : ∀ i, √(π i) * √(π i) = π i := fun i => Real.mul_self_sqrt (hπmin.trans_le (hπ i)).le
  set Dg : Matrix μ μ ℝ := diagonal fun i => √(π i) with hDg
  set Y : Matrix μ μ ℝ := Wᵀ * Θ * Dg with hY
  have hDgD : Dg * Dg = diagonal π := by
    rw [hDg, diagonal_mul_diagonal]
    congr 1; funext i; exact hgg i
  have hYY : Y * Yᵀ = Wᵀ * (Θ * diagonal π * Θᵀ) * W := by
    have hDt : Dgᵀ = Dg := by rw [hDg, diagonal_transpose]
    rw [hY, Matrix.transpose_mul, Matrix.transpose_mul, hDt, Matrix.transpose_transpose]
    calc Wᵀ * Θ * Dg * (Dg * (Θᵀ * W)) = Wᵀ * Θ * (Dg * Dg) * Θᵀ * W := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hDgD]; simp only [Matrix.mul_assoc]
  have hΓ : IsOpNormLE (Y * Yᵀ - 1) (η₂ * w ^ 2) := by
    have e : Y * Yᵀ - 1 = Wᵀ * (-(M2h - Θ * diagonal π * Θᵀ)) * W := by
      rw [hYY, ← hWM]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [e]
    have := opn_mul3 (opn_transpose hWn) (opn_neg hM2) hWn
    refine opn_mono this ?_
    nlinarith
  obtain ⟨V, hVV, hVY, hY2⟩ := orth_approx Y hγ hΓ
  exact ⟨hWM, hdet, hWn, hWinv, hY2⟩

/-- The deterministic recovery step, whitened-form hypotheses. -/
private theorem recover2 (Θ : Matrix μ μ ℝ) (π : μ → ℝ) {πmin γ η ω c₀ C₀ Λ w : ℝ}
    (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀)
    (td : (μ → μ → μ → ℝ) → μ → μ → ℝ) (hdec : IsRobustDecomposer td c₀ C₀)
    (M2h : Matrix μ μ ℝ) (M3h : μ → μ → μ → ℝ) (W : Matrix μ μ ℝ)
    (hπmin : 0 < πmin) (hπ : ∀ i, πmin ≤ π i) (hπ1 : ∀ i, π i ≤ 1)
    (hWM : Wᵀ * M2h * W = 1) (hdet : IsUnit Wᵀ.det) (_hWn : IsOpNormLE W w)
    (hWinv : IsOpNormLE (Wᵀ)⁻¹ ω)
    (hΓw : IsOpNormLE (Wᵀ * (M2h - Θ * diagonal π * Θᵀ) * W) γ)
    (hγ : γ ≤ 1 / 2)
    (hG : IsTensorOpNormLE (fun a b c => tensorApply M3h W W W a b c -
      tensorApply (tripleProduct (Θ * diagonal π) Θ Θ) W W W a b c) η)
    (hΛ : ∀ i, (√(π i))⁻¹ ≤ Λ)
    (hE1 : η + 7 * Λ * (4 * γ) ≤ c₀ / Fintype.card μ)
    (hE2 : C₀ * (η + 7 * Λ * (4 * γ)) ≤ 1)
    (hE0 : η + 7 * Λ * (4 * γ) ≤ 1) :
    ∃ σ : Equiv.Perm μ, ∀ i, l2n (fun a => decompose td W M3h a (σ i) - Θ a i) ≤
      ω * ((η + 7 * Λ * (4 * γ)) * (C₀ + 2 + 28 * Λ * C₀) + Λ * (4 * γ)) := by
  have hg0 : ∀ i, 0 < √(π i) := fun i => Real.sqrt_pos.2 (hπmin.trans_le (hπ i))
  have hgg : ∀ i, √(π i) * √(π i) = π i := fun i => Real.mul_self_sqrt (hπmin.trans_le (hπ i)).le
  set Dg : Matrix μ μ ℝ := diagonal fun i => √(π i) with hDg
  set Dgi : Matrix μ μ ℝ := diagonal fun i => (√(π i))⁻¹ with hDgi
  set Y : Matrix μ μ ℝ := Wᵀ * Θ * Dg with hY
  have hDDi : Dg * Dgi = 1 := by
    rw [hDg, hDgi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (hg0 i).ne'
  have hDgD : Dg * Dg = diagonal π := by
    rw [hDg, diagonal_mul_diagonal]
    congr 1; funext i; exact hgg i
  have hYY : Y * Yᵀ = Wᵀ * (Θ * diagonal π * Θᵀ) * W := by
    have hDt : Dgᵀ = Dg := by rw [hDg, diagonal_transpose]
    rw [hY, Matrix.transpose_mul, Matrix.transpose_mul, hDt, Matrix.transpose_transpose]
    calc Wᵀ * Θ * Dg * (Dg * (Θᵀ * W)) = Wᵀ * Θ * (Dg * Dg) * Θᵀ * W := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hDgD]; simp only [Matrix.mul_assoc]
  have hΓ : IsOpNormLE (Y * Yᵀ - 1) γ := by
    have e : Y * Yᵀ - 1 = -(Wᵀ * (M2h - Θ * diagonal π * Θᵀ) * W) := by
      rw [hYY, ← hWM]
      simp only [Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [e]
    exact opn_neg hΓw
  obtain ⟨V, hVV, hVY, hY2⟩ := orth_approx Y hγ hΓ
  rcases isEmpty_or_nonempty μ with hemp | hne
  · exact ⟨1, fun i => isEmptyElim i⟩
  set lam : μ → ℝ := fun i => (√(π i))⁻¹ with hlam
  have hlam1 : ∀ i, 1 ≤ lam i := fun i => by
    have : √(π i) ≤ 1 := Real.sqrt_le_one.2 (hπ1 i)
    exact (one_le_inv₀ (hg0 i)).2 this
  have hlam0 : ∀ i, 0 < lam i := fun i => lt_of_lt_of_le one_pos (hlam1 i)
  have hΛ1 : ∀ i, 1 ≤ Λ := fun i => (hlam1 i).trans (hΛ i)
  set EG : ℝ := η + 7 * Λ * (4 * γ) with hEG
  have hγ0 : 0 ≤ γ := hΓw.1
  have hEG0 : 0 ≤ EG := by
    have h1 := hG.1
    obtain ⟨i₀⟩ := hne
    have : 0 ≤ Λ := zero_le_one.trans (hΛ1 i₀)
    rw [hEG]; positivity
  -- the whitened tensor
  set G : μ → μ → μ → ℝ := tensorApply M3h W W W with hGdef
  have hDi : Dgi = diagonal lam := by rw [hDgi, hlam]
  have hYDi : Wᵀ * Θ = Y * Dgi := by rw [hY, Matrix.mul_assoc, hDDi, Matrix.mul_one]
  have hYD : Wᵀ * (Θ * diagonal π) = Y * Dg := by
    rw [← Matrix.mul_assoc, ← hDgD, ← Matrix.mul_assoc, ← hY]
  have hM3W : tensorApply (tripleProduct (Θ * diagonal π) Θ Θ) W W W =
      tripleProduct (Y * diagonal lam) Y Y := by
    rw [tensorApply_tripleProduct, hYD, hYDi, hDg, hDi, tripleProduct_diag]
    congr 1
    congr 1
    funext h
    simp only [hlam]
    have := (hg0 h).ne'
    field_simp
  have hYV : IsOpNormLE (Y - V) (4 * γ) := by
    have : Y - V = -(V - Y) := by abel
    rw [this]; exact opn_neg hVY
  have hlamΛ : ∀ i, |lam i| ≤ Λ := fun i => by
    rw [abs_of_pos (hlam0 i)]; exact hΛ i
  have hΛ0 : 0 ≤ Λ := by obtain ⟨i₀⟩ := hne; exact zero_le_one.trans (hΛ1 i₀)
  have hG1 : IsTensorOpNormLE (fun a b c => G a b c - tripleProduct (V *
      diagonal lam) V V a b c) EG := by
    have e : (fun a b c => G a b c - tripleProduct (V * diagonal lam) V V a b c) =
        fun a b c => (tensorApply M3h W W W a b c -
          tensorApply (tripleProduct (Θ * diagonal π) Θ Θ) W W W a b c) +
          (tripleProduct (Y * diagonal lam) Y Y a b c - tripleProduct (V *
              diagonal lam) V V a b c) := by
      funext a b c
      rw [hM3W]
      simp only [hGdef]
      ring
    rw [e]
    have h2 := tripleProduct_close hY2 (opn_orth hVV) hYV hΛ0 hlamΛ
    have := tn_add hG h2
    refine tn_mono this ?_
    rw [hEG]
  have hcard : (0 : ℝ) < Fintype.card μ := by
    have := hne
    exact_mod_cast Fintype.card_pos
  have hEi : ∀ i, EG ≤ c₀ * lam i / Fintype.card μ := fun i => by
    refine hE1.trans ?_
    rw [div_le_div_iff_of_pos_right hcard]
    nlinarith [hlam1 i]
  obtain ⟨σ, hσ⟩ := hdec V lam G EG hVV hlam0 hEi hG1
  refine ⟨σ, fun i => ?_⟩
  -- the column
  have hcol : (fun a => decompose td W M3h a (σ i) - Θ a i) =
      (Wᵀ)⁻¹ *ᵥ (fun a => tensorEval G (td G (σ i)) * td G (σ i) a - lam i * Y a i) := by
    have hθ : (fun a => Y a i) = (√(π i)) • (Wᵀ *ᵥ fun a => Θ a i) := by
      funext a
      have h1 : Y a i = (Wᵀ * Θ) a i * √(π i) := by
        rw [hY, hDg, Matrix.mul_diagonal]
      rw [h1, Pi.smul_apply, smul_eq_mul, mul_comm]
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hθ2 : (Wᵀ)⁻¹ *ᵥ (fun a => Y a i) = (√(π i)) • (fun a => Θ a i) := by
      rw [hθ, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
        Matrix.one_mulVec]
    have hΘi : (fun a => Θ a i) = lam i • ((Wᵀ)⁻¹ *ᵥ (fun a => Y a i)) := by
      rw [hθ2, smul_smul]
      have : lam i * √(π i) = 1 := by
        simp only [hlam]; exact inv_mul_cancel₀ (hg0 i).ne'
      rw [this, one_smul]
    have e2 : (fun a => tensorEval G (td G (σ i)) * td G (σ i) a - lam i * Y a i) =
        tensorEval G (td G (σ i)) • td G (σ i) - lam i • (fun a => Y a i) := by
      funext a; simp
    rw [e2, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
    funext a
    have hΘa := congrFun hΘi a
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hΘa ⊢
    rw [hΘa]
    rfl
  rw [hcol]
  exact col_bound i (td G (σ i)) hVV hG1 hlam1 hΛ hEG0 hC₀ hE2 hE0 (hσ i) hVY hWinv

end Recover

end

/-! ### Weighted sums -/

section

open Finset Matrix
open scoped BigOperators

section Weighted

variable {K μ : Type*} [Fintype K] [Fintype μ] [DecidableEq μ]

private lemma l2n_le_sum_abs {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    l2n v ≤ ∑ i, |v i| := by
  classical
  have h : (∑ i, |v i|) ^ 2 ≥ ∑ i, v i ^ 2 := by
    have : ∑ i, v i ^ 2 = ∑ i, |v i| ^ 2 := Finset.sum_congr rfl fun i _ => (sq_abs _).symm
    rw [this]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => abs_nonneg _)
  unfold l2n
  calc √(∑ i, v i ^ 2) ≤ √((∑ i, |v i|) ^ 2) := Real.sqrt_le_sqrt h
    _ = ∑ i, |v i| := Real.sqrt_sq (Finset.sum_nonneg fun i _ => abs_nonneg _)

/-- A fiber sum identity. -/
private lemma fiber_sum (k : K → μ) (q : K → ℝ) (f : μ → ℝ) :
    ∑ h, q h * f (k h) = ∑ i, (∑ h ∈ univ.filter (fun h => k h = i), q h) * f i := by
  rw [← Finset.sum_fiberwise univ k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [(Finset.mem_filter.1 hh).2]

omit [DecidableEq μ] in
private lemma sum_abs_mul_le (β β' : μ → ℝ) : ∑ i, |β i| * |β' i| ≤ l2n β * l2n β' := by
  classical
  have := dot_le_l2n (fun i => |β i|) (fun i => |β' i|)
  have e1 : l2n (fun i => |β i|) = l2n β := by unfold l2n; simp [sq_abs]
  have e2 : l2n (fun i => |β' i|) = l2n β' := by unfold l2n; simp [sq_abs]
  rw [e1, e2] at this
  simpa [dotProduct] using this

omit [DecidableEq μ] in
private lemma sum_sqrt_mul_le (π β : μ → ℝ) (hπ0 : ∀ i, 0 ≤ π i) (hsum : ∑ i, π i = 1) :
    ∑ i, √(π i) * |β i| ≤ l2n β := by
  classical
  have := dot_le_l2n (fun i => √(π i)) (fun i => |β i|)
  have e1 : l2n (fun i => √(π i)) = 1 := by
    unfold l2n; simp only [Real.sq_sqrt (hπ0 _)]; simp [hsum]
  have e2 : l2n (fun i => |β i|) = l2n β := by unfold l2n; simp [sq_abs]
  rw [e1, e2, one_mul] at this
  simpa [dotProduct] using this

variable (k : K → μ) (q : K → ℝ) (π : μ → ℝ) (hq0 : ∀ h, 0 ≤ q h) (hπ : ∀ i, 0 < π i)
  (hfib : ∀ i, ∑ h ∈ univ.filter (fun h => k h = i), q h = π i) (hsum : ∑ i, π i = 1)

include hπ hfib in
private lemma wsum1 (β : μ → ℝ) :
    ∑ h, q h * ((√(π (k h)))⁻¹ * |β (k h)|) = ∑ i, √(π i) * |β i| := by
  rw [fiber_sum k q (fun i => (√(π i))⁻¹ * |β i|)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hfib i]
  have : 0 < √(π i) := Real.sqrt_pos.2 (hπ i)
  have h2 : √(π i) ^ 2 = π i := Real.sq_sqrt (hπ i).le
  field_simp
  rw [h2]

include hπ hfib in
private lemma wsum2 (β β' : μ → ℝ) :
    ∑ h, q h * ((√(π (k h)))⁻¹ * |β (k h)| * ((√(π (k h)))⁻¹ * |β' (k h)|)) =
      ∑ i, |β i| * |β' i| := by
  rw [fiber_sum k q (fun i => (√(π i))⁻¹ * |β i| * ((√(π i))⁻¹ * |β' i|))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hfib i]
  have : 0 < √(π i) := Real.sqrt_pos.2 (hπ i)
  have h2 : √(π i) ^ 2 = π i := Real.sq_sqrt (hπ i).le
  field_simp
  rw [h2]

include hq0 hπ hfib hsum in
/-- Leg 1 is pure noise, leg 2 weighted, leg 3 weighted plus noise. -/
private lemma gwt_A (a b c : K → ℝ) (β₂ β₃ : μ → ℝ) {r₁ r₃ : ℝ} (hr₁ : 0 ≤ r₁) (hr₃ : 0 ≤ r₃)
    (ha : ∀ h, |a h| ≤ q h * r₁) (hb : ∀ h, |b h| ≤ (√(π (k h)))⁻¹ * |β₂ (k h)|)
    (hc : ∀ h, |c h| ≤ r₃ + (√(π (k h)))⁻¹ * |β₃ (k h)|) :
    |∑ h, a h * b h * c h| ≤ r₁ * (l2n β₂ * l2n β₃ + r₃ * l2n β₂) := by
  have hs : ∀ h, 0 ≤ (√(π (k h)))⁻¹ := fun h => inv_nonneg.2 (Real.sqrt_nonneg _)
  calc |∑ h, a h * b h * c h| ≤ ∑ h, |a h * b h * c h| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h, r₁ * (q h * ((√(π (k h)))⁻¹ * |β₂ (k h)|) * r₃ +
        q h * ((√(π (k h)))⁻¹ * |β₂ (k h)| * ((√(π (k h)))⁻¹ * |β₃ (k h)|))) := by
        refine Finset.sum_le_sum fun h _ => ?_
        rw [abs_mul, abs_mul]
        have h1 := ha h
        have h2 := hb h
        have h3 := hc h
        have hq := hq0 h
        have e : r₁ * (q h * ((√(π (k h)))⁻¹ * |β₂ (k h)|) * r₃ +
            q h * ((√(π (k h)))⁻¹ * |β₂ (k h)| * ((√(π (k h)))⁻¹ * |β₃ (k h)|))) =
            (q h * r₁) * ((√(π (k h)))⁻¹ * |β₂ (k h)|) *
              (r₃ + (√(π (k h)))⁻¹ * |β₃ (k h)|) := by ring
        rw [e]
        gcongr
    _ = r₁ * (r₃ * ∑ i, √(π i) * |β₂ i| + ∑ i, |β₂ i| * |β₃ i|) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        congr 1
        rw [← wsum1 k q π hπ hfib β₂, Finset.mul_sum, ← wsum2 k q π hπ hfib β₂ β₃]
        congr 1
        refine Finset.sum_congr rfl fun h _ => by ring
    _ ≤ r₁ * (l2n β₂ * l2n β₃ + r₃ * l2n β₂) := by
        have h1 := sum_sqrt_mul_le π β₂ (fun i => (hπ i).le) hsum
        have h2 := sum_abs_mul_le β₂ β₃
        refine mul_le_mul_of_nonneg_left ?_ hr₁
        nlinarith

include hq0 hπ hfib hsum in
/-- Leg 3 is pure noise, leg 1 weighted plus noise, leg 2 weighted. -/
private lemma gwt_B (a b c : K → ℝ) (β₁ β₂ : μ → ℝ) {r₁ r₃ : ℝ} (hr₁ : 0 ≤ r₁) (hr₃ : 0 ≤ r₃)
    (ha : ∀ h, |a h| ≤ q h * (r₁ + (√(π (k h)))⁻¹ * |β₁ (k h)|))
    (hb : ∀ h, |b h| ≤ (√(π (k h)))⁻¹ * |β₂ (k h)|) (hc : ∀ h, |c h| ≤ r₃) :
    |∑ h, a h * b h * c h| ≤ r₃ * (l2n β₁ * l2n β₂ + r₁ * l2n β₂) := by
  calc |∑ h, a h * b h * c h| ≤ ∑ h, |a h * b h * c h| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h, r₃ * (q h * ((√(π (k h)))⁻¹ * |β₂ (k h)|) * r₁ +
        q h * ((√(π (k h)))⁻¹ * |β₁ (k h)| * ((√(π (k h)))⁻¹ * |β₂ (k h)|))) := by
        refine Finset.sum_le_sum fun h _ => ?_
        rw [abs_mul, abs_mul]
        have h1 := ha h
        have h2 := hb h
        have h3 := hc h
        have hq := hq0 h
        have e : r₃ * (q h * ((√(π (k h)))⁻¹ * |β₂ (k h)|) * r₁ +
            q h * ((√(π (k h)))⁻¹ * |β₁ (k h)| * ((√(π (k h)))⁻¹ * |β₂ (k h)|))) =
            (q h * (r₁ + (√(π (k h)))⁻¹ * |β₁ (k h)|)) * ((√(π (k h)))⁻¹ * |β₂ (k h)|) * r₃ := by
          ring
        rw [e]
        gcongr
    _ = r₃ * (r₁ * ∑ i, √(π i) * |β₂ i| + ∑ i, |β₁ i| * |β₂ i|) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        congr 1
        rw [← wsum2 k q π hπ hfib β₁ β₂, ← wsum1 k q π hπ hfib β₂, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun h _ => by ring
    _ ≤ r₃ * (l2n β₁ * l2n β₂ + r₁ * l2n β₂) := by
        have h1 := sum_sqrt_mul_le π β₂ (fun i => (hπ i).le) hsum
        have h2 := sum_abs_mul_le β₁ β₂
        refine mul_le_mul_of_nonneg_left ?_ hr₃
        nlinarith

end Weighted

section ColMass

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K]

omit [DecidableEq ι] [Fintype K] in
private lemma l2n_sum_le (s : Finset K) (f : K → ι → ℝ) :
    l2n (fun a => ∑ h ∈ s, f h a) ≤ ∑ h ∈ s, l2n (f h) := by
  classical
  classical
  induction s using Finset.induction_on with
  | empty => simp [l2n]
  | insert h s hh ih =>
    simp only [Finset.sum_insert hh]
    exact (l2n_add_le (f h) _).trans (by linarith)

omit [DecidableEq ι] in
private lemma colmass_apply (M : Matrix ι K ℝ) (c : K → ℝ) (hc : ∀ h, l2n (fun a => M a h) ≤ c h)
    (x : K → ℝ) : l2n (M *ᵥ x) ≤ ∑ h, c h * |x h| := by
  classical
  have e : (M *ᵥ x) = fun a => ∑ h, (x h • fun a' => M a' h) a := by
    funext a; simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [e]
  refine (l2n_sum_le Finset.univ _).trans ?_
  refine Finset.sum_le_sum fun h _ => ?_
  have := l2n_smul (x h) (fun a' => M a' h)
  rw [this, mul_comm]
  exact mul_le_mul_of_nonneg_right (hc h) (abs_nonneg _) |>.trans_eq (by ring)

omit [DecidableEq ι] [Fintype K] in
private lemma col_l2n_le_mass (M : Matrix ι K ℝ) (h : K) (hnn : ∀ a, 0 ≤ M a h) :
    l2n (fun a => M a h) ≤ ∑ a, M a h := by
  classical
  refine (l2n_le_sum_abs _).trans ?_
  exact le_of_eq (Finset.sum_congr rfl fun a _ => abs_of_nonneg (hnn a))

end ColMass

end

/-! ### Column masses of the path matrices -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section ModelMass

variable {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ} (M : TreeHMM V m n) (u : V)

omit [DecidableEq V] in
private lemma pathEmit_nonneg (a : M.path u → Fin n) (h : M.path u → Fin m) :
    0 ≤ M.pathEmit (M.path u) a h := by
  classical
  simp only [TreeHMM.pathEmit, finsetKron, of_apply]
  exact Finset.prod_nonneg fun v _ => M.O_nonneg _ _ _

private lemma pathInit_nonneg (h : M.path u → Fin m) : 0 ≤ M.pathInit (M.path u) h :=
  Finset.prod_nonneg fun _v _ => M.W_nonneg _ _ _

private lemma pathTrans_nonneg (h h' : M.path u → Fin m) : 0 ≤ M.pathTrans (M.path u) h h' := by
  simp only [TreeHMM.pathTrans, of_apply]
  exact Finset.prod_nonneg fun v _ => M.T_nonneg _ _ _ _

private lemma pathEmit_colsum (h : M.path u → Fin m) : ∑ a, M.pathEmit (M.path u) a h = 1 := by
  simp only [TreeHMM.pathEmit, finsetKron, of_apply]
  rw [← Fintype.prod_sum fun (v : M.path u) b => M.O v b (h v)]
  simp [M.sum_O]

private lemma pathTrans_rowsum (h : M.path u → Fin m) : ∑ h', M.pathTrans (M.path u) h h' = 1 := by
  set z : V → Fin m := fun v => if hv : v ∈ M.path u then h ⟨v, hv⟩
    else h ⟨u, M.mem_path_self u⟩ with hzdef
  have hz : Finset.restrict (M.path u) z = h := by
    funext ⟨v, hv⟩
    simp [z, Finset.restrict, hv]
  have h1 := M.sum_transWeight_mul u z fun _ => 1
  rw [hz] at h1
  have h2 := sum_filter_prod_kernel M.depth (fun v a y => M.T v (z v) ((M.parent v).map y) a)
    (fun v y => M.sum_T _ _ _) univ
    (fun v _ w hvw a b y => by simp only [M.map_parent_update hvw]) z
  have h3 : ∑ z', M.transWeight z z' * 1 = 1 := by
    simpa [TreeHMM.transWeight] using h2
  rw [h3] at h1
  simp only [Matrix.mulVec, dotProduct, mul_one] at h1
  exact h1.symm

private lemma forward_apply (a : M.path u → Fin n) (h : M.path u → Fin m) :
    M.forwardMatrix u a h = ∑ h₁, M.pathEmit (M.path u) a h₁ *
      (M.pathInit (M.path u) h₁ * M.pathTrans (M.path u) h₁ h) := by
  rw [TreeHMM.forwardMatrix, Matrix.mul_apply]
  simp only [diagonal_mul]

private lemma backward_apply (a : M.path u → Fin n) (h : M.path u → Fin m) :
    M.backwardMatrix u a h = ∑ h₃, M.pathEmit (M.path u) a h₃ * M.pathTrans (M.path u) h h₃ := by
  rw [TreeHMM.backwardMatrix, Matrix.mul_apply]
  simp only [transpose_apply]

private lemma forward_nonneg (a : M.path u → Fin n) (h : M.path u → Fin m) : 0 ≤
    M.forwardMatrix u a h := by
  rw [forward_apply]
  exact Finset.sum_nonneg fun h₁ _ => mul_nonneg (pathEmit_nonneg M u _ _)
    (mul_nonneg (pathInit_nonneg M u _) (pathTrans_nonneg M u _ _))

private lemma backward_nonneg (a : M.path u → Fin n) (h : M.path u → Fin m) :
    0 ≤ M.backwardMatrix u a h := by
  rw [backward_apply]
  exact Finset.sum_nonneg fun h₃ _ =>
      mul_nonneg (pathEmit_nonneg M u _ _) (pathTrans_nonneg M u _ _)

private lemma forward_colsum (h : M.path u → Fin m) :
    ∑ a, M.forwardMatrix u a h = M.pathStateLaw u h := by
  simp only [forward_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, pathEmit_colsum, one_mul]
  rfl

private lemma backward_colsum (h : M.path u → Fin m) : ∑ a, M.backwardMatrix u a h = 1 := by
  simp only [backward_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, pathEmit_colsum, one_mul]
  exact pathTrans_rowsum M u h

private lemma pathStateLaw_nonneg (h : M.path u → Fin m) : 0 ≤ M.pathStateLaw u h :=
  Finset.sum_nonneg fun _h₁ _ => mul_nonneg (pathInit_nonneg M u _) (pathTrans_nonneg M u _ _)

private lemma forward_col_le (h : M.path u → Fin m) :
    l2n (fun a => M.forwardMatrix u a h) ≤ M.pathStateLaw u h := by
  have := col_l2n_le_mass (M.forwardMatrix u) h (fun a => forward_nonneg M u a h)
  rwa [forward_colsum] at this

private lemma backward_col_le (h : M.path u → Fin m) : l2n (fun a => M.backwardMatrix u a h) ≤ 1 :=
    by
  have := col_l2n_le_mass (M.backwardMatrix u) h (fun a => backward_nonneg M u a h)
  rwa [backward_colsum] at this

end ModelMass

end

/-! ### Weighted vectors -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Legs

variable {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ} (M : TreeHMM V m n) (u : V)

private lemma abs_dot_le_l2n {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    |x ⬝ᵥ y| ≤ l2n x * l2n y := by
  classical
  refine abs_le.2 ⟨?_, dot_le_l2n x y⟩
  have := dot_le_l2n (-x) y
  rw [neg_dotProduct, l2n_neg] at this
  linarith

private lemma colT_le {ι K : Type*} [Fintype ι] (A : Matrix ι K ℝ) (c : K → ℝ)
    (hc : ∀ h, l2n (fun a => A a h) ≤ c h) (v : ι → ℝ) (h : K) :
    |(Aᵀ *ᵥ v) h| ≤ c h * l2n v := by
  classical
  have e : (Aᵀ *ᵥ v) h = (fun a => A a h) ⬝ᵥ v := by
    simp [Matrix.mulVec, dotProduct]
  rw [e]
  exact (abs_dot_le_l2n _ _).trans (mul_le_mul_of_nonneg_right (hc h) (l2n_nonneg _))

/-- The weighted vector attached to `β`. -/
private noncomputable def wvec (β : Fin m → ℝ) : (M.path u → Fin m) → ℝ :=
  fun h => (√(M.nodeStateLaw u (h ⟨u, M.mem_path_self u⟩)))⁻¹ * β (h ⟨u, M.mem_path_self u⟩)

private lemma abs_wvec (β : Fin m → ℝ) (h : M.path u → Fin m) :
    |wvec M u β h| = (√(M.nodeStateLaw u (h ⟨u, M.mem_path_self u⟩)))⁻¹ *
      |β (h ⟨u, M.mem_path_self u⟩)| := by
  unfold wvec
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]

variable (hm : 0 < m) (hπ : ∀ i, 0 < M.nodeStateLaw u i)

include hm hπ in
private lemma wsum_le (β : Fin m → ℝ) :
    ∑ h, M.pathStateLaw u h * |wvec M u β h| ≤ l2n β := by
  have e : ∑ h, M.pathStateLaw u h * |wvec M u β h| =
      ∑ i, √(M.nodeStateLaw u i) * |β i| := by
    rw [← wsum1 (fun h : M.path u → Fin m => h ⟨u, M.mem_path_self u⟩) (M.pathStateLaw u)
      (M.nodeStateLaw u) hπ (fun i => rfl) β]
    exact Finset.sum_congr rfl fun h _ => by rw [abs_wvec]
  rw [e]
  exact sum_sqrt_mul_le _ _ (fun i => (hπ i).le) (sum_nodeStateLaw M hm u)

include hm hπ in
private lemma forward_wvec (β : Fin m → ℝ) :
    l2n (M.forwardMatrix u *ᵥ wvec M u β) ≤ l2n β := by
  refine (colmass_apply _ (M.pathStateLaw u) (forward_col_le M u) _).trans ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun h _ => ?_)) (wsum_le M u hm hπ β)
  rfl

include hm hπ in
private lemma backward_wvec (β : Fin m → ℝ) :
    l2n (M.backwardMatrix u *ᵥ (fun h => M.pathStateLaw u h * wvec M u β h)) ≤ l2n β := by
  refine (colmass_apply _ (fun _ => 1) (backward_col_le M u) _).trans ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun h _ => ?_)) (wsum_le M u hm hπ β)
  rw [abs_mul, abs_of_nonneg (pathStateLaw_nonneg M u h), one_mul]

end Legs

end

/-! ### Whitened vectors -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Legs2

variable {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ} (M : TreeHMM V m n) (u : V)

private lemma whiten_vec (Û : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin m) (Fin m) ℝ)
    (hπ : ∀ i, 0 < M.nodeStateLaw u i) (y : Fin m → ℝ) :
    (Ûᵀ * M.O u)ᵀ *ᵥ (W *ᵥ y) = fun i => (√(M.nodeStateLaw u i))⁻¹ *
      ((Wᵀ * (Ûᵀ * M.O u) * diagonal fun i => √(M.nodeStateLaw u i))ᵀ *ᵥ y) i := by
  funext i
  have hYT : (Wᵀ * (Ûᵀ * M.O u) * diagonal fun i => √(M.nodeStateLaw u i))ᵀ =
      (diagonal fun i => √(M.nodeStateLaw u i)) * ((Ûᵀ * M.O u)ᵀ * W) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, diagonal_transpose]
  rw [hYT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hs : √(M.nodeStateLaw u i) ≠ 0 := (Real.sqrt_pos.2 (hπ i)).ne'
  rw [Matrix.mulVec_diagonal, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]

private lemma O2T_vec (Û : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin m) (Fin m) ℝ)
    (hπ : ∀ i, 0 < M.nodeStateLaw u i) (y : Fin m → ℝ) :
    (M.nodeEmitPath u)ᵀ *ᵥ (Û *ᵥ (W *ᵥ y)) =
      wvec M u (((Wᵀ * (Ûᵀ * M.O u) * diagonal fun i => √(M.nodeStateLaw u i))ᵀ) *ᵥ y) := by
  funext h
  have h1 : ((M.nodeEmitPath u)ᵀ *ᵥ (Û *ᵥ (W *ᵥ y))) h =
      ((Ûᵀ * M.O u)ᵀ *ᵥ (W *ᵥ y)) (h ⟨u, M.mem_path_self u⟩) := by
    have e : (Ûᵀ * M.O u)ᵀ *ᵥ (W *ᵥ y) = (M.O u)ᵀ *ᵥ (Û *ᵥ (W *ᵥ y)) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
    rw [e]
    simp only [Matrix.mulVec, dotProduct, TreeHMM.nodeEmitPath, transpose_apply, of_apply]
  rw [h1, whiten_vec M u Û W hπ y]
  rfl

end Legs2

end

/-! ### Gain of the legs -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Legs3

variable {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ} (M : TreeHMM V m n) (u : V)
  (Û : V → Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin m) (Fin m) ℝ)

private lemma UHt_le (hUU : ∀ v, (Û v)ᵀ * Û v = 1) (z : (M.path u → Fin n) → ℝ) :
    l2n ((finsetKron (M.path u) Û)ᵀ *ᵥ z) ≤ l2n z := by
  have h := opn_transpose (opn_orth (finsetKron_orth (M.path u) Û hUU))
  have := opn_mulVec h z
  simpa using this

variable (hm : 0 < m) (hπ : ∀ i, 0 < M.nodeStateLaw u i) (hUU : ∀ v, (Û v)ᵀ * Û v = 1)
  (hY : IsOpNormLE (Wᵀ * ((Û u)ᵀ * M.O u) * diagonal fun i => √(M.nodeStateLaw u i)) 2)

include hm hπ hUU hY in
private lemma legA :
    IsOpNormLE ((finsetKron (M.path u) Û)ᵀ * (moment23 M.obsLaw u (M.path u))ᵀ * Û u * W) 2 := by
  rw [isOpNormLE_iff]
  refine ⟨by norm_num, fun x => ?_⟩
  have hP : (moment23 M.obsLaw u (M.path u))ᵀ = M.backwardMatrix u *
      diagonal (M.pathStateLaw u) * (M.nodeEmitPath u)ᵀ := by
    rw [M.moment23_obsLaw]
    simp only [Matrix.transpose_mul, diagonal_transpose, transpose_transpose, Matrix.mul_assoc]
  have e : ((finsetKron (M.path u) Û)ᵀ * (moment23 M.obsLaw u (M.path u))ᵀ * Û u * W) *ᵥ x =
      (finsetKron (M.path u) Û)ᵀ *ᵥ (M.backwardMatrix u *ᵥ (fun h => M.pathStateLaw u h *
        wvec M u (((Wᵀ * ((Û u)ᵀ * M.O u) * diagonal fun i => √(M.nodeStateLaw u i))ᵀ) *ᵥ x) h)) :=
            by
    rw [hP]
    simp only [← Matrix.mulVec_mulVec]
    rw [O2T_vec M u (Û u) W hπ x]
    congr 2
    funext h
    rw [Matrix.mulVec_diagonal]
  rw [e]
  refine (UHt_le M u Û hUU _).trans ((backward_wvec M u hm hπ _).trans ?_)
  have := opn_mulVec (opn_transpose hY) x
  exact this

include hm hπ hUU hY in
private lemma legB :
    IsOpNormLE ((finsetKron (M.path u) Û)ᵀ * (moment21 M.obsLaw u (M.path u))ᵀ * Û u * W) 2 := by
  rw [isOpNormLE_iff]
  refine ⟨by norm_num, fun x => ?_⟩
  have hP : (moment21 M.obsLaw u (M.path u))ᵀ = M.forwardMatrix u * (M.nodeEmitPath u)ᵀ := by
    rw [M.moment21_obsLaw]
    simp only [Matrix.transpose_mul, transpose_transpose]
  have e : ((finsetKron (M.path u) Û)ᵀ * (moment21 M.obsLaw u (M.path u))ᵀ * Û u * W) *ᵥ x =
      (finsetKron (M.path u) Û)ᵀ *ᵥ (M.forwardMatrix u *ᵥ
        wvec M u (((Wᵀ * ((Û u)ᵀ * M.O u) * diagonal fun i => √(M.nodeStateLaw u i))ᵀ) *ᵥ x)) := by
    rw [hP]
    simp only [← Matrix.mulVec_mulVec]
    rw [O2T_vec M u (Û u) W hπ x]
  rw [e]
  refine (UHt_le M u Û hUU _).trans ((forward_wvec M u hm hπ _).trans ?_)
  exact opn_mulVec (opn_transpose hY) x

include hm hπ hUU hY in
private lemma legC :
    IsOpNormLE ((finsetKron (M.path u) Û)ᵀ * (moment12 M.obsLaw (M.path u) u) * Û u * W) 2 := by
  rw [isOpNormLE_iff]
  refine ⟨by norm_num, fun x => ?_⟩
  have hP : moment12 M.obsLaw (M.path u) u = M.forwardMatrix u * (M.nodeEmitPath u)ᵀ :=
    M.moment12_obsLaw u
  have e : ((finsetKron (M.path u) Û)ᵀ * (moment12 M.obsLaw (M.path u) u) * Û u * W) *ᵥ x =
      (finsetKron (M.path u) Û)ᵀ *ᵥ (M.forwardMatrix u *ᵥ
        wvec M u (((Wᵀ * ((Û u)ᵀ * M.O u) * diagonal fun i => √(M.nodeStateLaw u i))ᵀ) *ᵥ x)) := by
    rw [hP]
    simp only [← Matrix.mulVec_mulVec]
    rw [O2T_vec M u (Û u) W hπ x]
  rw [e]
  refine (UHt_le M u Û hUU _).trans ((forward_wvec M u hm hπ _).trans ?_)
  exact opn_mulVec (opn_transpose hY) x

end Legs3

end

/-! ### Whitened pair perturbation -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section PairWhite

variable {ν ι κ μ : Type*} [Fintype ν] [Fintype ι] [Fintype μ] [Fintype κ] [DecidableEq ν]
  [DecidableEq ι] [DecidableEq μ] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq ν] in
omit [DecidableEq κ] [DecidableEq μ] in
private lemma pair_white (U : Matrix ν μ ℝ) (UH : Matrix ι κ ℝ) (S S' : Matrix μ κ ℝ) (P P' : Matrix
    ι ν ℝ)
    (W : Matrix μ μ ℝ) {δ w a b c : ℝ} (hΔS : IsOpNormLE (S' - S) δ) (hW : IsOpNormLE W w)
    (hP' : IsOpNormLE (UHᵀ * P' * U * W) a) (hS : IsOpNormLE (Wᵀ * S) b)
    (hΔP : IsOpNormLE (UHᵀ * (P' - P) * U * W) c) :
    IsOpNormLE (Wᵀ * (symmetrizedPair U UH S' P' - symmetrizedPair U UH S P) * W)
      (w * δ * a + b * c) := by
  classical
  have hX : ∀ (T : Matrix μ κ ℝ) (Q : Matrix ι ν ℝ), (UH * Tᵀ)ᵀ * Q * U = T * UHᵀ * Q * U := by
    intro T Q; simp [Matrix.transpose_mul]
  set Z : Matrix μ μ ℝ := S' * UHᵀ * P' * U - S * UHᵀ * P * U with hZ
  have e : symmetrizedPair U UH S' P' - symmetrizedPair U UH S P = (1 / 2 : ℝ) • (Z + Zᵀ) := by
    unfold symmetrizedPair
    rw [hX, hX, ← smul_sub, hZ, Matrix.transpose_sub]
    congr 1
    abel
  have hZW : IsOpNormLE (Wᵀ * Z * W) (w * δ * a + b * c) := by
    have e2 : Wᵀ * Z * W = (Wᵀ * (S' - S)) * (UHᵀ * P' * U * W) + (Wᵀ * S) * (UHᵀ * (P' - P) * U *
        W) := by
      simp only [hZ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    rw [e2]
    have h1 : IsOpNormLE (Wᵀ * (S' - S)) (w * δ) := opn_mul (opn_transpose hW) hΔS
    exact opn_add (opn_mul h1 hP') (opn_mul hS hΔP)
  have e3 : Wᵀ * ((1 / 2 : ℝ) • (Z + Zᵀ)) * W = (1 / 2 : ℝ) • (Wᵀ * Z * W + (Wᵀ * Z * W)ᵀ) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [e, e3]
  have h3 := opn_smul (1 / 2 : ℝ) (opn_add hZW (opn_transpose hZW))
  refine opn_mono h3 ?_
  have : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  rw [this]; linarith

end PairWhite

end

/-! ### Population symmetrizers -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section PopId

variable {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ} (M : TreeHMM V m n) (u : V)
  (Û : V → Matrix (Fin n) (Fin m) ℝ)

/-- Population first symmetrizer. -/
private noncomputable def S1pop : Matrix (Fin m) (M.path u → Fin m) ℝ :=
  symmetrizer1 (Û u) (finsetKron (M.path u) Û) (moment23 M.obsLaw u (M.path u))
    (pathMoment13 M.obsLaw (M.path u))

/-- Population second symmetrizer. -/
private noncomputable def S3pop : Matrix (Fin m) (M.path u → Fin m) ℝ :=
  symmetrizer3 (Û u) (finsetKron (M.path u) Û) (moment21 M.obsLaw u (M.path u))
    (pathMoment13 M.obsLaw (M.path u))ᵀ

private lemma S1pop_eq (hC : IsUnit ((finsetKron (M.path u) Û)ᵀ * M.backwardMatrix u).det) :
    S1pop M u Û = (Û u)ᵀ * M.nodeEmitPath u * diagonal (M.pathStateLaw u) *
      ((finsetKron (M.path u) Û)ᵀ * M.forwardMatrix u)⁻¹ := by
  unfold S1pop
  rw [M.moment23_obsLaw, M.pathMoment13_obsLaw]
  exact symmetrizer1_eq _ _ _ _ _ _ hC

private lemma S3pop_eq (hA : IsUnit ((finsetKron (M.path u) Û)ᵀ * M.forwardMatrix u).det) :
    S3pop M u Û = (Û u)ᵀ * M.nodeEmitPath u *
      ((finsetKron (M.path u) Û)ᵀ * M.backwardMatrix u)⁻¹ := by
  unfold S3pop
  rw [M.moment21_obsLaw, M.pathMoment13_obsLaw, Matrix.transpose_mul, Matrix.transpose_transpose]
  exact symmetrizer3_eq _ _ _ _ _ hA

private lemma popS1_id (hA : IsUnit ((finsetKron (M.path u) Û)ᵀ * M.forwardMatrix u).det)
    (hC : IsUnit ((finsetKron (M.path u) Û)ᵀ * M.backwardMatrix u).det) :
    (M.forwardMatrix u)ᵀ * ((finsetKron (M.path u) Û) * (S1pop M u Û)ᵀ) =
      diagonal (M.pathStateLaw u) * (M.nodeEmitPath u)ᵀ * Û u := by
  rw [S1pop_eq M u Û hC]
  have hdet : IsUnit ((M.forwardMatrix u)ᵀ * finsetKron (M.path u) Û).det := by
    have : (M.forwardMatrix u)ᵀ * finsetKron (M.path u) Û =
        ((finsetKron (M.path u) Û)ᵀ * M.forwardMatrix u)ᵀ := by
      simp [Matrix.transpose_mul]
    rw [this, Matrix.det_transpose]; exact hA
  have h1 : (((finsetKron (M.path u) Û)ᵀ * M.forwardMatrix u)⁻¹)ᵀ =
      ((M.forwardMatrix u)ᵀ * finsetKron (M.path u) Û)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    simp [Matrix.transpose_mul]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, diagonal_transpose]
  rw [h1]
  calc (M.forwardMatrix u)ᵀ * (finsetKron (M.path u) Û *
        (((M.forwardMatrix u)ᵀ * finsetKron (M.path u) Û)⁻¹ *
          (diagonal (M.pathStateLaw u) * ((M.nodeEmitPath u)ᵀ * Û u))))
      = ((M.forwardMatrix u)ᵀ * finsetKron (M.path u) Û) *
        (((M.forwardMatrix u)ᵀ * finsetKron (M.path u) Û)⁻¹ *
          (diagonal (M.pathStateLaw u) * ((M.nodeEmitPath u)ᵀ * Û u))) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
        simp only [Matrix.mul_assoc]

private lemma popS3_id (hA : IsUnit ((finsetKron (M.path u) Û)ᵀ * M.forwardMatrix u).det)
    (hC : IsUnit ((finsetKron (M.path u) Û)ᵀ * M.backwardMatrix u).det) :
    (M.backwardMatrix u)ᵀ * ((finsetKron (M.path u) Û) * (S3pop M u Û)ᵀ) =
      (M.nodeEmitPath u)ᵀ * Û u := by
  rw [S3pop_eq M u Û hA]
  have hdet : IsUnit ((M.backwardMatrix u)ᵀ * finsetKron (M.path u) Û).det := by
    have : (M.backwardMatrix u)ᵀ * finsetKron (M.path u) Û =
        ((finsetKron (M.path u) Û)ᵀ * M.backwardMatrix u)ᵀ := by
      simp [Matrix.transpose_mul]
    rw [this, Matrix.det_transpose]; exact hC
  have h1 : (((finsetKron (M.path u) Û)ᵀ * M.backwardMatrix u)⁻¹)ᵀ =
      ((M.backwardMatrix u)ᵀ * finsetKron (M.path u) Û)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    simp [Matrix.transpose_mul]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [h1]
  calc (M.backwardMatrix u)ᵀ * (finsetKron (M.path u) Û *
        (((M.backwardMatrix u)ᵀ * finsetKron (M.path u) Û)⁻¹ *
          ((M.nodeEmitPath u)ᵀ * Û u)))
      = ((M.backwardMatrix u)ᵀ * finsetKron (M.path u) Û) *
        (((M.backwardMatrix u)ᵀ * finsetKron (M.path u) Û)⁻¹ *
          ((M.nodeEmitPath u)ᵀ * Û u)) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

end PopId

end

/-! ### Weighted tensor bounds -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section WTensor

variable {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ} (M : TreeHMM V m n) (u : V)
  (W : Matrix (Fin m) (Fin m) ℝ)

private lemma moment123_eval (a c : Matrix (M.path u →
    Fin n) (Fin m) ℝ) (b : Matrix (Fin n) (Fin m) ℝ)
    (x y z : Fin m → ℝ) :
    ∑ i, ∑ j, ∑ k, tensorApply (moment123 M.obsLaw (M.path u) u) a b c i j k * x i * y j * z k =
      ∑ h, ((M.forwardMatrix u)ᵀ *ᵥ (a *ᵥ x)) h * ((M.nodeEmitPath u)ᵀ *ᵥ (b *ᵥ y)) h *
        ((M.backwardMatrix u)ᵀ *ᵥ (c *ᵥ z)) h := by
  rw [tensorEval_apply, M.moment123_obsLaw, tripleProduct_eval]

variable (hm : 0 < m) (hπ : ∀ i, 0 < M.nodeStateLaw u i)
  (Y : Matrix (Fin m) (Fin m) ℝ) (hY : IsOpNormLE Y 2)

/-- Test-function weights `Yᵀ`. -/
private noncomputable def Wt (y : Fin m → ℝ) : (M.path u → Fin m) → ℝ := wvec M u (Yᵀ *ᵥ y)

include hm hπ hY in
private lemma wtensor_A (a c c₀ : Matrix (M.path u →
    Fin n) (Fin m) ℝ) (b : Matrix (Fin n) (Fin m) ℝ)
    {r₁ r₃ : ℝ}
    (hb : ∀ y, (M.nodeEmitPath u)ᵀ *ᵥ (b *ᵥ y) = Wt M u Y y)
    (hc₀ : ∀ z, (M.backwardMatrix u)ᵀ *ᵥ (c₀ *ᵥ z) = Wt M u Y z)
    (ha : IsOpNormLE a r₁) (hc : IsOpNormLE (c - c₀) r₃) :
    IsTensorOpNormLE (tensorApply (moment123 M.obsLaw (M.path u) u) a b c)
      (r₁ * (4 + 2 * r₃)) := by
  have hr₁ : 0 ≤ r₁ := ha.1
  have hr₃ : 0 ≤ r₃ := hc.1
  rw [tn_iff]
  refine ⟨by positivity, fun x y z => ?_⟩
  rw [moment123_eval]
  have hYl : ∀ v, l2n (Yᵀ *ᵥ v) ≤ 2 * l2n v := fun v => opn_mulVec (opn_transpose hY) v
  have hpi : ∀ i, 0 ≤ M.nodeStateLaw u i := fun i => (hπ i).le
  have hfib : ∀ i, ∑ h ∈ univ.filter (fun h : M.path u → Fin m => h ⟨u, M.mem_path_self u⟩ = i),
      M.pathStateLaw u h = M.nodeStateLaw u i := fun i => rfl
  have := gwt_A (fun h : M.path u → Fin m => h ⟨u, M.mem_path_self u⟩) (M.pathStateLaw u)
    (M.nodeStateLaw u) (fun h => pathStateLaw_nonneg M u h) hπ hfib (sum_nodeStateLaw M hm u)
    (fun h => ((M.forwardMatrix u)ᵀ *ᵥ (a *ᵥ x)) h)
    (fun h => ((M.nodeEmitPath u)ᵀ *ᵥ (b *ᵥ y)) h)
    (fun h => ((M.backwardMatrix u)ᵀ *ᵥ (c *ᵥ z)) h)
    (Yᵀ *ᵥ y) (Yᵀ *ᵥ z) (r₁ := r₁ * l2n x) (r₃ := r₃ * l2n z)
    (mul_nonneg hr₁ (l2n_nonneg _)) (mul_nonneg hr₃ (l2n_nonneg _))
    (fun h => by
      refine (colT_le _ _ (forward_col_le M u) _ h).trans ?_
      exact mul_le_mul_of_nonneg_left (opn_mulVec ha x) (pathStateLaw_nonneg M u h))
    (fun h => by
      rw [hb y, Wt, abs_wvec])
    (fun h => by
      have e : ((M.backwardMatrix u)ᵀ *ᵥ (c *ᵥ z)) h = ((M.backwardMatrix u)ᵀ *ᵥ (c₀ *ᵥ z)) h +
          ((M.backwardMatrix u)ᵀ *ᵥ ((c - c₀) *ᵥ z)) h := by
        rw [Matrix.sub_mulVec, Matrix.mulVec_sub]; simp
      rw [e, hc₀ z, Wt]
      refine (abs_add_le _ _).trans ?_
      rw [abs_wvec]
      have h2 := colT_le _ (fun _ => (1 : ℝ)) (backward_col_le M u) ((c - c₀) *ᵥ z) h
      have h3 := opn_mulVec hc z
      nlinarith [h2, h3, l2n_nonneg z])
  refine this.trans ?_
  have h1 := hYl y
  have h2 := hYl z
  have hx := l2n_nonneg x
  have hy := l2n_nonneg y
  have hz := l2n_nonneg z
  have hY1 : 0 ≤ l2n (Yᵀ *ᵥ y) := l2n_nonneg _
  have hY2 : 0 ≤ l2n (Yᵀ *ᵥ z) := l2n_nonneg _
  have : r₁ * l2n x * (l2n (Yᵀ *ᵥ y) * l2n (Yᵀ *ᵥ z) + r₃ * l2n z * l2n (Yᵀ *ᵥ y)) ≤
      r₁ * l2n x * ((2 * l2n y) * (2 * l2n z) + r₃ * l2n z * (2 * l2n y)) := by
    gcongr
  calc _ ≤ _ := this
    _ = r₁ * (4 + 2 * r₃) * l2n x * l2n y * l2n z := by ring

include hm hπ hY in
private lemma wtensor_B (a₀ : Matrix (M.path u → Fin n) (Fin m) ℝ) (d : Matrix (M.path u →
    Fin n) (Fin m) ℝ)
    (b : Matrix (Fin n) (Fin m) ℝ) {r₃ : ℝ}
    (hb : ∀ y, (M.nodeEmitPath u)ᵀ *ᵥ (b *ᵥ y) = Wt M u Y y)
    (ha₀ : ∀ x, (M.forwardMatrix u)ᵀ *ᵥ (a₀ *ᵥ x) = fun h => M.pathStateLaw u h * Wt M u Y x h)
    (hd : IsOpNormLE d r₃) :
    IsTensorOpNormLE (tensorApply (moment123 M.obsLaw (M.path u) u) a₀ b d) (4 * r₃) := by
  have hr₃ : 0 ≤ r₃ := hd.1
  rw [tn_iff]
  refine ⟨by positivity, fun x y z => ?_⟩
  rw [moment123_eval]
  have hYl : ∀ v, l2n (Yᵀ *ᵥ v) ≤ 2 * l2n v := fun v => opn_mulVec (opn_transpose hY) v
  have hfib : ∀ i, ∑ h ∈ univ.filter (fun h : M.path u → Fin m => h ⟨u, M.mem_path_self u⟩ = i),
      M.pathStateLaw u h = M.nodeStateLaw u i := fun i => rfl
  have := gwt_B (fun h : M.path u → Fin m => h ⟨u, M.mem_path_self u⟩) (M.pathStateLaw u)
    (M.nodeStateLaw u) (fun h => pathStateLaw_nonneg M u h) hπ hfib (sum_nodeStateLaw M hm u)
    (fun h => ((M.forwardMatrix u)ᵀ *ᵥ (a₀ *ᵥ x)) h)
    (fun h => ((M.nodeEmitPath u)ᵀ *ᵥ (b *ᵥ y)) h)
    (fun h => ((M.backwardMatrix u)ᵀ *ᵥ (d *ᵥ z)) h)
    (Yᵀ *ᵥ x) (Yᵀ *ᵥ y) (r₁ := 0) (r₃ := r₃ * l2n z)
    le_rfl (mul_nonneg hr₃ (l2n_nonneg _))
    (fun h => by
      rw [ha₀ x]
      simp only [Wt, abs_mul, abs_of_nonneg (pathStateLaw_nonneg M u h), abs_wvec, zero_add]
      exact le_rfl)
    (fun h => by rw [hb y, Wt, abs_wvec])
    (fun h => by
      have h2 := colT_le _ (fun _ => (1 : ℝ)) (backward_col_le M u) (d *ᵥ z) h
      have h3 := opn_mulVec hd z
      nlinarith [h2, h3, l2n_nonneg z])
  refine this.trans ?_
  have h1 := hYl x
  have h2 := hYl y
  have hx := l2n_nonneg x
  have hy := l2n_nonneg y
  have hz := l2n_nonneg z
  have hY1 : 0 ≤ l2n (Yᵀ *ᵥ x) := l2n_nonneg _
  have hY2 : 0 ≤ l2n (Yᵀ *ᵥ y) := l2n_nonneg _
  have : r₃ * l2n z * (l2n (Yᵀ *ᵥ x) * l2n (Yᵀ *ᵥ y) + 0 * l2n (Yᵀ *ᵥ y)) ≤
      r₃ * l2n z * ((2 * l2n x) * (2 * l2n y) + 0) := by
    simp only [zero_mul, add_zero]
    gcongr
  calc _ ≤ _ := this
    _ = 4 * r₃ * l2n x * l2n y * l2n z := by ring

end WTensor

end

/-! ### Structured tensor bound -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section StructTensor

variable {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ} (M : TreeHMM V m n) (u : V)
  (Û : V → Matrix (Fin n) (Fin m) ℝ) (W Y : Matrix (Fin m) (Fin m) ℝ)
  (hYdef : Y = Wᵀ * ((Û u)ᵀ * M.O u) * diagonal fun i => √(M.nodeStateLaw u i))
  (hπ : ∀ i, 0 < M.nodeStateLaw u i)

include hYdef hπ in
private lemma Bleg_vec (y : Fin m → ℝ) :
    (M.nodeEmitPath u)ᵀ *ᵥ ((Û u * W) *ᵥ y) = Wt M u Y y := by
  rw [← Matrix.mulVec_mulVec, hYdef]
  exact O2T_vec M u (Û u) W hπ y

include hYdef hπ in
private lemma Cleg_vec (hA : IsUnit ((finsetKron (M.path u) Û)ᵀ * M.forwardMatrix u).det)
    (hC : IsUnit ((finsetKron (M.path u) Û)ᵀ * M.backwardMatrix u).det) (z : Fin m → ℝ) :
    (M.backwardMatrix u)ᵀ *ᵥ ((finsetKron (M.path u) Û * (S3pop M u Û)ᵀ * W) *ᵥ z) =
      Wt M u Y z := by
  have h := congrArg (fun T => T *ᵥ (W *ᵥ z)) (popS3_id M u Û hA hC)
  simp only [← Matrix.mulVec_mulVec] at h ⊢
  rw [h, hYdef]
  exact O2T_vec M u (Û u) W hπ z

include hYdef hπ in
private lemma Aleg_vec (hA : IsUnit ((finsetKron (M.path u) Û)ᵀ * M.forwardMatrix u).det)
    (hC : IsUnit ((finsetKron (M.path u) Û)ᵀ * M.backwardMatrix u).det) (x : Fin m → ℝ) :
    (M.forwardMatrix u)ᵀ *ᵥ ((finsetKron (M.path u) Û * (S1pop M u Û)ᵀ * W) *ᵥ x) =
      fun h => M.pathStateLaw u h * Wt M u Y x h := by
  have h := congrArg (fun T => T *ᵥ (W *ᵥ x)) (popS1_id M u Û hA hC)
  simp only [← Matrix.mulVec_mulVec] at h ⊢
  rw [h]
  have := O2T_vec M u (Û u) W hπ x
  rw [← hYdef] at this
  rw [this]
  funext h'
  rw [Matrix.mulVec_diagonal]
  rfl

include hYdef hπ in
private theorem struct_tensor (hm : 0 < m) (hY2 : IsOpNormLE Y 2) (hUU : ∀ v, (Û v)ᵀ * Û v = 1)
    (hA : IsUnit ((finsetKron (M.path u) Û)ᵀ * M.forwardMatrix u).det)
    (hC : IsUnit ((finsetKron (M.path u) Û)ᵀ * M.backwardMatrix u).det)
    {ε₀ w δ α : ℝ} (hW : IsOpNormLE W w) (S1h S3h : Matrix (Fin m) (M.path u → Fin m) ℝ)
    (p : ObsTriple V n → ℝ)
    (h123 : IsTensorOpNormLE (fun a b c => moment123 p (M.path u) u a b c -
      moment123 M.obsLaw (M.path u) u a b c) ε₀)
    (hÂ : IsOpNormLE (finsetKron (M.path u) Û * S1hᵀ * W) α)
    (hĈ : IsOpNormLE (finsetKron (M.path u) Û * S3hᵀ * W) α)
    (hδ1 : IsOpNormLE (S1h - S1pop M u Û) δ) (hδ3 : IsOpNormLE (S3h - S3pop M u Û) δ) :
    IsTensorOpNormLE (fun a b c =>
      tensorApply (symmetrizedTriple (Û u) (finsetKron (M.path u) Û) S1h S3h
        (moment123 p (M.path u) u)) W W W a b c -
      tensorApply (symmetrizedTriple (Û u) (finsetKron (M.path u) Û) (S1pop M u Û) (S3pop M u Û)
        (moment123 M.obsLaw (M.path u) u)) W W W a b c)
      (ε₀ * α * w * α + (1 * δ * w) * (4 + 2 * (1 * δ * w)) + 4 * (1 * δ * w)) := by
  have hUH := opn_orth (finsetKron_orth (M.path u) Û hUU)
  set UH := finsetKron (M.path u) Û with hUHdef
  have hB : IsOpNormLE (Û u * W) (1 * w) := opn_mul (opn_orth (hUU u)) hW
  have hΔA : IsOpNormLE (UH * S1hᵀ * W - UH * (S1pop M u Û)ᵀ * W) (1 * δ * w) := by
    have e : UH * S1hᵀ * W - UH * (S1pop M u Û)ᵀ * W = UH * (S1h - S1pop M u Û)ᵀ * W := by
      rw [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]
    rw [e]; exact opn_mul3 hUH (opn_transpose hδ1) hW
  have hΔC : IsOpNormLE (UH * S3hᵀ * W - UH * (S3pop M u Û)ᵀ * W) (1 * δ * w) := by
    have e : UH * S3hᵀ * W - UH * (S3pop M u Û)ᵀ * W = UH * (S3h - S3pop M u Û)ᵀ * W := by
      rw [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]
    rw [e]; exact opn_mul3 hUH (opn_transpose hδ3) hW
  unfold symmetrizedTriple
  rw [show ∀ (P : (M.path u → Fin n) → Fin n → (M.path u → Fin n) →
      ℝ) (S1 S3 : Matrix (Fin m) (M.path u → Fin m) ℝ),
      tensorApply (tensorApply P (UH * S1ᵀ) (Û u) (UH * S3ᵀ)) W W W =
        tensorApply P (UH * S1ᵀ * W) (Û u * W) (UH * S3ᵀ * W) from
      fun P S1 S3 => tensorApply_comp _ _ _ _ _ _ _]
  rw [show ∀ (P : (M.path u → Fin n) → Fin n → (M.path u → Fin n) →
      ℝ) (S1 S3 : Matrix (Fin m) (M.path u → Fin m) ℝ),
      tensorApply (tensorApply P (UH * S1ᵀ) (Û u) (UH * S3ᵀ)) W W W =
        tensorApply P (UH * S1ᵀ * W) (Û u * W) (UH * S3ᵀ * W) from
      fun P S1 S3 => tensorApply_comp _ _ _ _ _ _ _]
  have key : (fun a b c =>
      tensorApply (moment123 p (M.path u) u) (UH * S1hᵀ * W) (Û u * W) (UH * S3hᵀ * W) a b c -
      tensorApply (moment123 M.obsLaw (M.path u) u) (UH * (S1pop M u Û)ᵀ * W) (Û u * W)
        (UH * (S3pop M u Û)ᵀ * W) a b c) =
      fun a b c => (tensorApply (fun a b c => moment123 p (M.path u) u a b c -
          moment123 M.obsLaw (M.path u) u a b c) (UH * S1hᵀ * W) (Û u * W) (UH * S3hᵀ * W) a b c +
        tensorApply (moment123 M.obsLaw (M.path u) u)
          (UH * S1hᵀ * W - UH * (S1pop M u Û)ᵀ * W) (Û u * W) (UH * S3hᵀ * W) a b c) +
        tensorApply (moment123 M.obsLaw (M.path u) u) (UH * (S1pop M u Û)ᵀ * W) (Û u * W)
          (UH * S3hᵀ * W - UH * (S3pop M u Û)ᵀ * W) a b c := by
    funext a b c
    rw [tensorApply_sub_P, tensorApply_sub_A, tensorApply_sub_C]
    ring
  rw [key]
  have t1 := tn_apply h123 hÂ hB hĈ
  have t2 := wtensor_A M u hm hπ Y hY2 (UH * S1hᵀ * W - UH * (S1pop M u Û)ᵀ * W) (UH * S3hᵀ * W)
    (UH * (S3pop M u Û)ᵀ * W) (Û u * W) (Bleg_vec M u Û W Y hYdef hπ)
    (Cleg_vec M u Û W Y hYdef hπ hA hC) hΔA hΔC
  have t3 := wtensor_B M u hm hπ Y hY2 (UH * (S1pop M u Û)ᵀ * W) (UH * S3hᵀ * W - UH *
      (S3pop M u Û)ᵀ * W)
    (Û u * W) (Bleg_vec M u Û W Y hYdef hπ) (Aleg_vec M u Û W Y hYdef hπ hA hC) hΔC
  exact tn_mono (tn_add (tn_add t1 t2) t3) (le_of_eq (by ring))

end StructTensor

end

/-! ### Empirical legs and the pair bound -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section HatLegs

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private lemma Bhat_inv {B Bh : Matrix κ κ ℝ} {s ε : ℝ} (hs : 0 < s) (hlow : LowB B s)
    (hd : IsOpNormLE (Bh - B) ε) (hε : ε ≤ s / 2) : IsOpNormLE Bh⁻¹ (2 / s) := by
  have hlowh : LowB Bh (s - ε) := by
    have e : Bh = B + (Bh - B) := by abel
    rw [e]; exact lowB_perturb hlow hd (by linarith)
  have hpos : 0 < s - ε := by linarith
  have h := lowB_inv hlowh hpos
  refine opn_mono h ?_
  rw [div_le_div_iff₀ hpos hs]; linarith

end HatLegs

section HatLegs2

variable {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ} (M : TreeHMM V m n) (u : V)
  (Û : V → Matrix (Fin n) (Fin m) ℝ) (W Y : Matrix (Fin m) (Fin m) ℝ)
  (hYdef : Y = Wᵀ * ((Û u)ᵀ * M.O u) * diagonal fun i => √(M.nodeStateLaw u i))
  (hπ : ∀ i, 0 < M.nodeStateLaw u i) (hm : 0 < m) (hY2 : IsOpNormLE Y 2)
  (hUU : ∀ v, (Û v)ᵀ * Û v = 1)

include hYdef hπ hm hY2 hUU in
private lemma hat_legA (p : ObsTriple V n → ℝ) {a₁ ε₀ w : ℝ} (hW : IsOpNormLE W w)
    (hinv : IsOpNormLE ((finsetKron (M.path u) Û)ᵀ * pathMoment13 p (M.path u) *
      finsetKron (M.path u) Û)⁻¹ a₁)
    (h23 : IsOpNormLE (moment23 p u (M.path u) - moment23 M.obsLaw u (M.path u)) ε₀) :
    IsOpNormLE (finsetKron (M.path u) Û * (symmetrizer1 (Û u) (finsetKron (M.path u) Û)
      (moment23 p u (M.path u)) (pathMoment13 p (M.path u)))ᵀ * W) (a₁ * (2 + ε₀ * w)) := by
  have hUH := opn_orth (finsetKron_orth (M.path u) Û hUU)
  set UH := finsetKron (M.path u) Û with hUHdef
  have hY' : IsOpNormLE (Wᵀ * ((Û u)ᵀ * M.O u) * diagonal fun i => √(M.nodeStateLaw u i)) 2 := by
    rw [← hYdef]; exact hY2
  have hA := legA M u Û W hm hπ hUU hY'
  have e : UH * (symmetrizer1 (Û u) UH (moment23 p u (M.path u)) (pathMoment13 p (M.path u)))ᵀ * W =
      UH * ((UHᵀ * pathMoment13 p (M.path u) * UH)⁻¹)ᵀ *
        (UHᵀ * (moment23 M.obsLaw u (M.path u))ᵀ * Û u * W +
          UHᵀ * (moment23 p u (M.path u) - moment23 M.obsLaw u (M.path u))ᵀ * Û u * W) := by
    unfold symmetrizer1
    simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc, Matrix.transpose_transpose]
    rw [add_sub_cancel]
  rw [e]
  have hΔ : IsOpNormLE (UHᵀ * (moment23 p u (M.path u) - moment23 M.obsLaw u (M.path u))ᵀ *
      Û u * W) (1 * ε₀ * 1 * w) :=
    opn_mul (opn_mul (opn_mul (opn_transpose hUH) (opn_transpose h23))
      (opn_orth (hUU u))) hW
  have := opn_mul (opn_mul hUH (opn_transpose hinv)) (opn_add hA hΔ)
  refine opn_mono this ?_
  nlinarith [hinv.1, h23.1, hW.1]

include hYdef hπ hm hY2 hUU in
private lemma hat_legC (p : ObsTriple V n → ℝ) {a₁ ε₀ w : ℝ} (hW : IsOpNormLE W w)
    (hinv : IsOpNormLE ((finsetKron (M.path u) Û)ᵀ * (pathMoment13 p (M.path u))ᵀ *
      finsetKron (M.path u) Û)⁻¹ a₁)
    (h21 : IsOpNormLE (moment21 p u (M.path u) - moment21 M.obsLaw u (M.path u)) ε₀) :
    IsOpNormLE (finsetKron (M.path u) Û * (symmetrizer3 (Û u) (finsetKron (M.path u) Û)
      (moment21 p u (M.path u)) (pathMoment13 p (M.path u))ᵀ)ᵀ * W) (a₁ * (2 + ε₀ * w)) := by
  have hUH := opn_orth (finsetKron_orth (M.path u) Û hUU)
  set UH := finsetKron (M.path u) Û with hUHdef
  have hY' : IsOpNormLE (Wᵀ * ((Û u)ᵀ * M.O u) * diagonal fun i => √(M.nodeStateLaw u i)) 2 := by
    rw [← hYdef]; exact hY2
  have hB := legB M u Û W hm hπ hUU hY'
  have e : UH * (symmetrizer3 (Û u) UH (moment21 p u (M.path u)) (pathMoment13 p (M.path u))ᵀ)ᵀ *
      W =
      UH * ((UHᵀ * (pathMoment13 p (M.path u))ᵀ * UH)⁻¹)ᵀ *
        (UHᵀ * (moment21 M.obsLaw u (M.path u))ᵀ * Û u * W +
          UHᵀ * (moment21 p u (M.path u) - moment21 M.obsLaw u (M.path u))ᵀ * Û u * W) := by
    unfold symmetrizer3
    simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc, Matrix.transpose_transpose]
    rw [add_sub_cancel]
  rw [e]
  have hΔ : IsOpNormLE (UHᵀ * (moment21 p u (M.path u) - moment21 M.obsLaw u (M.path u))ᵀ *
      Û u * W) (1 * ε₀ * 1 * w) :=
    opn_mul (opn_mul (opn_mul (opn_transpose hUH) (opn_transpose h21))
      (opn_orth (hUU u))) hW
  have := opn_mul (opn_mul hUH (opn_transpose hinv)) (opn_add hB hΔ)
  refine opn_mono this ?_
  nlinarith [hinv.1, h21.1, hW.1]

include hYdef hπ hm hY2 hUU in
private lemma struct_pair (p : ObsTriple V n → ℝ) {s ε₀ w δ : ℝ} (hW : IsOpNormLE W w)
    (S1h : Matrix (Fin m) (M.path u → Fin m) ℝ)
    (hinvpop : IsOpNormLE ((finsetKron (M.path u) Û)ᵀ * pathMoment13 M.obsLaw (M.path u) *
      finsetKron (M.path u) Û)⁻¹ (1 / s))
    (hδ1 : IsOpNormLE (S1h - S1pop M u Û) δ)
    (h12 : IsOpNormLE (moment12 p (M.path u) u - moment12 M.obsLaw (M.path u) u) ε₀) :
    IsOpNormLE (Wᵀ *
        (symmetrizedPair (Û u) (finsetKron (M.path u) Û) S1h (moment12 p (M.path u) u) -
        symmetrizedPair (Û u) (finsetKron (M.path u) Û) (S1pop M u Û)
          (moment12 M.obsLaw (M.path u) u)) * W)
      (w * δ * (2 + 1 * ε₀ * 1 * w + 0) + 1 / s * 2 * (1 * ε₀ * 1 * w)) := by
  have hUH := opn_orth (finsetKron_orth (M.path u) Û hUU)
  set UH := finsetKron (M.path u) Û with hUHdef
  have hY' : IsOpNormLE (Wᵀ * ((Û u)ᵀ * M.O u) * diagonal fun i => √(M.nodeStateLaw u i)) 2 := by
    rw [← hYdef]; exact hY2
  have hA := legA M u Û W hm hπ hUU hY'
  have hC := legC M u Û W hm hπ hUU hY'
  have hΔP : IsOpNormLE (UHᵀ * (moment12 p (M.path u) u - moment12 M.obsLaw (M.path u) u) *
      Û u * W) (1 * ε₀ * 1 * w) :=
    opn_mul (opn_mul (opn_mul (opn_transpose hUH) h12) (opn_orth (hUU u))) hW
  have hP' : IsOpNormLE (UHᵀ * moment12 p (M.path u) u * Û u * W) (2 + 1 * ε₀ * 1 * w) := by
    have e : UHᵀ * moment12 p (M.path u) u * Û u * W =
        UHᵀ * moment12 M.obsLaw (M.path u) u * Û u * W +
          UHᵀ * (moment12 p (M.path u) u - moment12 M.obsLaw (M.path u) u) * Û u * W := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [e]; exact opn_add hC hΔP
  have hS : IsOpNormLE (Wᵀ * S1pop M u Û) (1 / s * 2) := by
    have e : Wᵀ * S1pop M u Û = (((UHᵀ * pathMoment13 M.obsLaw (M.path u) * UH)⁻¹)ᵀ *
        (UHᵀ * (moment23 M.obsLaw u (M.path u))ᵀ * Û u * W))ᵀ := by
      unfold S1pop symmetrizer1
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hUHdef]
    rw [e]
    exact opn_transpose (opn_mul (opn_transpose hinvpop) hA)
  have := pair_white (Û u) UH (S1pop M u Û) S1h (moment12 M.obsLaw (M.path u) u)
    (moment12 p (M.path u) u) W hδ1 hW hP' hS hΔP
  refine opn_mono this ?_
  simp

end HatLegs2

end

/-! ### Structured bounds for the symmetrized moments -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section SymChain2

variable {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ} (M : TreeHMM V m n)

private theorem sym_chain2 (u : V) (p : ObsTriple V n → ℝ) (Û : V → Matrix (Fin n) (Fin m) ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (hm : 0 < m) (hπ : ∀ i, 0 < M.nodeStateLaw u i)
    (hUU : ∀ v, (Û v)ᵀ * Û v = 1)
    (hY2 : IsOpNormLE (Wᵀ * ((Û u)ᵀ * M.O u) * diagonal fun i => √(M.nodeStateLaw u i)) 2)
    (hA : IsUnit ((finsetKron (M.path u) Û)ᵀ * M.forwardMatrix u).det)
    (hC : IsUnit ((finsetKron (M.path u) Û)ᵀ * M.backwardMatrix u).det)
    {s ε₀ w : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hε : ε₀ ≤ s / 2) (hW : IsOpNormLE W w)
    (hlow : LowB ((finsetKron (M.path u) Û)ᵀ * pathMoment13 M.obsLaw (M.path u) *
      finsetKron (M.path u) Û) s)
    (h13 : IsOpNormLE (pathMoment13 p (M.path u) - pathMoment13 M.obsLaw (M.path u)) ε₀)
    (h23 : IsOpNormLE (moment23 p u (M.path u) - moment23 M.obsLaw u (M.path u)) ε₀)
    (h21 : IsOpNormLE (moment21 p u (M.path u) - moment21 M.obsLaw u (M.path u)) ε₀)
    (h12 : IsOpNormLE (moment12 p (M.path u) u - moment12 M.obsLaw (M.path u) u) ε₀)
    (h123 : IsTensorOpNormLE (fun a b c => moment123 p (M.path u) u a b c -
      moment123 M.obsLaw (M.path u) u a b c) ε₀)
    (hP23 : IsOpNormLE (moment23 M.obsLaw u (M.path u)) 1)
    (hP21 : IsOpNormLE (moment21 M.obsLaw u (M.path u)) 1) :
    IsOpNormLE (Wᵀ * (symmetrizedPair (Û u) (finsetKron (M.path u) Û)
        (symmetrizer1 (Û u) (finsetKron (M.path u) Û) (moment23 p u (M.path u))
          (pathMoment13 p (M.path u))) (moment12 p (M.path u) u) -
        (Û u)ᵀ * M.O u * diagonal (M.nodeStateLaw u) * ((Û u)ᵀ * M.O u)ᵀ) * W)
      (w * (4 * ε₀ / s ^ 2) * (2 + 1 * ε₀ * 1 * w + 0) + 1 / s * 2 * (1 * ε₀ * 1 * w)) ∧
    IsTensorOpNormLE (fun a b c =>
      tensorApply (symmetrizedTriple (Û u) (finsetKron (M.path u) Û)
        (symmetrizer1 (Û u) (finsetKron (M.path u) Û) (moment23 p u (M.path u))
          (pathMoment13 p (M.path u)))
        (symmetrizer3 (Û u) (finsetKron (M.path u) Û) (moment21 p u (M.path u))
          (pathMoment13 p (M.path u))ᵀ) (moment123 p (M.path u) u)) W W W a b c -
      tensorApply (tripleProduct ((Û u)ᵀ * M.O u * diagonal (M.nodeStateLaw u))
        ((Û u)ᵀ * M.O u) ((Û u)ᵀ * M.O u)) W W W a b c)
      (ε₀ * (2 / s * (2 + ε₀ * w)) * w * (2 / s * (2 + ε₀ * w)) +
        (1 * (4 * ε₀ / s ^ 2) * w) * (4 + 2 * (1 * (4 * ε₀ / s ^ 2) * w)) +
        4 * (1 * (4 * ε₀ / s ^ 2) * w)) := by
  have hε0 : 0 ≤ ε₀ := h13.1
  set H := M.path u with hH
  set UH := finsetKron H Û with hUHdef
  have hUH : IsOpNormLE UH 1 := opn_orth (finsetKron_orth H Û hUU)
  have hUHt := opn_transpose hUH
  have hUo : IsOpNormLE (Û u) 1 := opn_orth (hUU u)
  -- symmetrizer perturbations
  obtain ⟨hD1, _⟩ := sym_pert (Û u) UH hUo hUH hs hs1 hε hlow h13 h23 hP23
  have hlowT : LowB (UHᵀ * (pathMoment13 M.obsLaw H)ᵀ * UH) s := by
    have := lowB_transpose hlow hs
    have e : (UHᵀ * pathMoment13 M.obsLaw H * UH)ᵀ = UHᵀ * (pathMoment13 M.obsLaw H)ᵀ * UH := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rwa [e] at this
  have h13T : IsOpNormLE ((pathMoment13 p H)ᵀ - (pathMoment13 M.obsLaw H)ᵀ) ε₀ := by
    rw [← Matrix.transpose_sub]; exact opn_transpose h13
  obtain ⟨hD3, _⟩ := sym_pert (Û u) UH hUo hUH hs hs1 hε hlowT h13T h21 hP21
  -- inverses
  have hd13 : IsOpNormLE (UHᵀ * pathMoment13 p H * UH - UHᵀ * pathMoment13 M.obsLaw H * UH) ε₀ := by
    have e : UHᵀ * pathMoment13 p H * UH - UHᵀ * pathMoment13 M.obsLaw H * UH =
        UHᵀ * (pathMoment13 p H - pathMoment13 M.obsLaw H) * UH := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]
    rw [e]
    have := opn_mul3 hUHt h13 hUH
    simpa using this
  have hinv1 := Bhat_inv hs hlow hd13 hε
  have hinv3 : IsOpNormLE ((UHᵀ * (pathMoment13 p H)ᵀ * UH)⁻¹) (2 / s) := by
    have e : UHᵀ * (pathMoment13 p H)ᵀ * UH = (UHᵀ * pathMoment13 p H * UH)ᵀ := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [e, ← Matrix.transpose_nonsing_inv]
    exact opn_transpose hinv1
  have hinvpop : IsOpNormLE ((UHᵀ * pathMoment13 M.obsLaw H * UH)⁻¹) (1 / s) := lowB_inv hlow hs
  -- legs
  have hÂ := hat_legA M u Û W _ rfl hπ hm hY2 hUU p hW hinv1 h23
  have hĈ := hat_legC M u Û W _ rfl hπ hm hY2 hUU p hW hinv3 h21
  rw [← symPair_pop M u Û hA hC, ← symTriple_pop M u Û hA hC]
  constructor
  · have := struct_pair M u Û W _ rfl hπ hm hY2 hUU p hW
      (symmetrizer1 (Û u) UH (moment23 p u H) (pathMoment13 p H)) hinvpop hD1 h12
    exact this
  · have := struct_tensor M u Û W _ rfl hπ hm hY2 hUU hA hC hW
      (symmetrizer1 (Û u) UH (moment23 p u H) (pathMoment13 p H))
      (symmetrizer3 (Û u) UH (moment21 p u H) (pathMoment13 p H)ᵀ) p h123
      hÂ hĈ hD1 hD3
    exact this

end SymChain2

end

/-! ### Algorithm 1 at one node -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Alg1

variable {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ} (M : TreeHMM V m n)

private theorem alg1_node2 (hm : 0 < m) (hn : 0 < n) (u : V)
    (td : (Fin m → Fin m → Fin m → ℝ) → Fin m → Fin m → ℝ) {c₀ C₀ : ℝ} (hc₀ : 0 < c₀)
    (hC₀ : 0 ≤ C₀) (hdec : IsRobustDecomposer td c₀ C₀)
    {σ₁ σ₂ σ₃ πmin ε₀ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hσ₃ : 0 < σ₃) (hπmin : 0 < πmin)
    (hσ₁1 : σ₁ ≤ 1) (hσ₃1 : σ₃ ≤ 1) (hπmin1 : πmin ≤ 1)
    (hO : ∀ v, IsSingularLowerBound (M.O v) m σ₁)
    (hP2 : ∀ v, IsSingularLowerBound (nodeMoment12 M.obsLaw v) m σ₂)
    (hP3 : IsSingularLowerBound (pathMoment13 M.obsLaw (M.path u))
      (Fintype.card (M.path u → Fin m)) σ₃)
    (hπ : ∀ i, πmin ≤ M.nodeStateLaw u i)
    (p : ObsTriple V n → ℝ)
    (hd2 : ∀ v, IsOpNormLE (nodeMoment12 p v - nodeMoment12 M.obsLaw v) ε₀)
    (h13 : IsOpNormLE (pathMoment13 p (M.path u) - pathMoment13 M.obsLaw (M.path u)) ε₀)
    (h23 : IsOpNormLE (moment23 p u (M.path u) - moment23 M.obsLaw u (M.path u)) ε₀)
    (h21 : IsOpNormLE (moment21 p u (M.path u) - moment21 M.obsLaw u (M.path u)) ε₀)
    (h12 : IsOpNormLE (moment12 p (M.path u) u - moment12 M.obsLaw (M.path u) u) ε₀)
    (h123 : IsTensorOpNormLE (fun a b c => moment123 p (M.path u) u a b c -
      moment123 M.obsLaw (M.path u) u a b c) ε₀)
    (hP23 : IsOpNormLE (moment23 M.obsLaw u (M.path u)) 1)
    (hP21 : IsOpNormLE (moment21 M.obsLaw u (M.path u)) 1)
    (hp12 : IsOpNormLE (moment12 p (M.path u) u) 1)
    (hP123 : IsTensorOpNormLE (moment123 M.obsLaw (M.path u) u) 1)
    (Ohat : V → Matrix (Fin n) (Fin m) ℝ) (hOut : M.IsAlgorithmOneOutput td p Ohat)
    (hs₂ : ((M.path u).card : ℝ) * (2 * ε₀ / σ₂) ^ 2 ≤ 1 / 2)
    (hε₃ : ε₀ ≤ σ₃ / 8)
    (hη₂ : qEta2 ε₀ σ₃ ≤ πmin * σ₁ ^ 2 / 16)
    (hQsmall : qQ ε₀ σ₃ σ₁ πmin ≤ 1 / 28)
    (hE1 : qEG2 ε₀ σ₃ σ₁ πmin ≤ c₀ / m)
    (hE2 : C₀ * qEG2 ε₀ σ₃ σ₁ πmin ≤ 1) (hE0 : qEG2 ε₀ σ₃ σ₁ πmin ≤ 1) :
    ∃ σ : Equiv.Perm (Fin m),
      IsOpNormLE (M.O u - (Ohat u).submatrix id σ) (qRhoO2 m C₀ ε₀ σ₂ σ₃ σ₁ πmin) := by
  obtain ⟨Û, hUtop, hW⟩ := hOut
  have hUU : ∀ v, (Û v)ᵀ * Û v = 1 := fun v => (hUtop v).1
  have hε0 : 0 ≤ ε₀ := h13.1
  set H := M.path u with hH
  have hHcard : (1 : ℝ) ≤ H.card := by
    exact_mod_cast Finset.card_pos.2 ⟨u, M.mem_path_self u⟩
  set s₂ := 2 * ε₀ / σ₂ with hs₂def
  have hs₂0 : 0 ≤ s₂ := by positivity
  have hs₂sq : s₂ ^ 2 ≤ 1 / 2 := by nlinarith [sq_nonneg s₂]
  have hs₂1 : s₂ ≤ 1 := by nlinarith [sq_nonneg s₂]
  obtain ⟨Q, Z, hQ, hOQ, hZ, hZl, hres, hΓ⟩ :=
    family_data M hn hσ₁ hσ₂ hO hP2 p Û hd2 hUtop hs₂1
  have hΘl : ∀ v, LowB ((Û v)ᵀ * M.O v) (σ₁ / 2) := by
    intro v
    have h := lowB_mul (hΓ v) (hZl v)
    have e : (Û v)ᵀ * M.O v = (Û v)ᵀ * Q v * Z v := by rw [hOQ v, Matrix.mul_assoc]
    rw [e]
    refine lowB_mono h (by positivity) ?_
    nlinarith
  have hΘu : ∀ v, IsUnit ((Û v)ᵀ * M.O v).det := fun v => lowB_det (hΘl v) (by positivity)
  obtain ⟨hlow, hA, hC⟩ := path_stuff M u Û Q Z hUU hQ hOQ hs₂0 hs₂1 hΓ hs₂ hΘu hσ₃ hP3
  have hs3 : 0 < σ₃ / 4 := by positivity
  obtain ⟨hM2, _⟩ := sym_chain M u p Û hUU hA hC hs3 (by linarith) (by linarith) hlow h13 h23 h21
    h12 h123 hP23 hP21 hp12 hP123
  obtain ⟨W, hWhit, hOhat⟩ := hW u
  have hπ1 : ∀ i, M.nodeStateLaw u i ≤ 1 := fun i => nodeStateLaw_le_one M hm u hπmin hπ i
  have hΘn : IsOpNormLE ((Û u)ᵀ * M.O u) (√(m : ℝ)) := by
    have := opn_mul (opn_transpose (opn_orth (hUU u))) (opn_node_O M u)
    simpa using this
  have hΘlow : LowB ((Û u)ᵀ * M.O u)ᵀ (σ₁ / 2) := lowB_transpose (hΘl u) (by positivity)
  have hwsq : qW πmin σ₁ ^ 2 = 8 / (πmin * σ₁ ^ 2) := by
    unfold qW; rw [Real.sq_sqrt (by positivity)]
  have hηle : qEta2 ε₀ σ₃ ≤ πmin * σ₁ ^ 2 / 16 := hη₂
  have hη0 : 0 ≤ qEta2 ε₀ σ₃ := by unfold qEta2; positivity
  have hpσ : πmin * σ₁ ^ 2 ≤ 1 := by nlinarith [sq_nonneg σ₁, mul_pos hπmin hσ₁]
  have hprel := whiten_prelim ((Û u)ᵀ * M.O u) (M.nodeStateLaw u) (πmin := πmin) (σΘ := σ₁ / 2)
    (T := √(m : ℝ)) (η₂ := qEta2 ε₀ σ₃) (w := qW πmin σ₁) (ω := √((m : ℝ) + 1))
    (symmetrizedPair (Û u) (finsetKron (M.path u) Û)
      (symmetrizer1 (Û u) (finsetKron (M.path u) Û) (moment23 p u (M.path u))
        (pathMoment13 p (M.path u))) (moment12 p (M.path u) u))
    W hπmin hπ hπ1 (by positivity) hΘlow hΘn hWhit hM2 (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (by rw [hwsq]; field_simp; nlinarith)
    (by nlinarith) (by
      rw [Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt (by positivity)]
      linarith)
    (by
      rw [hwsq]
      calc qEta2 ε₀ σ₃ * (8 / (πmin * σ₁ ^ 2)) ≤ (πmin * σ₁ ^ 2 / 16) * (8 / (πmin * σ₁ ^ 2)) :=
            mul_le_mul_of_nonneg_right hηle (by positivity)
        _ = 1 / 2 := by field_simp; norm_num)
  obtain ⟨hWM, hdet, hWn, hWinv, hY2⟩ := hprel
  have hπpos : ∀ i, 0 < M.nodeStateLaw u i := fun i => hπmin.trans_le (hπ i)
  have hwσ : 0 ≤ qW πmin σ₁ := Real.sqrt_nonneg _
  obtain ⟨hΓs, hGs⟩ := sym_chain2 M u p Û W hm hπpos hUU hY2 hA hC hs3 (by linarith) (by linarith)
    hWn hlow h13 h23 h21 h12 h123 hP23 hP21
  have hQ' : ε₀ * qW πmin σ₁ / (σ₃ / 4) ^ 2 ≤ 1 / 28 := hQsmall
  obtain ⟨hγb, hηb⟩ := gam_eta_le hs3 (by linarith) hε0 hwσ hQ'
  have hΓw := opn_mono hΓs (show _ ≤ qGam ε₀ σ₃ σ₁ πmin by unfold qGam qQ; exact hγb)
  have hGw := tn_mono hGs (show _ ≤ qEta ε₀ σ₃ σ₁ πmin by unfold qEta qQ; exact hηb)
  have hrec := recover2 ((Û u)ᵀ * M.O u) (M.nodeStateLaw u) (πmin := πmin)
    (γ := qGam ε₀ σ₃ σ₁ πmin) (η := qEta ε₀ σ₃ σ₁ πmin) (ω := √((m : ℝ) + 1))
    (c₀ := c₀) (C₀ := C₀) (Λ := qLam πmin) (w := qW πmin σ₁) hc₀ hC₀ td hdec
    (symmetrizedPair (Û u) (finsetKron (M.path u) Û)
      (symmetrizer1 (Û u) (finsetKron (M.path u) Û) (moment23 p u (M.path u))
        (pathMoment13 p (M.path u))) (moment12 p (M.path u) u))
    (symmetrizedTriple (Û u) (finsetKron (M.path u) Û)
      (symmetrizer1 (Û u) (finsetKron (M.path u) Û) (moment23 p u (M.path u))
        (pathMoment13 p (M.path u)))
      (symmetrizer3 (Û u) (finsetKron (M.path u) Û) (moment21 p u (M.path u))
        (pathMoment13 p (M.path u))ᵀ) (moment123 p (M.path u) u))
    W hπmin hπ hπ1 hWM hdet hWn hWinv hΓw (by unfold qGam; linarith [show 0 ≤
                                                qQ ε₀ σ₃ σ₁ πmin from by unfold qQ; positivity]) hGw
    (fun i => by
      unfold qLam
      exact inv_anti₀ (Real.sqrt_pos.2 hπmin) (Real.sqrt_le_sqrt (hπ i)))
    (by rw [Fintype.card_fin]; exact hE1) hE2 hE0
  obtain ⟨σ, hσ⟩ := hrec
  refine ⟨σ, ?_⟩
  generalize hDm : decompose td W (symmetrizedTriple (Û u) (finsetKron (M.path u) Û)
      (symmetrizer1 (Û u) (finsetKron (M.path u) Û) (moment23 p u (M.path u))
        (pathMoment13 p (M.path u)))
      (symmetrizer3 (Û u) (finsetKron (M.path u) Û) (moment21 p u (M.path u))
        (pathMoment13 p (M.path u))ᵀ) (moment123 p (M.path u) u)) = Dm at hσ hOhat
  set ρc := √((m : ℝ) + 1) * (qEG2 ε₀ σ₃ σ₁ πmin * (C₀ + 2 + 28 * qLam πmin * C₀) +
    qLam πmin * (4 * qGam ε₀ σ₃ σ₁ πmin)) with hρc
  have hρc0 : 0 ≤ ρc := (l2n_nonneg _).trans (hσ ⟨0, hm⟩)
  have hsub : (Ohat u).submatrix id σ = Û u * Dm.submatrix id σ := by
    rw [hOhat]; ext a i; simp [Matrix.submatrix_apply, Matrix.mul_apply]
  have hcol : IsOpNormLE (Dm.submatrix id σ - (Û u)ᵀ * M.O u) (√(m : ℝ) * ρc) := by
    refine opn_of_frob (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    rw [Finset.sum_comm]
    calc ∑ i, ∑ a, (Dm.submatrix id σ - (Û u)ᵀ * M.O u) a i ^ 2
        ≤ ∑ _i : Fin m, ρc ^ 2 := Finset.sum_le_sum fun i _ => by
          have h1 := hσ i
          have h2 : ∑ a, (Dm.submatrix id σ - (Û u)ᵀ * M.O u) a i ^ 2 = l2n (fun a => Dm a (σ i) -
              ((Û u)ᵀ * M.O u) a i) ^ 2 := by
            rw [l2n_sq]; rfl
          rw [h2]
          exact pow_le_pow_left₀ (l2n_nonneg _) h1 2
      _ = m * ρc ^ 2 := by simp
  have hZn : IsOpNormLE (Z u) (√(m : ℝ)) := by
    rw [isOpNormLE_iff]
    refine ⟨Real.sqrt_nonneg _, fun x => ?_⟩
    rw [hZ u x]
    exact opn_mulVec (opn_node_O M u) x
  have e : M.O u - (Ohat u).submatrix id σ = ((1 - Û u * (Û u)ᵀ) * Q u) * Z u -
      Û u * (Dm.submatrix id σ - (Û u)ᵀ * M.O u) := by
    rw [hsub]
    have h1 : (1 - Û u * (Û u)ᵀ) * Q u * Z u = M.O u - Û u * ((Û u)ᵀ * M.O u) := by
      rw [Matrix.mul_assoc, ← hOQ u, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    rw [h1, Matrix.mul_sub]
    abel
  rw [e]
  have := opn_sub (opn_mul (hres u) hZn) (opn_mul (opn_orth (hUU u)) hcol)
  refine opn_mono this ?_
  unfold qRhoO2 qRhoC2
  have e2 : (2 * ε₀ / σ₂) * √(m : ℝ) + 1 * (√(m : ℝ) * ρc) =
      √(m : ℝ) * (2 * ε₀ / σ₂) + √(m : ℝ) * ρc := by ring
  rw [e2]

end Alg1

end

/-! ### The deterministic theorem -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Det

variable {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ} (M : TreeHMM V m n)

private theorem finite_det2 (hm : 0 < m) (hn : 0 < n)
    (td : (Fin m → Fin m → Fin m → ℝ) → Fin m → Fin m → ℝ) {c₀ C₀ : ℝ} (hc₀ : 0 < c₀)
    (hC₀ : 0 ≤ C₀) (hdec : IsRobustDecomposer td c₀ C₀)
    {σ₁ σ₂ σ₃ πmin ε ε₀ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hσ₃ : 0 < σ₃) (hπmin : 0 < πmin)
    (hσ₁1 : σ₁ ≤ 1) (hσ₃1 : σ₃ ≤ 1) (hπmin1 : πmin ≤ 1) (hε : 0 < ε)
    (hO : ∀ v, IsSingularLowerBound (M.O v) m σ₁)
    (hP2 : ∀ v, IsSingularLowerBound (nodeMoment12 M.obsLaw v) m σ₂)
    (hP3 : ∀ u, IsSingularLowerBound (pathMoment13 M.obsLaw (M.path u))
      (Fintype.card (M.path u → Fin m)) σ₃)
    (hπ : ∀ u i, πmin ≤ M.nodeStateLaw u i)
    (p : ObsTriple V n → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hq0 : ∀ x, 0 ≤ M.obsLaw x) (hq1 : ∑ x, M.obsLaw x = 1) (hGood : Good M p ε₀)
    (hs₂ : ∀ u, ((M.path u).card : ℝ) * (2 * ε₀ / σ₂) ^ 2 ≤ 1 / 2)
    (hε₃ : ε₀ ≤ σ₃ / 8)
    (hη₂ : qEta2 ε₀ σ₃ ≤ πmin * σ₁ ^ 2 / 16)
    (hQsmall : qQ ε₀ σ₃ σ₁ πmin ≤ 1 / 28)
    (hE1 : qEG2 ε₀ σ₃ σ₁ πmin ≤ c₀ / m)
    (hE2 : C₀ * qEG2 ε₀ σ₃ σ₁ πmin ≤ 1) (hE0 : qEG2 ε₀ σ₃ σ₁ πmin ≤ 1)
    (hρ2 : qRhoO2 m C₀ ε₀ σ₂ σ₃ σ₁ πmin ≤ σ₁ / 2)
    (hρ : qRhoO2 m C₀ ε₀ σ₂ σ₃ σ₁ πmin ≤ ε * σ₁ ^ 4 / 28) (hε₀ : ε₀ ≤ ε * σ₁ ^ 3 / 16)
    (Ohat : V → Matrix (Fin n) (Fin m) ℝ) (hOut : M.IsAlgorithmOneOutput td p Ohat) :
    ∃ σ : V → Equiv.Perm (Fin m), ∀ u,
      IsOpNormLE (M.O u - (Ohat u).submatrix id (σ u)) ε ∧
      (u = M.root →
        IsVecNormLE (fun i => rootInitEstimate p (Ohat u) u (σ u i) - M.initLaw u i) ε ∧
        IsOpNormLE ((rootPairEstimate p (Ohat u) u).submatrix (σ u) (σ u) - M.rootPairLaw u) ε) ∧
      ∀ w, M.parent u = some w →
        IsOpNormLE ((initEstimate p (Ohat u) (Ohat w) u w).submatrix (σ u) (σ w) -
          M.initPairLaw u w) ε ∧
        IsTensorOpNormLE (fun i j k => transEstimate p (Ohat u) (Ohat w) u w (σ u i) (σ w j)
          (σ u k) - M.transTripleLaw u w i j k) ε := by
  obtain ⟨gNode, gP13, g23, g21, g12, g123, gPar, gRoot⟩ := hGood
  have hOl : ∀ v, LowB (M.O v) σ₁ := fun v => lowB_of_singular hσ₁.le (hO v)
  have hAlg : ∀ u, ∃ σ : Equiv.Perm (Fin m),
      IsOpNormLE (M.O u - (Ohat u).submatrix id σ) (qRhoO2 m C₀ ε₀ σ₂ σ₃ σ₁ πmin) := by
    intro u
    refine alg1_node2 M hm hn u td hc₀ hC₀ hdec hσ₁ hσ₂ hσ₃ hπmin hσ₁1 hσ₃1 hπmin1 hO hP2 (hP3 u)
      (hπ u) p ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ Ohat hOut (hs₂ u) hε₃ hη₂ hQsmall hE1 hE2 hE0
    · exact fun v => opn_mono (dev_opn (phiNode v) p M.obsLaw _ _ (nodeMoment12_pphi p v)
        (nodeMoment12_pphi M.obsLaw v)) (gNode v)
    · exact opn_mono (dev_opn (phiP13 (M.path u)) p M.obsLaw _ _ (pathMoment13_pphi p _)
        (pathMoment13_pphi M.obsLaw _)) (gP13 u)
    · exact opn_mono (dev_opn (phi23 u (M.path u)) p M.obsLaw _ _ (moment23_pphi p u _)
        (moment23_pphi M.obsLaw u _)) (g23 u)
    · exact opn_mono (dev_opn (phi21 u (M.path u)) p M.obsLaw _ _ (moment21_pphi p u _)
        (moment21_pphi M.obsLaw u _)) (g21 u)
    · exact opn_mono (dev_opn (phi12 (M.path u) u) p M.obsLaw _ _ (moment12_pphi p _ u)
        (moment12_pphi M.obsLaw _ u)) (g12 u)
    · exact tn_mono (dev_tn (phi123 (M.path u) u) p M.obsLaw _ _ (moment123_pphi p _ u)
        (moment123_pphi M.obsLaw _ u)) (g123 u)
    · exact bound_opn (phi23 u (M.path u)) M.obsLaw hq0 hq1 _ (moment23_pphi M.obsLaw u _)
    · exact bound_opn (phi21 u (M.path u)) M.obsLaw hq0 hq1 _ (moment21_pphi M.obsLaw u _)
    · exact bound_opn (phi12 (M.path u) u) p hp0 hp1 _ (moment12_pphi p _ u)
    · exact bound_tn (phi123 (M.path u) u) M.obsLaw hq0 hq1 _ (moment123_pphi M.obsLaw _ u)
  choose σ hσ using hAlg
  refine ⟨σ, fun u => ⟨?_, ?_, ?_⟩⟩
  · refine opn_mono (hσ u) (hρ.trans ?_)
    have h1 : σ₁ ^ 4 ≤ 1 := pow_le_one₀ hσ₁.le hσ₁1
    nlinarith
  · intro _
    refine ⟨rootInit_est M hn hm hσ₁ hσ₁1 hε u (hOl u) p hq0 hq1 (Ohat u) (σ u) (hσ u) hρ2 hρ hε₀
      (gRoot u), ?_⟩
    exact rootPair_est M hn hm hσ₁ hσ₁1 hε u (hOl u) p (Ohat u) (σ u) (hσ u) hρ2 hρ hε₀
      (opn_mono (dev_opn (phiNode u) p M.obsLaw _ _ (nodeMoment12_pphi p u)
        (nodeMoment12_pphi M.obsLaw u)) (gNode u))
      (bound_opn (phiNode u) M.obsLaw hq0 hq1 _ (nodeMoment12_pphi M.obsLaw u))
  · intro w hw
    exact ⟨initPair_est M hn hσ₁ hσ₁1 hε (parent_ne M hw) (hOl u) (hOl w) p hq0 hq1 (Ohat u)
      (Ohat w) (σ u) (σ w) (hσ u) (hσ w) hρ2 hρ hε₀ (gPar u w hw).1,
      trans_est M hn hσ₁ hσ₁1 hε (parent_ne M hw) (hOl u) (hOl w) p hq0 hq1 (Ohat u)
      (Ohat w) (σ u) (σ w) (hσ u) (hσ w) hρ2 hρ hε₀ (gPar u w hw).2⟩

end Det

end

/-! ### Numerical constants -/

section

open Finset
open scoped BigOperators

section Consts

private lemma sqrt8_le : √(8 : ℝ) ≤ 2.83 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

end Consts

section Consts2

end Consts2

section Consts3

private lemma sqrt_mm1_le (m : ℕ) (hm : 1 ≤ m) : √(m : ℝ) * √((m : ℝ) + 1) ≤ 2 * m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [← Real.sqrt_mul (by positivity)]
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

end Consts3

end

/-! ### Constants of the structured bound -/

section

open Finset
open scoped BigOperators

section Consts2

private lemma qW_le {πmin σ₁ : ℝ} (hπ : 0 < πmin) (hσ : 0 < σ₁) :
    qW πmin σ₁ ≤ 3 / (√πmin * σ₁) := by
  have hs : 0 < √πmin := Real.sqrt_pos.2 hπ
  have e : qW πmin σ₁ = √8 * (√πmin * σ₁)⁻¹ := by
    unfold qW
    rw [show (8 : ℝ) / (πmin * σ₁ ^ 2) = 8 * ((√πmin * σ₁)⁻¹) ^ 2 by
      rw [inv_pow, mul_pow, Real.sq_sqrt hπ.le]; field_simp]
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  rw [e, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (sqrt8_le.trans (by norm_num)) (by positivity)

private lemma qQ_le {πmin σ₁ σ₃ ε₀ : ℝ} (hπ : 0 < πmin) (hσ₁ : 0 < σ₁) (hσ₃ : 0 < σ₃) (hε₀ : 0 ≤
    ε₀) :
    qQ ε₀ σ₃ σ₁ πmin ≤ 48 * ε₀ / (σ₃ ^ 2 * σ₁ * √πmin) := by
  have hs : 0 < √πmin := Real.sqrt_pos.2 hπ
  unfold qQ
  have e : ε₀ * qW πmin σ₁ / (σ₃ / 4) ^ 2 = 16 * (ε₀ * qW πmin σ₁) / σ₃ ^ 2 := by
    field_simp; ring
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left (qW_le hπ hσ₁) hε₀
  have h2 : 16 * (ε₀ * qW πmin σ₁) ≤ 16 * (ε₀ * (3 / (√πmin * σ₁))) := by linarith
  calc 16 * (ε₀ * qW πmin σ₁) / σ₃ ^ 2 ≤ 16 * (ε₀ * (3 / (√πmin * σ₁))) / σ₃ ^ 2 :=
        div_le_div_of_nonneg_right h2 (by positivity)
    _ = 48 * ε₀ / (σ₃ ^ 2 * σ₁ * √πmin) := by field_simp; ring

private lemma qQ_nonneg {πmin σ₁ σ₃ ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) : 0 ≤ qQ ε₀ σ₃ σ₁ πmin := by
  unfold qQ qW; positivity

private lemma qLam_ge_one {πmin : ℝ} (hπ : 0 < πmin) (hπ1 : πmin ≤ 1) : 1 ≤ qLam πmin := by
  unfold qLam
  have hs : 0 < √πmin := Real.sqrt_pos.2 hπ
  have hs1 : √πmin ≤ 1 := Real.sqrt_le_one.2 hπ1
  rw [one_le_inv₀ hs]; exact hs1

private lemma qEG2_le_Q {πmin σ₁ σ₃ ε₀ : ℝ} (hπ : 0 < πmin) (hπ1 : πmin ≤ 1) (hε₀ : 0 ≤ ε₀) :
    qEG2 ε₀ σ₃ σ₁ πmin ≤ 468 * qLam πmin * qQ ε₀ σ₃ σ₁ πmin := by
  have hΛ := qLam_ge_one hπ hπ1
  have hQ := qQ_nonneg (πmin := πmin) (σ₁ := σ₁) (σ₃ := σ₃) hε₀
  unfold qEG2 qEta qGam
  nlinarith [mul_nonneg hQ (sub_nonneg.2 hΛ)]

private lemma qEG2_le {πmin σ₁ σ₃ ε₀ : ℝ} (hπ : 0 < πmin) (hπ1 : πmin ≤ 1) (hσ₁ : 0 < σ₁)
    (hσ₃ : 0 < σ₃) (hε₀ : 0 ≤ ε₀) :
    qEG2 ε₀ σ₃ σ₁ πmin ≤ 22464 * ε₀ / (σ₃ ^ 2 * σ₁ * πmin) := by
  have hs : 0 < √πmin := Real.sqrt_pos.2 hπ
  have h1 := qEG2_le_Q (σ₁ := σ₁) (σ₃ := σ₃) hπ hπ1 hε₀
  have h2 := qQ_le hπ hσ₁ hσ₃ hε₀
  have hΛ : 0 ≤ qLam πmin := by unfold qLam; positivity
  refine h1.trans ?_
  have h3 : 468 * qLam πmin * qQ ε₀ σ₃ σ₁ πmin ≤
      468 * qLam πmin * (48 * ε₀ / (σ₃ ^ 2 * σ₁ * √πmin)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  refine h3.trans (le_of_eq ?_)
  unfold qLam
  have : πmin = √πmin * √πmin := (Real.mul_self_sqrt hπ.le).symm
  field_simp
  nlinarith [this]

private lemma poly_aux {Λ C₀ : ℝ} (hΛ : 1 ≤ Λ) (hC₀ : 0 ≤ C₀) :
    (76 + 392 * Λ) * (C₀ + 2 + 28 * Λ * C₀) + Λ * 56 ≤ 13572 * Λ ^ 2 * (C₀ + 1) := by
  have h1 : 0 ≤ Λ - 1 := sub_nonneg.2 hΛ
  nlinarith [mul_nonneg hC₀ h1, mul_nonneg hC₀ (mul_nonneg h1 h1), mul_nonneg h1 h1,
    mul_nonneg hC₀ (mul_nonneg h1 (mul_nonneg h1 h1)), mul_nonneg h1 (mul_nonneg h1 h1)]

private lemma qRhoO2_le {m : ℕ} (hm : 1 ≤ m) {C₀ πmin σ₁ σ₂ σ₃ ε₀ : ℝ} (hC₀ : 0 ≤ C₀) (hπ : 0 <
    πmin)
    (hπ1 : πmin ≤ 1) (hσ₁ : 0 < σ₁) (hσ₃ : 0 < σ₃) (hε₀ : 0 ≤ ε₀) :
    qRhoO2 m C₀ ε₀ σ₂ σ₃ σ₁ πmin ≤ 2 * √(m : ℝ) * ε₀ / σ₂ +
      1303100 * (C₀ + 1) * (m * ε₀ / (σ₃ ^ 2 * σ₁ * (√πmin) ^ 3)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : 0 < √πmin := Real.sqrt_pos.2 hπ
  have hΛ := qLam_ge_one hπ hπ1
  have hQ := qQ_nonneg (πmin := πmin) (σ₁ := σ₁) (σ₃ := σ₃) hε₀
  have hQle := qQ_le hπ hσ₁ hσ₃ hε₀
  set Λ := qLam πmin with hΛdef
  set Q := qQ ε₀ σ₃ σ₁ πmin with hQdef
  have hΛ' : Λ = (√πmin)⁻¹ := rfl
  have hI : qEG2 ε₀ σ₃ σ₁ πmin * (C₀ + 2 + 28 * Λ * C₀) + Λ * (4 * qGam ε₀ σ₃ σ₁ πmin) ≤
      13572 * Λ ^ 2 * Q * (C₀ + 1) := by
    have e : qEG2 ε₀ σ₃ σ₁ πmin * (C₀ + 2 + 28 * Λ * C₀) + Λ * (4 * qGam ε₀ σ₃ σ₁ πmin) =
        Q * ((76 + 392 * Λ) * (C₀ + 2 + 28 * Λ * C₀) + Λ * 56) := by
      unfold qEG2 qEta qGam; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left (poly_aux hΛ hC₀) hQ
    linarith
  have hI0 : 0 ≤ qEG2 ε₀ σ₃ σ₁ πmin * (C₀ + 2 + 28 * Λ * C₀) + Λ * (4 * qGam ε₀ σ₃ σ₁ πmin) := by
    unfold qEG2 qEta qGam
    have : 0 ≤ Λ := by linarith
    positivity
  unfold qRhoO2 qRhoC2
  rw [← hΛdef]
  have hmm := sqrt_mm1_le m hm
  have e1 : √(m : ℝ) * (√((m : ℝ) + 1) * (qEG2 ε₀ σ₃ σ₁ πmin * (C₀ + 2 + 28 * Λ * C₀) +
      Λ * (4 * qGam ε₀ σ₃ σ₁ πmin))) =
      (√(m : ℝ) * √((m : ℝ) + 1)) * (qEG2 ε₀ σ₃ σ₁ πmin * (C₀ + 2 + 28 * Λ * C₀) +
      Λ * (4 * qGam ε₀ σ₃ σ₁ πmin)) := by ring
  rw [e1]
  have h2 : (√(m : ℝ) * √((m : ℝ) + 1)) * (qEG2 ε₀ σ₃ σ₁ πmin * (C₀ + 2 + 28 * Λ * C₀) +
      Λ * (4 * qGam ε₀ σ₃ σ₁ πmin)) ≤ (2 * m) * (13572 * Λ ^ 2 * Q * (C₀ + 1)) :=
    mul_le_mul hmm hI hI0 (by positivity)
  have h3 : Λ ^ 2 * Q ≤ 48 * ε₀ / (σ₃ ^ 2 * σ₁ * (√πmin) ^ 3) := by
    have h := mul_le_mul_of_nonneg_left hQle (sq_nonneg Λ)
    refine h.trans (le_of_eq ?_)
    rw [hΛ']
    field_simp
  have h4 : (2 * m) * (13572 * Λ ^ 2 * Q * (C₀ + 1)) ≤
      1303100 * (C₀ + 1) * (m * ε₀ / (σ₃ ^ 2 * σ₁ * (√πmin) ^ 3)) := by
    have hC1 : 0 ≤ C₀ + 1 := by linarith
    have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (2 * (m : ℝ)) * 13572 * (C₀ + 1) by
        positivity)
    have e2 : (2 * (m : ℝ)) * (13572 * Λ ^ 2 * Q * (C₀ + 1)) =
        (2 * (m : ℝ)) * 13572 * (C₀ + 1) * (Λ ^ 2 * Q) := by ring
    rw [e2]
    refine h5.trans ?_
    have e3 : (2 * (m : ℝ)) * 13572 * (C₀ + 1) * (48 * ε₀ / (σ₃ ^ 2 * σ₁ * (√πmin) ^ 3)) =
        1302912 * (C₀ + 1) * (m * ε₀ / (σ₃ ^ 2 * σ₁ * (√πmin) ^ 3)) := by ring
    rw [e3]
    have hz : 0 ≤ (C₀ + 1) * (m * ε₀ / (σ₃ ^ 2 * σ₁ * (√πmin) ^ 3)) := by positivity
    nlinarith
  have e4 : √(m : ℝ) * (2 * ε₀ / σ₂) = 2 * √(m : ℝ) * ε₀ / σ₂ := by ring
  rw [e4]
  linarith

end Consts2

end

/-! ### Arithmetic of the sample size -/

section

open Finset
open scoped BigOperators

section Regime

private lemma c2_lem {D : ℕ} (hD : 1 ≤ D) {a σ₂ σ₃ ε₀ : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 /
    10) (hσ₂ : 0 < σ₂)
    (_hσ₂1 : σ₂ ≤ 1) (hσ₃ : 0 < σ₃) (hσ₃1 : σ₃ ≤ 1) (hε₀ : 0 ≤ ε₀) (T1 : ε₀ ≤ a * σ₂ * σ₃ / D) :
    (D : ℝ) * (2 * ε₀ / σ₂) ^ 2 ≤ 1 / 2 := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have h1 : D * ε₀ ≤ a * σ₂ * σ₃ := by
    rw [le_div_iff₀ hD0] at T1; linarith [mul_comm ε₀ (D : ℝ)]
  have h2 : (D * ε₀) ^ 2 ≤ (a * σ₂ * σ₃) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (D : ℝ) * ε₀ ^ 2 ≤ (D * ε₀) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg ε₀)
  have h4 : (a * σ₂ * σ₃) ^ 2 ≤ (a * σ₂) ^ 2 := by
    have e1 : (a * σ₂ * σ₃) ^ 2 = (a * σ₂) ^ 2 * σ₃ ^ 2 := by ring
    rw [e1]
    have : σ₃ ^ 2 ≤ 1 := pow_le_one₀ hσ₃.le hσ₃1
    nlinarith [sq_nonneg (a * σ₂)]
  have h5 : (D : ℝ) * ε₀ ^ 2 ≤ (a * σ₂) ^ 2 := (h3.trans h2).trans h4
  have e : (D : ℝ) * (2 * ε₀ / σ₂) ^ 2 = 4 * (D * ε₀ ^ 2) / σ₂ ^ 2 := by
    field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]
  have h6 : 4 * ((D : ℝ) * ε₀ ^ 2) ≤ 4 * (a * σ₂) ^ 2 := by linarith
  have h7 : a ^ 2 ≤ 1 / 100 := by nlinarith
  calc 4 * ((D : ℝ) * ε₀ ^ 2) ≤ 4 * (a * σ₂) ^ 2 := h6
    _ = 4 * a ^ 2 * σ₂ ^ 2 := by ring
    _ ≤ 1 / 2 * σ₂ ^ 2 := by
        have : 4 * a ^ 2 ≤ 1 / 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right this (sq_nonneg σ₂)

private lemma c3_lem {m : ℕ} (hm : 1 ≤ m) {a σ₁ σ₃ s ε₀ : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2000)
    (hσ₁ : 0 < σ₁) (hσ₁1 : σ₁ ≤ 1) (hσ₃ : 0 < σ₃) (hσ₃1 : σ₃ ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1)
    (T3 : ε₀ ≤ a * σ₁ ^ 3 * σ₃ ^ 3 * s ^ 3 / m) :
    7 * ε₀ / (σ₃ / 4) ^ 2 ≤ s ^ 2 * σ₁ ^ 2 / 16 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have e : 7 * ε₀ / (σ₃ / 4) ^ 2 = 112 * ε₀ / σ₃ ^ 2 := by field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]
  have h1 : ε₀ ≤ a * σ₁ ^ 3 * σ₃ ^ 3 * s ^ 3 := by
    refine T3.trans ?_
    rw [div_le_iff₀ hm0]
    have : 0 ≤ a * σ₁ ^ 3 * σ₃ ^ 3 * s ^ 3 := by positivity
    nlinarith
  have h2 : 112 * ε₀ ≤ 112 * (a * σ₁ ^ 3 * σ₃ ^ 3 * s ^ 3) := by linarith
  have h3 : a * σ₁ ^ 3 * σ₃ ^ 3 * s ^ 3 ≤ a * σ₁ ^ 2 * σ₃ ^ 2 * s ^ 2 := by
    have a1 : σ₁ ^ 3 ≤ σ₁ ^ 2 := pow_le_pow_of_le_one hσ₁.le hσ₁1 (by norm_num)
    have a2 : σ₃ ^ 3 ≤ σ₃ ^ 2 := pow_le_pow_of_le_one hσ₃.le hσ₃1 (by norm_num)
    have a3 : s ^ 3 ≤ s ^ 2 := pow_le_pow_of_le_one hs.le hs1 (by norm_num)
    gcongr
  have h4 : 112 * (a * σ₁ ^ 2 * σ₃ ^ 2 * s ^ 2) ≤ s ^ 2 * σ₁ ^ 2 / 16 * σ₃ ^ 2 := by
    have : 112 * a ≤ 1 / 16 := by linarith
    have hp : 0 ≤ σ₁ ^ 2 * σ₃ ^ 2 * s ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this hp]
  linarith

private lemma c4_lem {m : ℕ} (hm : 1 ≤ m) {a c₀ C₀ G : ℝ} (hC₀ : 0 ≤ C₀) (ha0 : 0 ≤ a)
    (ha1 : a * (2 * 10 ^ 8 * (C₀ + 1)) ≤ c₀) (ha2 : a * (2 * 10 ^ 8 * (C₀ + 1)) ≤ 1)
    (hG : G ≤ 73664 * a / m) : G ≤ c₀ / m ∧ C₀ * G ≤ 1 ∧ G ≤ 1 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hsmall : 73664 * a ≤ a * (2 * 10 ^ 8 * (C₀ + 1)) := by nlinarith [mul_nonneg ha0 hC₀]
  have hd : 73664 * a / m ≤ 73664 * a := div_le_self (by positivity) hm'
  refine ⟨hG.trans ?_, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (by linarith) hm0.le
  · have h1 : C₀ * G ≤ C₀ * (73664 * a) :=
      mul_le_mul_of_nonneg_left (hG.trans hd) hC₀
    nlinarith [mul_nonneg hC₀ ha0]
  · linarith

private lemma c6_lem {m : ℕ} (hm : 1 ≤ m) {a ε σ₁ σ₂ ε₀ : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 /
    16) (hε : 0 < ε)
    (hσ₁ : 0 < σ₁) (hσ₁1 : σ₁ ≤ 1) (_hσ₂ : 0 < σ₂) (hσ₂1 : σ₂ ≤ 1)
    (T4 : ε₀ ≤ a * ε * σ₂ * σ₁ ^ 4 / √(m : ℝ)) : ε₀ ≤ ε * σ₁ ^ 3 / 16 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsm : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsm1 : 1 ≤ √(m : ℝ) := by rw [Real.one_le_sqrt]; exact hm'
  refine T4.trans ?_
  rw [div_le_iff₀ hsm]
  have a1 : σ₁ ^ 4 ≤ σ₁ ^ 3 := pow_le_pow_of_le_one hσ₁.le hσ₁1 (by norm_num)
  have hae : 0 ≤ a * ε := by positivity
  have h1 : a * ε * σ₂ * σ₁ ^ 4 ≤ a * ε * σ₁ ^ 3 := by
    calc a * ε * σ₂ * σ₁ ^ 4 ≤ a * ε * 1 * σ₁ ^ 3 := by gcongr
      _ = a * ε * σ₁ ^ 3 := by ring
  have h2 : a * ε * σ₁ ^ 3 ≤ ε * σ₁ ^ 3 / 16 := by
    have hp : 0 ≤ ε * σ₁ ^ 3 := by positivity
    calc a * ε * σ₁ ^ 3 = (ε * σ₁ ^ 3) * a := by ring
      _ ≤ (ε * σ₁ ^ 3) * (1 / 16) := mul_le_mul_of_nonneg_left ha hp
      _ = ε * σ₁ ^ 3 / 16 := by ring
  have hp : 0 ≤ ε * σ₁ ^ 3 / 16 := by positivity
  calc a * ε * σ₂ * σ₁ ^ 4 ≤ ε * σ₁ ^ 3 / 16 := h1.trans h2
    _ = ε * σ₁ ^ 3 / 16 * 1 := by ring
    _ ≤ ε * σ₁ ^ 3 / 16 * √(m : ℝ) := mul_le_mul_of_nonneg_left hsm1 hp

end Regime

end

/-! ### Arithmetic of the structured bound -/

section

open Finset
open scoped BigOperators

section Regime2

private lemma zterm_A {m : ℕ} (hm : 1 ≤ m) {a σ₁ σ₃ p ε₀ : ℝ} (ha0 : 0 ≤ a) (hσ₁ : 0 <
    σ₁) (hσ₁1 : σ₁ ≤ 1)
    (hσ₃ : 0 < σ₃) (hσ₃1 : σ₃ ≤ 1) (hp : 0 < p)
    (T3 : ε₀ ≤ a * σ₁ ^ 3 * σ₃ ^ 3 * p ^ 3 / m) :
    m * ε₀ / (σ₃ ^ 2 * σ₁ * p ^ 3) ≤ a * σ₁ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ (by positivity)]
  have h1 : m * ε₀ ≤ a * σ₁ ^ 3 * σ₃ ^ 3 * p ^ 3 := by
    rw [le_div_iff₀ hm0] at T3; linarith
  have h2 : a * σ₁ ^ 3 * σ₃ ^ 3 * p ^ 3 = a * σ₁ * (σ₃ ^ 2 * σ₁ * p ^ 3) * (σ₁ * σ₃) := by ring
  have h3 : σ₁ * σ₃ ≤ 1 := by nlinarith
  have h4 : 0 ≤ a * σ₁ * (σ₃ ^ 2 * σ₁ * p ^ 3) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

private lemma zterm_B {m : ℕ} (hm : 1 ≤ m) {a ε σ₁ σ₃ p ε₀ : ℝ} (ha0 : 0 ≤ a) (hε : 0 <
    ε) (hσ₁ : 0 < σ₁)
    (hσ₁1 : σ₁ ≤ 1) (hσ₃ : 0 < σ₃) (hσ₃1 : σ₃ ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1)
    (T5 : ε₀ ≤ a * ε * σ₃ ^ 3 * σ₁ ^ 7 * p ^ 4 / m) :
    m * ε₀ / (σ₃ ^ 2 * σ₁ * p ^ 3) ≤ a * ε * σ₁ ^ 4 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ (by positivity)]
  have h1 : m * ε₀ ≤ a * ε * σ₃ ^ 3 * σ₁ ^ 7 * p ^ 4 := by
    rw [le_div_iff₀ hm0] at T5; linarith
  have h2 : a * ε * σ₃ ^ 3 * σ₁ ^ 7 * p ^ 4 =
      a * ε * σ₁ ^ 4 * (σ₃ ^ 2 * σ₁ * p ^ 3) * (σ₃ * σ₁ ^ 2 * p) := by ring
  have h3 : σ₃ * σ₁ ^ 2 * p ≤ 1 := by
    have : σ₁ ^ 2 ≤ 1 := pow_le_one₀ hσ₁.le hσ₁1
    calc σ₃ * σ₁ ^ 2 * p ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by norm_num
  have h4 : 0 ≤ a * ε * σ₁ ^ 4 * (σ₃ ^ 2 * σ₁ * p ^ 3) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

private lemma Qterm {m : ℕ} (hm : 1 ≤ m) {a σ₁ σ₃ p ε₀ : ℝ} (ha0 : 0 ≤ a) (hσ₁ : 0 < σ₁)
    (hσ₁1 : σ₁ ≤ 1) (hσ₃ : 0 < σ₃) (hσ₃1 : σ₃ ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1)
    (T3 : ε₀ ≤ a * σ₁ ^ 3 * σ₃ ^ 3 * p ^ 3 / m) :
    48 * ε₀ / (σ₃ ^ 2 * σ₁ * p) ≤ 48 * a := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  rw [div_le_iff₀ (by positivity)]
  have h1 : ε₀ ≤ a * σ₁ ^ 3 * σ₃ ^ 3 * p ^ 3 := by
    refine T3.trans ?_
    rw [div_le_iff₀ hm0]
    have : 0 ≤ a * σ₁ ^ 3 * σ₃ ^ 3 * p ^ 3 := by positivity
    nlinarith
  have h2 : a * σ₁ ^ 3 * σ₃ ^ 3 * p ^ 3 = a * (σ₃ ^ 2 * σ₁ * p) * (σ₁ ^ 2 * σ₃ * p ^ 2) := by ring
  have h3 : σ₁ ^ 2 * σ₃ * p ^ 2 ≤ 1 := by
    have a1 : σ₁ ^ 2 ≤ 1 := pow_le_one₀ hσ₁.le hσ₁1
    have a2 : p ^ 2 ≤ 1 := pow_le_one₀ hp.le hp1
    calc σ₁ ^ 2 * σ₃ * p ^ 2 ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by norm_num
  have h4 : 0 ≤ a * (σ₃ ^ 2 * σ₁ * p) := by positivity
  have h5 := mul_le_mul_of_nonneg_left h3 h4
  nlinarith

private lemma EGterm {m : ℕ} (hm : 1 ≤ m) {a σ₁ σ₃ p ε₀ : ℝ} (ha0 : 0 ≤ a) (hσ₁ : 0 < σ₁)
    (hσ₁1 : σ₁ ≤ 1) (hσ₃ : 0 < σ₃) (hσ₃1 : σ₃ ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1)
    (T3 : ε₀ ≤ a * σ₁ ^ 3 * σ₃ ^ 3 * p ^ 3 / m) :
    22464 * ε₀ / (σ₃ ^ 2 * σ₁ * p ^ 2) ≤ 22464 * a / m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  rw [div_le_div_iff₀ (by positivity) hm0]
  have h1 : m * ε₀ ≤ a * σ₁ ^ 3 * σ₃ ^ 3 * p ^ 3 := by
    rw [le_div_iff₀ hm0] at T3; linarith
  have h2 : a * σ₁ ^ 3 * σ₃ ^ 3 * p ^ 3 = a * (σ₃ ^ 2 * σ₁ * p ^ 2) * (σ₁ ^ 2 * σ₃ * p) := by ring
  have h3 : σ₁ ^ 2 * σ₃ * p ≤ 1 := by
    have a1 : σ₁ ^ 2 ≤ 1 := pow_le_one₀ hσ₁.le hσ₁1
    calc σ₁ ^ 2 * σ₃ * p ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by norm_num
  have h4 : 0 ≤ a * (σ₃ ^ 2 * σ₁ * p ^ 2) := by positivity
  have h5 := mul_le_mul_of_nonneg_left h3 h4
  nlinarith

private lemma rho_aux {ρ U Z a x C : ℝ} (hx : 0 ≤ x) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hU : U ≤ 2 * (a * x)) (hZ : Z ≤ a * x) (haC : (C + 1) * a ≤ 1 / (2 * 10 ^ 8))
    (hρ : ρ ≤ U + 1303100 * (C + 1) * Z) : ρ ≤ x / 100 := by
  have h1 : 1303100 * (C + 1) * Z ≤ 1303100 * (C + 1) * (a * x) :=
    mul_le_mul_of_nonneg_left hZ (by positivity)
  have h2 : a * x ≤ (C + 1) * a * x := by
    have : 0 ≤ a * x := mul_nonneg ha hx
    nlinarith
  have h3 : (C + 1) * a * x ≤ 1 / (2 * 10 ^ 8) * x := mul_le_mul_of_nonneg_right haC hx
  have e : 1303100 * (C + 1) * (a * x) = 1303100 * ((C + 1) * a * x) := by ring
  rw [e] at h1
  have : x / 100 - 1 / (2 * 10 ^ 8) * x * 1303102 ≥ 0 := by nlinarith
  nlinarith

private lemma sqrt_term {s ε₀ σ₂ X : ℝ} (hs : 0 < s) (hσ₂ : 0 < σ₂) (h : ε₀ ≤ X * σ₂ / s) :
    2 * s * ε₀ / σ₂ ≤ 2 * X := by
  rw [le_div_iff₀ hs] at h
  rw [div_le_iff₀ hσ₂]
  linarith

private lemma reg_ineqs2 {m D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D) {c₀ C₀ σ₁ σ₂ σ₃ πmin ε ε₀ a : ℝ}
    (_hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hσ₃ : 0 < σ₃) (hπ : 0 < πmin)
    (hσ₁1 : σ₁ ≤ 1) (hσ₂1 : σ₂ ≤ 1) (hσ₃1 : σ₃ ≤ 1) (hπ1 : πmin ≤ 1) (hε : 0 < ε)
    (ha0 : 0 ≤ a) (ha1 : a * (2 * 10 ^ 8 * (C₀ + 1)) ≤ c₀)
    (ha2 : a * (2 * 10 ^ 8 * (C₀ + 1)) ≤ 1) (hε₀ : 0 ≤ ε₀)
    (T1 : ε₀ ≤ a * σ₂ * σ₃ / D)
    (T2 : ε₀ ≤ a * σ₁ * σ₂ / √(m : ℝ))
    (T3 : ε₀ ≤ a * σ₁ ^ 3 * σ₃ ^ 3 * (√πmin) ^ 3 / m)
    (T4 : ε₀ ≤ a * ε * σ₂ * σ₁ ^ 4 / √(m : ℝ))
    (T5 : ε₀ ≤ a * ε * σ₃ ^ 3 * σ₁ ^ 7 * (√πmin) ^ 4 / m) :
    ε₀ ≤ σ₃ / 8 ∧ (D : ℝ) * (2 * ε₀ / σ₂) ^ 2 ≤ 1 / 2 ∧ qEta2 ε₀ σ₃ ≤ πmin * σ₁ ^ 2 / 16 ∧
      qQ ε₀ σ₃ σ₁ πmin ≤ 1 / 28 ∧
      qEG2 ε₀ σ₃ σ₁ πmin ≤ c₀ / m ∧ C₀ * qEG2 ε₀ σ₃ σ₁ πmin ≤ 1 ∧ qEG2 ε₀ σ₃ σ₁ πmin ≤ 1 ∧
      qRhoO2 m C₀ ε₀ σ₂ σ₃ σ₁ πmin ≤ σ₁ / 2 ∧ qRhoO2 m C₀ ε₀ σ₂ σ₃ σ₁ πmin ≤ ε * σ₁ ^ 4 / 28 ∧
      ε₀ ≤ ε * σ₁ ^ 3 / 16 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hs : 0 < √πmin := Real.sqrt_pos.2 hπ
  have hs1 : √πmin ≤ 1 := Real.sqrt_le_one.2 hπ1
  have hsm : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm0
  have hsm1 : 1 ≤ √(m : ℝ) := by rw [Real.one_le_sqrt]; exact hm'
  have hK : 1 ≤ 2 * 10 ^ 8 * (C₀ + 1) := by nlinarith
  have ha_small : a ≤ 1 / (2 * 10 ^ 8) := by
    have : a * (2 * 10 ^ 8) ≤ a * (2 * 10 ^ 8 * (C₀ + 1)) := by nlinarith
    rw [le_div_iff₀ (by norm_num)]; linarith
  have ha10 : a ≤ 1 / 10 := by linarith [show (1 : ℝ) / (2 * 10 ^ 8) ≤ 1 / 10 by norm_num]
  have ha2000 : a ≤ 1 / 2000 := by linarith [show (1 : ℝ) / (2 * 10 ^ 8) ≤ 1 / 2000 by norm_num]
  have haC : a * (C₀ + 1) ≤ 1 / (2 * 10 ^ 8) := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  have c1 : ε₀ ≤ σ₃ / 8 := by
    refine T1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h1 : a * σ₂ * σ₃ ≤ a * 1 * σ₃ := by gcongr
    have h2 : a * 1 * σ₃ ≤ σ₃ / 8 * D := by
      have : a ≤ 1 / 8 := by linarith
      nlinarith [mul_nonneg hσ₃.le (sub_nonneg.2 hD')]
    linarith
  have c2 := c2_lem hD ha0 ha10 hσ₂ hσ₂1 hσ₃ hσ₃1 hε₀ T1
  have c3 : qEta2 ε₀ σ₃ ≤ πmin * σ₁ ^ 2 / 16 := by
    have := c3_lem hm ha0 ha2000 hσ₁ hσ₁1 hσ₃ hσ₃1 hs hs1 T3
    unfold qEta2
    have e : πmin * σ₁ ^ 2 / 16 = (√πmin) ^ 2 * σ₁ ^ 2 / 16 := by rw [Real.sq_sqrt hπ.le]
    rw [e]
    exact this
  have hpsq : (√πmin) ^ 2 = πmin := Real.sq_sqrt hπ.le
  have hEG := qEG2_le hπ hπ1 hσ₁ hσ₃ hε₀
  have hEG1 : qEG2 ε₀ σ₃ σ₁ πmin ≤ 73664 * a / m := by
    refine hEG.trans ?_
    have h := EGterm hm ha0 hσ₁ hσ₁1 hσ₃ hσ₃1 hs hs1 T3
    rw [hpsq] at h
    refine h.trans ?_
    have : 0 ≤ a / m := by positivity
    calc 22464 * a / m = 22464 * (a / m) := by ring
      _ ≤ 73664 * (a / m) := by nlinarith
      _ = 73664 * a / m := by ring
  obtain ⟨c4a, c4b, c4c⟩ := c4_lem hm hC₀ ha0 ha1 ha2 hEG1
  -- Q small
  have hQ28 : qQ ε₀ σ₃ σ₁ πmin ≤ 1 / 28 := by
    refine (qQ_le hπ hσ₁ hσ₃ hε₀).trans ?_
    have h := Qterm hm ha0 hσ₁ hσ₁1 hσ₃ hσ₃1 hs hs1 T3
    linarith
  -- rho
  have hρ := qRhoO2_le (σ₂ := σ₂) hm hC₀ hπ hπ1 hσ₁ hσ₃ hε₀
  have hA2 : 2 * √(m : ℝ) * ε₀ / σ₂ ≤ 2 * (a * σ₁) := sqrt_term hsm hσ₂ T2
  have hB2 : 2 * √(m : ℝ) * ε₀ / σ₂ ≤ 2 * (a * ε * σ₁ ^ 4) := by
    have e : a * ε * σ₂ * σ₁ ^ 4 = (a * ε * σ₁ ^ 4) * σ₂ := by ring
    rw [e] at T4
    exact sqrt_term hsm hσ₂ T4
  have hZA := zterm_A hm ha0 hσ₁ hσ₁1 hσ₃ hσ₃1 hs T3
  have hZB := zterm_B hm ha0 hε hσ₁ hσ₁1 hσ₃ hσ₃1 hs hs1 T5
  have hC1 : 0 ≤ C₀ + 1 := by linarith
  have h2 : (C₀ + 1) * a ≤ 1 / (2 * 10 ^ 8) := by linarith
  have hρA : qRhoO2 m C₀ ε₀ σ₂ σ₃ σ₁ πmin ≤ σ₁ / 2 := by
    have := rho_aux (ρ := qRhoO2 m C₀ ε₀ σ₂ σ₃ σ₁ πmin) (x := σ₁) hσ₁.le hC₀ ha0 hA2 hZA h2 hρ
    linarith
  have hρB : qRhoO2 m C₀ ε₀ σ₂ σ₃ σ₁ πmin ≤ ε * σ₁ ^ 4 / 28 := by
    have hp : 0 ≤ ε * σ₁ ^ 4 := by positivity
    have hB2' : 2 * √(m : ℝ) * ε₀ / σ₂ ≤ 2 * (a * (ε * σ₁ ^ 4)) := by
      refine hB2.trans (le_of_eq ?_); ring
    have hZB' : m * ε₀ / (σ₃ ^ 2 * σ₁ * (√πmin) ^ 3) ≤ a * (ε * σ₁ ^ 4) := by
      refine hZB.trans (le_of_eq ?_); ring
    have := rho_aux (ρ := qRhoO2 m C₀ ε₀ σ₂ σ₃ σ₁ πmin) (x := ε * σ₁ ^ 4) hp hC₀ ha0 hB2' hZB' h2 hρ
    linarith
  have c6 := c6_lem hm ha0 (by linarith) hε hσ₁ hσ₁1 hσ₂ hσ₂1 T4
  exact ⟨c1, c2, c3, hQ28, c4a, c4b, c4c, hρA, hρB, c6⟩

end Regime2

end

/-! ### The empirical law as a feature average -/

section

open Finset Matrix
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Bridge

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

private lemma empLaw_pphi {Z : Type*} [DecidableEq Z] (φ : ObsTriple V n → Z)
    (X : ℕ → ObsTriple V n) (N : ℕ) (z : Z) :
    pphi (empiricalLaw X N) φ z = emp φ (fun i : Fin N => X i) z := by
  unfold pphi empiricalLaw emp
  have h1 : ∀ x : ObsTriple V n, (((Finset.range N).filter fun i => X i = x).card : ℝ) =
      ∑ i ∈ Finset.range N, (if X i = x then (1 : ℝ) else 0) := by
    intro x
    rw [Finset.sum_boole]
  simp only [h1]
  have h2 : ∑ x : ObsTriple V n, (if φ x = z then (∑ i ∈ Finset.range N,
      (if X i = x then (1 : ℝ) else 0)) /
      (N : ℝ) else 0) = ∑ i ∈ Finset.range N, (if φ (X i) = z then (1 : ℝ) else 0) / N := by
    have : ∀ x : ObsTriple V n, (if φ x = z then (∑ i ∈ Finset.range N,
        (if X i = x then (1 : ℝ) else 0)) /
        (N : ℝ) else 0) = ∑ i ∈ Finset.range N, (if φ x = z then (if X i = x then (1 : ℝ) else 0) /
            N else 0) := by
      intro x
      by_cases h : φ x = z
      · rw [ite_eq_left h, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by rw [ite_eq_left h]
      · rw [ite_eq_right h]
        exact (Finset.sum_eq_zero fun i _ => by rw [ite_eq_right h]).symm
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : φ (X i) = z
    · rw [ite_eq_left h, Finset.sum_eq_single (X i)]
      · rw [ite_eq_left h, ite_eq_left rfl]
      · intro x _ hx
        by_cases hx2 : φ x = z
        · rw [ite_eq_left hx2, ite_eq_right (Ne.symm hx)]; simp
        · rw [ite_eq_right hx2]
      · intro hh; exact absurd (Finset.mem_univ _) hh
    · rw [ite_eq_right h, zero_div]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx2 : φ x = z
      · rw [ite_eq_left hx2]
        by_cases hx : X i = x
        · exfalso; apply h; rw [hx]; exact hx2
        · rw [ite_eq_right hx]; simp
      · rw [ite_eq_right hx2]
  rw [h2, Finset.sum_range (fun i => (if φ (X i) = z then (1 : ℝ) else 0) / N)]
  rw [← Finset.sum_div]

end Bridge

end

/-! ### Bounds for the families of features -/

section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Union

variable {Y : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma fam_bound {ι : Type} [Fintype ι] {Z : ι → Type} [∀ i, Fintype (Z i)]
    [∀ i, DecidableEq (Z i)] (X : ℕ → Ω → Y) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (p : Y → ℝ) (hlaw : ∀ i x, P.real {ω | X i ω = x} = p x)
    (φ : ∀ i, Y → Z i) {N : ℕ} (hN : 0 < N) {δ' : ℝ} (hδ : 0 < δ') (hδ1 : δ' ≤ 1) :
    P.real {ω | ∃ i, (1 + √(Real.log (1 / δ'))) / √N ≤
        fdev p (φ i) (fun k : Fin N => X k ω)} ≤ Fintype.card ι * δ' := by
  have hset : {ω | ∃ i, (1 + √(Real.log (1 / δ'))) / √N ≤ fdev p (φ i) (fun k : Fin N => X k ω)} =
      ⋃ i, {ω | (1 + √(Real.log (1 / δ'))) / √N ≤ fdev p (φ i) (fun k : Fin N => X k ω)} := by
    ext ω; simp
  rw [hset]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc ∑ i, P.real {ω | (1 + √(Real.log (1 / δ'))) / √N ≤ fdev p (φ i) (fun k : Fin N => X k ω)}
      ≤ ∑ _i : ι, δ' := Finset.sum_le_sum fun i _ => conc_prob X hX hind p hlaw (φ i) hN hδ hδ1
    _ = Fintype.card ι * δ' := by simp

end Union

end

/-! ### The union bound -/

section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section GoodProb

variable {V : Type} [Fintype V] [DecidableEq V] {m n : ℕ} (M : TreeHMM V m n)
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [MeasurableSpace Ω] in
private lemma fdev_eq {Z : Type} [Fintype Z] [DecidableEq Z] (φ : ObsTriple V n → Z) (X : ℕ → Ω →
    ObsTriple V n)
    (N : ℕ) (ω : Ω) :
    fdev M.obsLaw φ (fun k : Fin N => X k ω) =
      l2n (fun z => pphi (empiricalLaw (fun i => X i ω) N) φ z - pphi M.obsLaw φ z) := by
  unfold fdev
  congr 1
  funext z
  rw [empLaw_pphi]

omit [MeasurableSpace Ω] in
private lemma le_of_not_bad {Z : Type} [Fintype Z] [DecidableEq Z] (φ : ObsTriple V n → Z)
    (X : ℕ → Ω → ObsTriple V n) (N : ℕ) (ω : Ω) {τ : ℝ}
    (h : ¬ τ ≤ fdev M.obsLaw φ (fun k : Fin N => X k ω)) :
    l2n (fun z => pphi (empiricalLaw (fun i => X i ω) N) φ z - pphi M.obsLaw φ z) ≤ τ := by
  rw [← fdev_eq]; exact (not_le.1 h).le

private theorem good_prob (hV : 0 < Fintype.card V) (X : ℕ → Ω → ObsTriple V n)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i x, P.real {ω | X i ω = x} = M.obsLaw x) {N : ℕ} (hN : 0 < N) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ P.real {ω | Good M (empiricalLaw (fun i => X i ω) N)
      ((1 + √(Real.log (1 / (δ / (9 * (Fintype.card V : ℝ)))))) / √N)} := by
  classical
  have hD : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
  set D : ℝ := (Fintype.card V : ℝ) with hDdef
  set δ' : ℝ := δ / (9 * D) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hδ'1 : δ' ≤ 1 := by
    rw [hδ', div_le_one (by positivity)]; nlinarith
  set τ : ℝ := (1 + √(Real.log (1 / δ'))) / √N with hτ
  have f1 := fam_bound (ι := V) (Z := fun _ => Fin n × Fin n) X hX hind M.obsLaw hlaw
    (fun v => phiNode v) hN hδ'0 hδ'1
  have f2 := fam_bound (ι := V) (Z := fun u => (↥(M.path u) → Fin n) × (↥(M.path u) → Fin n)) X hX
    hind M.obsLaw hlaw (fun u => phiP13 (M.path u)) hN hδ'0 hδ'1
  have f3 := fam_bound (ι := V) (Z := fun u => Fin n × (↥(M.path u) →
      Fin n)) X hX hind M.obsLaw hlaw
    (fun u => phi23 u (M.path u)) hN hδ'0 hδ'1
  have f4 := fam_bound (ι := V) (Z := fun u => Fin n × (↥(M.path u) →
      Fin n)) X hX hind M.obsLaw hlaw
    (fun u => phi21 u (M.path u)) hN hδ'0 hδ'1
  have f5 := fam_bound (ι := V) (Z := fun u => (↥(M.path u) →
      Fin n) × Fin n) X hX hind M.obsLaw hlaw
    (fun u => phi12 (M.path u) u) hN hδ'0 hδ'1
  have f6 := fam_bound (ι := V) (Z := fun u => (↥(M.path u) → Fin n) × Fin n × (↥(M.path u) →
      Fin n))
    X hX hind M.obsLaw hlaw (fun u => phi123 (M.path u) u) hN hδ'0 hδ'1
  have f7 := fam_bound (ι := V) (Z := fun _ => Fin n) X hX hind M.obsLaw hlaw
    (fun r => phiRoot r) hN hδ'0 hδ'1
  have f8 := fam_bound (ι := {p : V × V // M.parent p.1 = some p.2}) (Z := fun _ =>
      Fin n × Fin n) X hX
    hind M.obsLaw hlaw (fun p => phiInitPair p.1.1 p.1.2) hN hδ'0 hδ'1
  have f9 := fam_bound (ι := {p : V × V // M.parent p.1 = some p.2}) (Z := fun _ =>
      Fin n × Fin n × Fin n)
    X hX hind M.obsLaw hlaw (fun p => phiTrans p.1.1 p.1.2) hN hδ'0 hδ'1
  have hcardP : (Fintype.card {p : V × V // M.parent p.1 = some p.2} : ℝ) ≤ D := by
    have : Fintype.card {p : V × V // M.parent p.1 = some p.2} ≤ Fintype.card V := by
      refine Fintype.card_le_of_injective (fun p => p.1.1) ?_
      intro p q hpq
      apply Subtype.ext
      have h1 : p.1.1 = q.1.1 := hpq
      have h2 : p.1.2 = q.1.2 := by
        have a := p.2
        have b := q.2
        rw [h1] at a
        rw [a] at b
        exact (Option.some.inj b)
      exact Prod.ext h1 h2
    rw [hDdef]; exact_mod_cast this
  -- the bad sets
  set S1 := {ω | ∃ i : V, τ ≤ fdev M.obsLaw (phiNode i) (fun k : Fin N => X k ω)} with hS1
  set S2 := {ω | ∃ i : V, τ ≤ fdev M.obsLaw (phiP13 (M.path i)) (fun k : Fin N => X k ω)} with hS2
  set S3 := {ω | ∃ i : V, τ ≤ fdev M.obsLaw (phi23 i (M.path i)) (fun k : Fin N => X k ω)} with hS3
  set S4 := {ω | ∃ i : V, τ ≤ fdev M.obsLaw (phi21 i (M.path i)) (fun k : Fin N => X k ω)} with hS4
  set S5 := {ω | ∃ i : V, τ ≤ fdev M.obsLaw (phi12 (M.path i) i) (fun k : Fin N => X k ω)} with hS5
  set S6 := {ω | ∃ i : V, τ ≤ fdev M.obsLaw (phi123 (M.path i) i) (fun k : Fin N => X k ω)} with hS6
  set S7 := {ω | ∃ i : V, τ ≤ fdev M.obsLaw (phiRoot i) (fun k : Fin N => X k ω)} with hS7
  set S8 := {ω | ∃ p : {p : V × V // M.parent p.1 = some p.2},
    τ ≤ fdev M.obsLaw (phiInitPair p.1.1 p.1.2) (fun k : Fin N => X k ω)} with hS8
  set S9 := {ω | ∃ p : {p : V × V // M.parent p.1 = some p.2},
    τ ≤ fdev M.obsLaw (phiTrans p.1.1 p.1.2) (fun k : Fin N => X k ω)} with hS9
  have hcomp : {ω | ¬ Good M (empiricalLaw (fun i => X i ω) N) τ} ⊆
      S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6 ∪ S7 ∪ S8 ∪ S9 := by
    intro ω hω
    by_contra hnot
    apply hω
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩, n8⟩, n9⟩ := hnot
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v
      exact le_of_not_bad M (phiNode v) X N ω (fun h => n1 ⟨v, h⟩)
    · intro u
      exact le_of_not_bad M (phiP13 (M.path u)) X N ω (fun h => n2 ⟨u, h⟩)
    · intro u
      exact le_of_not_bad M (phi23 u (M.path u)) X N ω (fun h => n3 ⟨u, h⟩)
    · intro u
      exact le_of_not_bad M (phi21 u (M.path u)) X N ω (fun h => n4 ⟨u, h⟩)
    · intro u
      exact le_of_not_bad M (phi12 (M.path u) u) X N ω (fun h => n5 ⟨u, h⟩)
    · intro u
      exact le_of_not_bad M (phi123 (M.path u) u) X N ω (fun h => n6 ⟨u, h⟩)
    · intro u w hw
      exact ⟨le_of_not_bad M (phiInitPair u w) X N ω (fun h => n8 ⟨⟨(u, w), hw⟩, h⟩),
        le_of_not_bad M (phiTrans u w) X N ω (fun h => n9 ⟨⟨(u, w), hw⟩, h⟩)⟩
    · intro r
      exact le_of_not_bad M (phiRoot r) X N ω (fun h => n7 ⟨r, h⟩)
  have hf1 : P.real S1 ≤ D * δ' := f1
  have hf2 : P.real S2 ≤ D * δ' := f2
  have hf3 : P.real S3 ≤ D * δ' := f3
  have hf4 : P.real S4 ≤ D * δ' := f4
  have hf5 : P.real S5 ≤ D * δ' := f5
  have hf6 : P.real S6 ≤ D * δ' := f6
  have hf7 : P.real S7 ≤ D * δ' := f7
  have hf8 : P.real S8 ≤ D * δ' := f8.trans (mul_le_mul_of_nonneg_right hcardP hδ'0.le)
  have hf9 : P.real S9 ≤ D * δ' := f9.trans (mul_le_mul_of_nonneg_right hcardP hδ'0.le)
  have hsum : P.real (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6 ∪ S7 ∪ S8 ∪ S9) ≤ δ := by
    have u1 := measureReal_union_le (μ := P) (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6 ∪ S7 ∪ S8) S9
    have u2 := measureReal_union_le (μ := P) (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6 ∪ S7) S8
    have u3 := measureReal_union_le (μ := P) (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6) S7
    have u4 := measureReal_union_le (μ := P) (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5) S6
    have u5 := measureReal_union_le (μ := P) (S1 ∪ S2 ∪ S3 ∪ S4) S5
    have u6 := measureReal_union_le (μ := P) (S1 ∪ S2 ∪ S3) S4
    have u7 := measureReal_union_le (μ := P) (S1 ∪ S2) S3
    have u8 := measureReal_union_le (μ := P) S1 S2
    have e : 9 * (D * δ') = δ := by rw [hδ']; field_simp
    linarith
  have hGc : P.real {ω | ¬ Good M (empiricalLaw (fun i => X i ω) N) τ} ≤ δ :=
    (measureReal_mono hcomp (by finiteness)).trans hsum
  have hu : (1 : ℝ) ≤ P.real {ω | Good M (empiricalLaw (fun i => X i ω) N) τ} +
      P.real {ω | ¬ Good M (empiricalLaw (fun i => X i ω) N) τ} := by
    have := measureReal_union_le (μ := P) {ω | Good M (empiricalLaw (fun i => X i ω) N) τ}
      {ω | ¬ Good M (empiricalLaw (fun i => X i ω) N) τ}
    have e : {ω | Good M (empiricalLaw (fun i => X i ω) N) τ} ∪
        {ω | ¬ Good M (empiricalLaw (fun i => X i ω) N) τ} = Set.univ := by
      ext ω; simp [em]
    rw [e] at this
    simpa using this
  linarith

end GoodProb

end

/-! ### Degenerate cases -/

section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

section Helpers

private lemma C0_nonneg {m : ℕ} (hm : 0 < m) {c₀ C₀ : ℝ} (hc₀ : 0 < c₀)
    (td : (Fin m → Fin m → Fin m → ℝ) → Fin m → Fin m → ℝ) (hdec : IsRobustDecomposer td c₀ C₀) :
    0 ≤ C₀ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hE : 0 ≤ c₀ / m := by positivity
  set G : Fin m → Fin m → Fin m → ℝ :=
    tripleProduct ((1 : Matrix (Fin m) (Fin m) ℝ) * diagonal fun _ => (1 : ℝ))
      (1 : Matrix (Fin m) (Fin m) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ) with hG
  have hT : IsTensorOpNormLE (fun a b c => G a b c - tripleProduct
      ((1 : Matrix (Fin m) (Fin m) ℝ) * diagonal fun _ => (1 : ℝ))
      (1 : Matrix (Fin m) (Fin m) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ) a b c) (c₀ / m) := by
    have : (fun a b c => G a b c - tripleProduct
        ((1 : Matrix (Fin m) (Fin m) ℝ) * diagonal fun _ => (1 : ℝ))
        (1 : Matrix (Fin m) (Fin m) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ) a b c) =
        fun _ _ _ => (0 : ℝ) := by funext a b c; simp [hG]
    rw [this]
    exact tn_of_frob hE (by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
      positivity)
  obtain ⟨σ, hσ⟩ := hdec (1 : Matrix (Fin m) (Fin m) ℝ) (fun _ => 1) G (c₀ / m)
    (by simp) (fun _ => one_pos) (fun i => by simp) hT
  have h1 := (hσ ⟨0, hm⟩).1
  have h2 : 0 ≤ C₀ * (c₀ / m) := by simpa using h1
  by_contra hneg
  have hneg' : C₀ < 0 := not_le.1 hneg
  have : C₀ * (c₀ / m) < 0 := mul_neg_of_neg_of_pos hneg' (by positivity)
  linarith

private lemma opn_fin0_cols {ι : Type*} [Fintype ι] {A : Matrix ι (Fin 0) ℝ} {ε : ℝ} (hε : 0 < ε) :
    IsOpNormLE A ε := by
  refine ⟨hε.le, fun x => ?_⟩
  have h1 : A *ᵥ x = 0 := by funext i; simp [Matrix.mulVec, dotProduct]
  rw [h1]
  simp [dotProduct]

private lemma vec_fin0 {x : Fin 0 → ℝ} {ε : ℝ} (hε : 0 < ε) : IsVecNormLE x ε := by
  refine ⟨hε.le, ?_⟩
  simp only [dotProduct_of_isEmpty]
  positivity

private lemma tn_fin0 {T : Fin 0 → Fin 0 → Fin 0 → ℝ} {ε : ℝ} (hε : 0 < ε) : IsTensorOpNormLE T ε :=
    by
  refine ⟨hε.le, fun x y z => ?_⟩
  simp

private lemma concl_m0 {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (M : TreeHMM V 0 n)
    (p : ObsTriple V n → ℝ) (Ohat : V → Matrix (Fin n) (Fin 0) ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : V → Equiv.Perm (Fin 0), ∀ u,
      IsOpNormLE (M.O u - (Ohat u).submatrix id (σ u)) ε ∧
      (u = M.root →
        IsVecNormLE (fun i => rootInitEstimate p (Ohat u) u (σ u i) - M.initLaw u i) ε ∧
        IsOpNormLE ((rootPairEstimate p (Ohat u) u).submatrix (σ u) (σ u) - M.rootPairLaw u) ε) ∧
      ∀ w, M.parent u = some w →
        IsOpNormLE ((initEstimate p (Ohat u) (Ohat w) u w).submatrix (σ u) (σ w) -
          M.initPairLaw u w) ε ∧
        IsTensorOpNormLE (fun i j k => transEstimate p (Ohat u) (Ohat w) u w (σ u i) (σ w j)
          (σ u k) - M.transTripleLaw u w i j k) ε :=
  ⟨fun _ => 1, fun _u => ⟨opn_fin0_cols hε, fun _ => ⟨vec_fin0 hε, opn_fin0_cols hε⟩,
    fun _w _ => ⟨opn_fin0_cols hε, tn_fin0 hε⟩⟩⟩

private lemma obsLaw_prob {V : Type} [Fintype V] [DecidableEq V] {m n : ℕ} (M : TreeHMM V m n) {Ω :
    Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (X : ℕ → Ω → ObsTriple V n)
    (hX : ∀ i, Measurable (X i)) (hlaw : ∀ i x, P.real {ω | X i ω = x} = M.obsLaw x) :
    (∀ x, 0 ≤ M.obsLaw x) ∧ ∑ x, M.obsLaw x = 1 := by
  refine ⟨fun x => by rw [← hlaw 0 x]; exact measureReal_nonneg, ?_⟩
  have := sum_measureReal_preimage_singleton (μ := P) (Finset.univ : Finset (ObsTriple V n))
    (f := X 0) (fun y _ => hX 0 (measurableSet_singleton y))
  rw [Finset.coe_univ, Set.preimage_univ] at this
  have h2 : ∑ a, M.obsLaw a = ∑ b ∈ (Finset.univ : Finset (ObsTriple V n)), P.real (X 0 ⁻¹' {b}) :=
    Finset.sum_congr rfl fun a _ => (hlaw 0 a).symm
  rw [h2, this]
  simp

private lemma empLaw_prob {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (X : ℕ →
    ObsTriple V n) {N : ℕ}
    (hN : 0 < N) : (∀ x, 0 ≤ empiricalLaw X N x) ∧ ∑ x, empiricalLaw X N x = 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun x => by unfold empiricalLaw; positivity, ?_⟩
  unfold empiricalLaw
  rw [← Finset.sum_div]
  have : ∑ x : ObsTriple V n, (((Finset.range N).filter fun i => X i = x).card : ℝ) = N := by
    have h := Finset.card_eq_sum_card_fiberwise (s := Finset.range N) (t :=
        (Finset.univ : Finset (ObsTriple V n)))
      (f := X) (fun i _ => Finset.mem_univ _)
    simp only [Finset.card_range] at h
    exact_mod_cast h.symm
  rw [this, div_self hN'.ne']

private lemma l2n_single' {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    l2n (Pi.single i (1 : ℝ) : ι → ℝ) = 1 := l2n_single i

private lemma sigma1_le_one {V : Type} {m n : ℕ} (M : TreeHMM V m n) (hm : 0 < m)
    (v : V) {σ₁ : ℝ} (hσ₁ : 0 ≤ σ₁) (h : IsSingularLowerBound (M.O v) m σ₁) : σ₁ ≤ 1 := by
  classical
  have hl := lowB_of_singular hσ₁ h
  have h1 := hl.2 (Pi.single ⟨0, hm⟩ 1)
  rw [l2n_single'] at h1
  have h2 : l2n (M.O v *ᵥ (Pi.single (⟨0, hm⟩ : Fin m) (1 : ℝ) : Fin m → ℝ)) ≤ 1 := by
    have e : (M.O v *ᵥ (Pi.single (⟨0, hm⟩ : Fin m) (1 : ℝ) : Fin m → ℝ)) = fun b => M.O v b ⟨0,
        hm⟩ := by
      funext b; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [e]
    have := sumsq_le_one_of_prob (fun b => M.O v b ⟨0, hm⟩) (fun b => M.O_nonneg v b _)
      (M.sum_O v _)
    unfold l2n
    calc √(∑ z, M.O v z ⟨0, hm⟩ ^ 2) ≤ √1 := Real.sqrt_le_sqrt this
      _ = 1 := Real.sqrt_one
  linarith

private lemma sigma_le_one_of_opn {κ ι : Type*} [Fintype κ] [Fintype ι]
    {k : ℕ} (hk : 0 < k) {P : Matrix κ ι ℝ} (hP : IsOpNormLE P 1) {σ : ℝ}
    (h : IsSingularLowerBound P k σ) : σ ≤ 1 := by
  classical
  obtain ⟨E, hE, hlow⟩ := h
  have h1 := hlow (Pi.single ⟨0, hk⟩ 1)
  rw [sqrt_dot_eq, sqrt_dot_eq, l2n_single'] at h1
  have h2 := opn_mulVec hP (E *ᵥ (Pi.single (⟨0, hk⟩ : Fin k) (1 : ℝ) : Fin k → ℝ))
  rw [l2n_orth hE, l2n_single'] at h2
  linarith

private lemma log_bound {D δ : ℝ} (hD : 1 ≤ D) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (1 + √(Real.log (1 / (δ / (9 * D))))) ^ 2 ≤ 40 * Real.log (D / δ) := by
  have hD0 : 0 < D := by linarith
  have hl2 : Real.log 2 ≤ Real.log (D / δ) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hδ]; nlinarith
  have hl2' : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hL : Real.log (1 / (δ / (9 * D))) = Real.log 9 + Real.log (D / δ) := by
    rw [show 1 / (δ / (9 * D)) = 9 * (D / δ) by field_simp]
    rw [Real.log_mul (by norm_num) (by positivity)]
  have h9 : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 by norm_num)
    linarith
  have hLnn : 0 ≤ Real.log (1 / (δ / (9 * D))) := by
    rw [hL]; have := Real.log_nonneg (show (1 : ℝ) ≤ 9 by norm_num); linarith
  have hsq : (√(Real.log (1 / (δ / (9 * D))))) ^ 2 = Real.log (1 / (δ / (9 * D))) :=
      Real.sq_sqrt hLnn
  have : (1 + √(Real.log (1 / (δ / (9 * D))))) ^ 2 ≤
      2 * (1 + Real.log (1 / (δ / (9 * D)))) := by
    nlinarith [sq_nonneg (1 - √(Real.log (1 / (δ / (9 * D)))))]
  rw [hL] at this
  nlinarith

private lemma eps0_sq {D δ a M N : ℝ} (hD : 1 ≤ D) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (ha : 0 < a)
    (hM : 0 < M) (hN : 0 < N) (hNb : 40 / a ^ 2 * Real.log (D / δ) * M ≤ N) :
    ((1 + √(Real.log (1 / (δ / (9 * D))))) / √N) ^ 2 ≤ a ^ 2 / M := by
  have hl : 0 < Real.log (D / δ) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hδ]; nlinarith
  have hb := log_bound hD hδ hδ1
  rw [div_pow, Real.sq_sqrt hN.le]
  have hC : 0 < 40 / a ^ 2 := by positivity
  have h1 : (1 + √(Real.log (1 / (δ / (9 * D))))) ^ 2 / N ≤ 40 * Real.log (D / δ) / N :=
    div_le_div_of_nonneg_right hb hN.le
  refine h1.trans ?_
  rw [div_le_div_iff₀ hN hM]
  have : 40 * Real.log (D / δ) * M = (40 / a ^ 2 * Real.log (D / δ) * M) * a ^ 2 := by
    field_simp
  rw [this]
  calc (40 / a ^ 2 * Real.log (D / δ) * M) * a ^ 2 ≤ N * a ^ 2 :=
        mul_le_mul_of_nonneg_right hNb (sq_nonneg a)
    _ = a ^ 2 * N := by ring

private lemma eps_le {ε₀ a M r : ℝ} (hε₀ : 0 ≤ ε₀) (ha : 0 ≤ a) (hr : 0 < r) (hrM : r ^ 2 ≤ M)
    (_hM : 0 < M) (h : ε₀ ^ 2 ≤ a ^ 2 / M) : ε₀ ≤ a / r := by
  have h1 : a ^ 2 / M ≤ a ^ 2 / r ^ 2 := div_le_div_of_nonneg_left (sq_nonneg a) (by positivity) hrM
  have h2 : ε₀ ^ 2 ≤ (a / r) ^ 2 := by rw [div_pow]; exact h.trans h1
  exact (pow_le_pow_iff_left₀ hε₀ (by positivity) two_ne_zero).1 h2

end Helpers

end

/-! ### Assembly of the finite-sample bound -/

section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

private theorem finiteSample_full (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] {m n : ℕ} (M : TreeHMM V m n)
      (td : (Fin m → Fin m → Fin m → ℝ) → Fin m → Fin m → ℝ), IsRobustDecomposer td c₀ C₀ →
      ∀ σ₁ σ₂ σ₃ πmin δ ε : ℝ, 0 < σ₁ → 0 < σ₂ → 0 < σ₃ → 0 < πmin → 0 < δ → δ ≤ 1 / 2 → 0 < ε →
      (∀ u, IsSingularLowerBound (M.O u) m σ₁) →
      (∀ u, IsSingularLowerBound (nodeMoment12 M.obsLaw u) m σ₂) →
      (∀ u, IsSingularLowerBound (pathMoment13 M.obsLaw (M.path u))
        (Fintype.card (M.path u → Fin m)) σ₃) →
      (∀ u i, πmin ≤ M.nodeStateLaw u i) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → ObsTriple V n), (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i x, P.real {ω | X i ω = x} = M.obsLaw x) →
      ∀ N : ℕ, C * Real.log (Fintype.card V / δ) *
          max (max (max ((Fintype.card V : ℝ) ^ 2 / (σ₂ ^ 2 * σ₃ ^ 2)) (m / (σ₁ ^ 2 * σ₂ ^ 2)))
            (max (m ^ 2 / (σ₁ ^ 6 * σ₃ ^ 6 * πmin ^ 3)) (m / (σ₂ ^ 2 * σ₁ ^ 8 * ε ^ 2))))
            (m ^ 2 / (σ₃ ^ 6 * σ₁ ^ 14 * πmin ^ 4 * ε ^ 2)) ≤ N →
        1 - δ ≤ P.real {ω | ∀ Ohat : V → Matrix (Fin n) (Fin m) ℝ,
          M.IsAlgorithmOneOutput td (empiricalLaw (fun i => X i ω) N) Ohat →
          ∃ σ : V → Equiv.Perm (Fin m), ∀ u,
            IsOpNormLE (M.O u - (Ohat u).submatrix id (σ u)) ε ∧
            (u = M.root →
              IsVecNormLE (fun i => rootInitEstimate (empiricalLaw (fun i => X i ω) N) (Ohat u) u
                (σ u i) - M.initLaw u i) ε ∧
              IsOpNormLE ((rootPairEstimate (empiricalLaw (fun i => X i ω) N) (Ohat u) u).submatrix
                (σ u) (σ u) - M.rootPairLaw u) ε) ∧
            ∀ w, M.parent u = some w →
              IsOpNormLE ((initEstimate (empiricalLaw (fun i => X i ω) N) (Ohat u) (Ohat w) u
                w).submatrix (σ u) (σ w) - M.initPairLaw u w) ε ∧
              IsTensorOpNormLE (fun i j k =>
                transEstimate (empiricalLaw (fun i => X i ω) N) (Ohat u) (Ohat w) u w (σ u i)
                  (σ w j) (σ u k) - M.transTripleLaw u w i j k) ε} := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = min c₀ 1 / (2 * 10 ^ 8 * (max C₀ 0 + 1)) := ⟨_, rfl⟩
  have hK : 0 < 2 * 10 ^ 8 * (max C₀ 0 + 1) := by
    have := le_max_right C₀ 0; positivity
  have ha0 : 0 < a := by rw [ha]; exact div_pos (lt_min hc₀ one_pos) hK
  refine ⟨40 / a ^ 2, by positivity, ?_⟩
  intro V _ _ m n M td hdec σ₁ σ₂ σ₃ πmin δ ε hσ₁ hσ₂ hσ₃ hπ hδ hδ1 hε hO hP2 hP3 hπs Ω _ P _ X hX
    hind hlaw N hN
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have hset : {ω | ∀ Ohat : V → Matrix (Fin n) (Fin m) ℝ,
          M.IsAlgorithmOneOutput td (empiricalLaw (fun i => X i ω) N) Ohat →
          ∃ σ : V → Equiv.Perm (Fin m), ∀ u,
            IsOpNormLE (M.O u - (Ohat u).submatrix id (σ u)) ε ∧
            (u = M.root →
              IsVecNormLE (fun i => rootInitEstimate (empiricalLaw (fun i => X i ω) N) (Ohat u) u
                (σ u i) - M.initLaw u i) ε ∧
              IsOpNormLE ((rootPairEstimate (empiricalLaw (fun i => X i ω) N) (Ohat u) u).submatrix
                (σ u) (σ u) - M.rootPairLaw u) ε) ∧
            ∀ w, M.parent u = some w →
              IsOpNormLE ((initEstimate (empiricalLaw (fun i => X i ω) N) (Ohat u) (Ohat w) u
                w).submatrix (σ u) (σ w) - M.initPairLaw u w) ε ∧
              IsTensorOpNormLE (fun i j k =>
                transEstimate (empiricalLaw (fun i => X i ω) N) (Ohat u) (Ohat w) u w (σ u i)
                  (σ w j) (σ u k) - M.transTripleLaw u w i j k) ε} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro Ohat _
      exact ⟨fun _ => 1, fun u => isEmptyElim u⟩
    rw [hset]
    simp
    linarith
  · have u₀ : V := hV.some
    have hDpos : 0 < Fintype.card V := Fintype.card_pos
    rcases Nat.eq_zero_or_pos m with hm | hm0
    · subst hm
      have hset : {ω | ∀ Ohat : V → Matrix (Fin n) (Fin 0) ℝ,
          M.IsAlgorithmOneOutput td (empiricalLaw (fun i => X i ω) N) Ohat →
          ∃ σ : V → Equiv.Perm (Fin 0), ∀ u,
            IsOpNormLE (M.O u - (Ohat u).submatrix id (σ u)) ε ∧
            (u = M.root →
              IsVecNormLE (fun i => rootInitEstimate (empiricalLaw (fun i => X i ω) N) (Ohat u) u
                (σ u i) - M.initLaw u i) ε ∧
              IsOpNormLE ((rootPairEstimate (empiricalLaw (fun i => X i ω) N) (Ohat u) u).submatrix
                (σ u) (σ u) - M.rootPairLaw u) ε) ∧
            ∀ w, M.parent u = some w →
              IsOpNormLE ((initEstimate (empiricalLaw (fun i => X i ω) N) (Ohat u) (Ohat w) u
                w).submatrix (σ u) (σ w) - M.initPairLaw u w) ε ∧
              IsTensorOpNormLE (fun i j k =>
                transEstimate (empiricalLaw (fun i => X i ω) N) (Ohat u) (Ohat w) u w (σ u i)
                  (σ w j) (σ u k) - M.transTripleLaw u w i j k) ε} = Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro Ohat _
        exact concl_m0 M _ Ohat hε
      rw [hset]
      simp
      linarith
    · have hC₀ : 0 ≤ C₀ := C0_nonneg hm0 hc₀ td hdec
      have hmax : max C₀ 0 = C₀ := max_eq_left hC₀
      have hD1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hDpos
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      have hmr : (0 : ℝ) < m := by linarith
      set D : ℝ := (Fintype.card V : ℝ) with hDdef
      -- parameters ≤ 1
      have hσ₁1 : σ₁ ≤ 1 := sigma1_le_one M hm0 u₀ hσ₁.le (hO u₀)
      have hπ1 : πmin ≤ 1 :=
        (hπs u₀ ⟨0, hm0⟩).trans (nodeStateLaw_le_one M hm0 u₀ hπ (hπs u₀) ⟨0, hm0⟩)
      have hq := obsLaw_prob M X hX hlaw
      have hσ₃1 : σ₃ ≤ 1 := by
        have hk : 0 < Fintype.card (M.path u₀ → Fin m) := by
          rw [Fintype.card_pos_iff]; exact ⟨fun _ => ⟨0, hm0⟩⟩
        exact sigma_le_one_of_opn hk (bound_opn (phiP13 (M.path u₀)) M.obsLaw hq.1 hq.2 _
          (pathMoment13_pphi M.obsLaw _)) (hP3 u₀)
      have hσ₂1 : σ₂ ≤ 1 := sigma_le_one_of_opn hm0 (bound_opn (phiNode u₀) M.obsLaw hq.1 hq.2 _
          (nodeMoment12_pphi M.obsLaw u₀)) (hP2 u₀)
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with hn0 | hn0
        · exfalso
          subst hn0
          have hl := lowB_of_singular hσ₁.le (hO u₀)
          have h1 := hl.2 (Pi.single ⟨0, hm0⟩ 1)
          rw [l2n_single'] at h1
          have h0 : l2n (M.O u₀ *ᵥ (Pi.single (⟨0, hm0⟩ : Fin m) (1 : ℝ) : Fin m → ℝ)) = 0 := by
            unfold l2n; simp
          rw [h0] at h1
          linarith
        · exact hn0
      have hs : 0 < √πmin := Real.sqrt_pos.2 hπ
      set Mx : ℝ := max (max (max (D ^ 2 / (σ₂ ^ 2 * σ₃ ^ 2)) (m / (σ₁ ^ 2 * σ₂ ^ 2)))
          (max (m ^ 2 / (σ₁ ^ 6 * σ₃ ^ 6 * πmin ^ 3)) (m / (σ₂ ^ 2 * σ₁ ^ 8 * ε ^ 2))))
          (m ^ 2 / (σ₃ ^ 6 * σ₁ ^ 14 * πmin ^ 4 * ε ^ 2)) with hMx
      have hM1 : D ^ 2 / (σ₂ ^ 2 * σ₃ ^ 2) ≤ Mx :=
        (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
      have hM2 : m / (σ₁ ^ 2 * σ₂ ^ 2) ≤ Mx :=
        (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
      have hM3 : m ^ 2 / (σ₁ ^ 6 * σ₃ ^ 6 * πmin ^ 3) ≤ Mx :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
      have hM4 : m / (σ₂ ^ 2 * σ₁ ^ 8 * ε ^ 2) ≤ Mx :=
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
      have hM5 : m ^ 2 / (σ₃ ^ 6 * σ₁ ^ 14 * πmin ^ 4 * ε ^ 2) ≤ Mx := le_max_right _ _
      have hMpos : 0 < Mx := lt_of_lt_of_le (by positivity) hM1
      have hl : 0 < Real.log (D / δ) := by
        apply Real.log_pos
        rw [lt_div_iff₀ hδ]; nlinarith
      have hNpos : (0 : ℝ) < N := by
        have : 0 < 40 / a ^ 2 * Real.log (D / δ) * Mx := by positivity
        linarith
      have hNnat : 0 < N := by exact_mod_cast hNpos
      have hsq := eps0_sq hD1 hδ hδ1 ha0 hMpos hNpos hN
      set ε₀ : ℝ := (1 + √(Real.log (1 / (δ / (9 * D))))) / √N with hε₀def
      have hε₀0 : 0 ≤ ε₀ := by positivity
      have T1 : ε₀ ≤ a * σ₂ * σ₃ / (Fintype.card V : ℕ) := by
        have := eps_le hε₀0 ha0.le (r := D / (σ₂ * σ₃)) (by positivity) (by
          rw [div_pow, mul_pow]; exact hM1) hMpos hsq
        have e : a / (D / (σ₂ * σ₃)) = a * σ₂ * σ₃ / D := by field_simp
        rw [e] at this; exact this
      have T2 : ε₀ ≤ a * σ₁ * σ₂ / √(m : ℝ) := by
        have hsm : 0 < √(m : ℝ) := Real.sqrt_pos.2 hmr
        have := eps_le hε₀0 ha0.le (r := √(m : ℝ) / (σ₁ * σ₂)) (by positivity) (by
          rw [div_pow, Real.sq_sqrt hmr.le]
          have : (σ₁ * σ₂) ^ 2 = σ₁ ^ 2 * σ₂ ^ 2 := by ring
          rw [this]; exact hM2) hMpos hsq
        have e : a / (√(m : ℝ) / (σ₁ * σ₂)) = a * σ₁ * σ₂ / √(m : ℝ) := by field_simp
        rw [e] at this; exact this
      have T3 : ε₀ ≤ a * σ₁ ^ 3 * σ₃ ^ 3 * (√πmin) ^ 3 / m := by
        have h6 : (√πmin) ^ 6 = πmin ^ 3 := by
          rw [show (√πmin) ^ 6 = ((√πmin) ^ 2) ^ 3 by ring, Real.sq_sqrt hπ.le]
        have := eps_le hε₀0 ha0.le (r := m / (σ₁ ^ 3 * σ₃ ^ 3 * (√πmin) ^ 3)) (by positivity) (by
          rw [div_pow]
          have : (σ₁ ^ 3 * σ₃ ^ 3 * (√πmin) ^ 3) ^ 2 = σ₁ ^ 6 * σ₃ ^ 6 * πmin ^ 3 := by
            rw [← h6]; ring
          rw [this]; exact hM3) hMpos hsq
        have e : a / (m / (σ₁ ^ 3 * σ₃ ^ 3 * (√πmin) ^ 3)) =
            a * σ₁ ^ 3 * σ₃ ^ 3 * (√πmin) ^ 3 / m := by field_simp
        rw [e] at this; exact this
      have T4 : ε₀ ≤ a * ε * σ₂ * σ₁ ^ 4 / √(m : ℝ) := by
        have hsm : 0 < √(m : ℝ) := Real.sqrt_pos.2 hmr
        have := eps_le hε₀0 ha0.le (r := √(m : ℝ) / (σ₂ * σ₁ ^ 4 * ε)) (by positivity) (by
          rw [div_pow, Real.sq_sqrt hmr.le]
          have : (σ₂ * σ₁ ^ 4 * ε) ^ 2 = σ₂ ^ 2 * σ₁ ^ 8 * ε ^ 2 := by ring
          rw [this]; exact hM4) hMpos hsq
        have e : a / (√(m : ℝ) / (σ₂ * σ₁ ^ 4 * ε)) = a * ε * σ₂ * σ₁ ^ 4 / √(m : ℝ) := by
          field_simp
        rw [e] at this; exact this
      have T5 : ε₀ ≤ a * ε * σ₃ ^ 3 * σ₁ ^ 7 * (√πmin) ^ 4 / m := by
        have h8 : (√πmin) ^ 8 = πmin ^ 4 := by
          rw [show (√πmin) ^ 8 = ((√πmin) ^ 2) ^ 4 by ring, Real.sq_sqrt hπ.le]
        have := eps_le hε₀0 ha0.le (r := m / (σ₃ ^ 3 * σ₁ ^ 7 * (√πmin) ^ 4 * ε)) (by
            positivity) (by
          rw [div_pow]
          have : (σ₃ ^ 3 * σ₁ ^ 7 * (√πmin) ^ 4 * ε) ^ 2 =
              σ₃ ^ 6 * σ₁ ^ 14 * πmin ^ 4 * ε ^ 2 := by rw [← h8]; ring
          rw [this]; exact hM5) hMpos hsq
        have e : a / (m / (σ₃ ^ 3 * σ₁ ^ 7 * (√πmin) ^ 4 * ε)) =
            a * ε * σ₃ ^ 3 * σ₁ ^ 7 * (√πmin) ^ 4 / m := by field_simp
        rw [e] at this; exact this
      have ha1 : a * (2 * 10 ^ 8 * (C₀ + 1)) ≤ c₀ := by
        rw [ha, hmax, div_mul_cancel₀ _ (by rw [← hmax]; exact hK.ne')]
        exact min_le_left _ _
      have ha2 : a * (2 * 10 ^ 8 * (C₀ + 1)) ≤ 1 := by
        rw [ha, hmax, div_mul_cancel₀ _ (by rw [← hmax]; exact hK.ne')]
        exact min_le_right _ _
      obtain ⟨c1, c2, c3, cQ, c4a, c4b, c4c, c5a, c5b, c6⟩ := reg_ineqs2 (m := m) (D :=
          Fintype.card V)
        hm0 hDpos hc₀ hC₀ hσ₁ hσ₂ hσ₃ hπ hσ₁1 hσ₂1 hσ₃1 hπ1 hε ha0.le ha1 ha2 hε₀0 T1 T2 T3 T4 T5
      have hs₂ : ∀ u, ((M.path u).card : ℝ) * (2 * ε₀ / σ₂) ^ 2 ≤ 1 / 2 := by
        intro u
        have hc : ((M.path u).card : ℝ) ≤ D := by
          rw [hDdef]; exact_mod_cast Finset.card_le_univ _
        exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans c2
      have hGood := good_prob M hDpos X hX hind hlaw hNnat hδ (by linarith)
      refine hGood.trans (measureReal_mono ?_ (by finiteness))
      intro ω hω Ohat hOut
      have hemp := empLaw_prob (fun i => X i ω) hNnat
      exact finite_det2 M hm0 hn td hc₀ hC₀ hdec hσ₁ hσ₂ hσ₃ hπ hσ₁1 hσ₃1 hπ1 hε hO hP2 hP3 hπs _
        hemp.1 hemp.2 hq.1 hq.2 hω hs₂ c1 c3 cQ c4a c4b c4c c5a c5b c6 Ohat hOut

end

end Domains.Biology.Omics.TreeHMMSpectralAccuracy

namespace WantedExt.Biology.TreeHMMSpectralWanted

open MeasureTheory ProbabilityTheory Filter Topology Matrix

open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

/-- **Finite-sample accuracy of product-projection spectral learning for tree HMMs.** For
recovery constants `c₀ > 0` and `C₀` there is `C > 0` with the following property. Let `M`
be a tree HMM with `D = card V` nodes, `m` hidden states and `n` observations per node, and
`td` a tensor routine with recovery constants `c₀`, `C₀`. Let `σ₁, σ₂, σ₃, π_min > 0` be lower
bounds: `σ₁` on the `m`-th singular value of every `Oᵘ`, `σ₂` on the `m`-th singular value of
every `P^{u,u}_{1,2}`, `σ₃` on the `m^{|H_u|}`-th singular value of every `P^{H_u,H_u}_{1,3}`,
and `π_min` on every probability `πᵘᵢ` of state `i` at node `u` at time `2`. Let
`0 < δ ≤ 1/2`, `ε > 0`, and let `X 0, X 1, …` be independent measurable random observation
triples on a probability space, each with law `M.obsLaw`. If `N` is at least `C` times the
maximum of `D² / (σ₂² σ₃²)`, `m / (σ₁² σ₂²)`, `m² / (σ₁⁶ σ₃⁶ π_min³)`,
`m / (σ₂² σ₁⁸ ε²)` and `m² / (σ₃⁶ σ₁¹⁴ π_min⁴ ε²)`, each times `log (D / δ)`, then with
probability at least `1 - δ` every output `Ô` of Algorithm 1 on the empirical law of
`X 0, …, X (N - 1)` admits permutations `σ u` of the hidden states such that, for every node
`u` and with each estimate computed by Algorithm 2 from `Ô` and the same empirical law:

* `‖Oᵘ - Ôᵘ Π^{σ u}‖ ≤ ε` in operator norm;
* if `u` is the root, the initial-law estimate, read through `σ u`, is within `ε` of the law of
  `z¹ᵤ`, and the pair estimate, read through `σ u` in both indices, is within `ε` in operator
  norm of the joint law of `(z²ᵤ, z¹ᵤ)`;
* if `u` has parent `w`, the initial pair estimate, read through `(σ u, σ w)`, is within `ε` in
  operator norm of the joint law of `(z¹ᵤ, z¹_w)`, and the transition estimate, read through
  `(σ u, σ w, σ u)`, is within `ε` in tensor operator norm of the joint law of
  `(z²ᵤ, z²_w, z¹ᵤ)`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix D, Theorem 2,
with Algorithm 2 of Appendix A; A. Anandkumar, R. Ge, D. Hsu, S. M. Kakade and M. Telgarsky,
*Tensor decompositions for learning latent variable models*, J. Mach. Learn. Res. 15 (2014),
Theorem 5.1. -/
theorem finiteSample (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] {m n : ℕ} (M : TreeHMM V m n)
      (td : (Fin m → Fin m → Fin m → ℝ) → Fin m → Fin m → ℝ), IsRobustDecomposer td c₀ C₀ →
      ∀ σ₁ σ₂ σ₃ πmin δ ε : ℝ, 0 < σ₁ → 0 < σ₂ → 0 < σ₃ → 0 < πmin → 0 < δ → δ ≤ 1 / 2 → 0 < ε →
      (∀ u, IsSingularLowerBound (M.O u) m σ₁) →
      (∀ u, IsSingularLowerBound (nodeMoment12 M.obsLaw u) m σ₂) →
      (∀ u, IsSingularLowerBound (pathMoment13 M.obsLaw (M.path u))
        (Fintype.card (M.path u → Fin m)) σ₃) →
      (∀ u i, πmin ≤ M.nodeStateLaw u i) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → ObsTriple V n), (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i x, P.real {ω | X i ω = x} = M.obsLaw x) →
      ∀ N : ℕ, C * Real.log (Fintype.card V / δ) *
          max (max (max ((Fintype.card V : ℝ) ^ 2 / (σ₂ ^ 2 * σ₃ ^ 2)) (m / (σ₁ ^ 2 * σ₂ ^ 2)))
            (max (m ^ 2 / (σ₁ ^ 6 * σ₃ ^ 6 * πmin ^ 3)) (m / (σ₂ ^ 2 * σ₁ ^ 8 * ε ^ 2))))
            (m ^ 2 / (σ₃ ^ 6 * σ₁ ^ 14 * πmin ^ 4 * ε ^ 2)) ≤ N →
        1 - δ ≤ P.real {ω | ∀ Ohat : V → Matrix (Fin n) (Fin m) ℝ,
          M.IsAlgorithmOneOutput td (empiricalLaw (fun i => X i ω) N) Ohat →
          ∃ σ : V → Equiv.Perm (Fin m), ∀ u,
            IsOpNormLE (M.O u - (Ohat u).submatrix id (σ u)) ε ∧
            (u = M.root →
              IsVecNormLE (fun i => rootInitEstimate (empiricalLaw (fun i => X i ω) N) (Ohat u) u
                (σ u i) - M.initLaw u i) ε ∧
              IsOpNormLE ((rootPairEstimate (empiricalLaw (fun i => X i ω) N) (Ohat u) u).submatrix
                (σ u) (σ u) - M.rootPairLaw u) ε) ∧
            ∀ w, M.parent u = some w →
              IsOpNormLE ((initEstimate (empiricalLaw (fun i => X i ω) N) (Ohat u) (Ohat w) u
                w).submatrix (σ u) (σ w) - M.initPairLaw u w) ε ∧
              IsTensorOpNormLE (fun i j k =>
                transEstimate (empiricalLaw (fun i => X i ω) N) (Ohat u) (Ohat w) u w (σ u i)
                  (σ w j) (σ u k) - M.transTripleLaw u w i j k) ε} :=
  Domains.Biology.Omics.TreeHMMSpectralAccuracy.finiteSample_full c₀ C₀ hc₀

end WantedExt.Biology.TreeHMMSpectralWanted
