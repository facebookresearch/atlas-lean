/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Hypercontractivity.BonamiLemma
public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma moment_ratio {I : Type*} [Fintype I] (p : I → ℝ) {B : ℝ}
    (vpos : 0 < 𝔼 i, p i ^ 2) (four : (𝔼 i, p i ^ 4) ≤ B * (𝔼 i, p i ^ 2) ^ 2) :
    (𝔼 i, p i ^ 2) ≤ B * (𝔼 i, |p i|)^2 := by
  let u i := Real.sqrt |p i|
  have h1 := expect_mul_sq_le_sq_mul_sq univ u (fun i => u i * |p i|)
  have hu i : u i ^ 2 = |p i| := Real.sq_sqrt (abs_nonneg _)
  have h2 := expect_mul_sq_le_sq_mul_sq univ (fun i => |p i|) (fun i => p i ^ 2)
  have prod i : u i * (u i * |p i|) = p i ^ 2 := by rw [← mul_assoc, ← sq,hu, ← sq,sq_abs]
  have cube i : (u i * |p i|)^2 = |p i| ^ 3 := by rw [mul_pow,hu]; ring
  have third i : |p i| * p i ^ 2 = |p i| ^ 3 := by rw [← sq_abs (p i)]; ring
  simp only [prod,cube,hu] at h1; simp only [third,sq_abs, ← pow_mul] at h2
  have non : 0 ≤ 𝔼 i,|p i| := expect_nonneg fun _ _ => abs_nonneg _
  have a := pow_le_pow_left₀ (sq_nonneg _) h1 2
  have b := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left four vpos.le))
    (sq_nonneg (𝔼 i, |p i|))
  apply le_of_mul_le_mul_left _ (pow_pos vpos 3); nlinarith only [a,b]

/-- **A weak parity predictor inside a threshold polynomial.**
On the uniform $n$-bit cube let a real polynomial $p$ have Fourier degree at most $d$ and
positive mean square. Let $f$ take signs and agree with the sign of $p$ wherever $p$ is
nonzero; either sign is allowed at a tie. Write $A$ for the nonzero Fourier support of $p$.
The sum of squared coefficients of $f$ over $A$, multiplied by $9^d$, is at least one.
In particular some parity in $A$ has squared correlation with $f$ at least
$1/(9^d|A|)$, so choosing its sign yields a weak predictor.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Theorem 5.9, p. 116, gives a degree-only Fourier weight bound for a
threshold function; the Bonami lemma, p. 250, gives a fourth-moment estimate. The
support-sensitive predictor bound with arbitrary choices at zeros of the separator is proved
here. -/
theorem threshold_weak_parity {n d : ℕ} (p f : BoolCube n → ℝ) (deg : MultilinearDegreeLE n p d)
    (pos : 0 < 𝔼 x, p x ^ 2) (sg : ∀ x, f x = 1 ∨ f x = -1)
    (agree : ∀ x, p x ≠ 0 → (f x = 1 ↔ 0 < p x)) :
    let A := univ.filter fun S => boolFourierCoeff n p S ≠ 0
    1 ≤ 9^d * ∑ S ∈ A, boolFourierCoeff n f S ^ 2 ∧
      ∃ S ∈ A, 1 ≤ 9^d * A.card * boolFourierCoeff n f S ^ 2 := by
  classical
  intro A; let a := boolFourierCoeff n f; let b := boolFourierCoeff n p
  have aligned x : f x * p x = |p x| := by
    rcases lt_trichotomy (p x) 0 with h|h|h
    · have ne : f x ≠ 1 := fun e => (not_lt_of_ge h.le) ((agree x h.ne).mp e)
      rw [(sg x).resolve_left ne,abs_of_neg h,neg_one_mul]
    · simp [h]
    · rw [(agree x h.ne').mpr h,abs_of_pos h,one_mul]
  have dot : (∑ S ∈ A, a S * b S) = 𝔼 x, |p x| := by
    rw [show (∑ S ∈ A, a S*b S) = ∑ S, a S*b S from sum_subset (filter_subset ..)
      (fun i _ h => by
        have z : b i = 0 := by simpa [A,b] using h
        simp [z])]
    rw [← expect_mul_eq_sum_boolFourierCoeff_mul]; simp_rw [aligned]
  have energy : (∑ S ∈ A, b S^2) = 𝔼 x, p x^2 := by
    rw [expect_sq_eq_sum_boolFourierCoeff_sq]; apply sum_subset (filter_subset ..)
    intro i _ hi; have z : b i = 0 := by simpa [b,A] using hi
    simp [z]
  have cs := sum_mul_sq_le_sq_mul_sq A a b; rw [energy,dot] at cs
  have bound := moment_ratio p pos (bonami_lemma p deg)
  have mass : 1 ≤ 9^d * ∑ S ∈ A, a S ^ 2 := by
    apply le_of_mul_le_mul_right _ pos
    nlinarith only [bound,mul_le_mul_of_nonneg_left cs (show 0 ≤ (9:ℝ)^d by positivity)]
  have ne : A.Nonempty := by by_contra! empty; norm_num [empty] at mass
  obtain ⟨S,hS,largest⟩ := exists_max_image A (fun S => a S^2) ne
  refine ⟨mass,S,hS,mass.trans ?_⟩
  have sumBound := sum_le_sum (fun i hi => largest i hi)
  rw [sum_const,nsmul_eq_mul] at sumBound
  rw [mul_assoc]; gcongr

end BooleanCube
