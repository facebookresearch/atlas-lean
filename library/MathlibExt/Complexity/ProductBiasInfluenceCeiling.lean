/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset

private lemma flip_invariant_constant {n : ℕ} (v : BoolCube n → ℝ)
    (hv : ∀ x i, v (flipCoord x i) = v x) : ∃ c, ∀ x, v x = c := by
  refine ⟨boolFourierCoeff n v ∅, fun x => ?_⟩
  rw [← sum_boolFourierCoeff_mul_cubeChi v x, sum_eq_single ∅]
  · simp
  · intro S _ ne
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr ne
    have e := boolFourierCoeff_comp_flipCoord v i S
    simp only [hv, ite_eq_left hi] at e
    rw [show boolFourierCoeff n v S = 0 by linarith, zero_mul]
  · simp

/-- **Full parity maximizes total influence at every product bias.**
For independent Boolean coordinates with success probabilities $p_i$, sum the coordinate
conditional variances of a sign-valued score. Equivalently, weight squared flip differences
by $p_i(1-p_i)$ and average over the product law. Twisting by full parity exchanges this sum
with its deficit from $\sum_i 4p_i(1-p_i)$. For strictly interior biases the maximizers are
exactly the signed copies of full parity. If all $n>0$ biases equal $1/n$, the ceiling is
$4(1-1/n)$, hence at most four, including the deterministic one-bit endpoint.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.38(a), p. 322, which asks for I≤4 at common bias 1/n. The
sharp sum of one-bit variances for unequal biases, the exact parity-complement identity and the
interior equality classification are proved here; the endpoint specialization is included
without asserting equality rigidity there. -/
theorem product_bias_influence_ceiling {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (f : BoolCube n → ℝ) (sign : ∀ x, (f x) ^ 2 = 1) :
    let μ := fun x : BoolCube n => ∏ i, if x i then p i else 1 - p i
    let a := fun i => p i * (1 - p i)
    let J := fun g : BoolCube n → ℝ => ∑ i, a i * ∑ x, μ x * (g (flipCoord x i) - g x) ^ 2
    let C := ∑ i, 4 * a i
    let χ := cubeChi n univ
    J f + J (fun x => χ x * f x) = C ∧ J f ≤ C ∧
      ((∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) → (J f = C ↔ ∃ c : ℝ, c ^ 2 = 1 ∧ ∀ x, f x = c * χ x)) ∧
      (0 < n → (∀ i, p i = 1 / n) → C = 4 * (1 - 1 / n) ∧ J f ≤ 4) := by
  classical
  intro μ a J C χ
  let v := fun x => χ x * f x
  have m0 x : 0 ≤ μ x := prod_nonneg fun i _ => by split <;> linarith [(hp i).1, (hp i).2]
  have a0 i : 0 ≤ a i := mul_nonneg (hp i).1 (sub_nonneg.mpr (hp i).2)
  have ms : (∑ x, μ x) = 1 := by
    dsimp [μ]; rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => if b then p i else 1-p i)]
    simp
  have chi2 x : χ x ^ 2 = 1 := by rw [sq]; exact cubeChi_mul_self ..
  have chiFlip x i : χ (flipCoord x i) = -χ x := by simp [χ, cubeChi_flipCoord]
  have ex x i : (f (flipCoord x i) - f x) ^ 2 + (v (flipCoord x i) - v x) ^ 2 = 4 := by
    dsimp only [v]; rw [chiFlip]
    rw [show -χ x * f (flipCoord x i) - χ x * f x = -χ x * (f (flipCoord x i) + f x) by ring,
      mul_pow, neg_sq, chi2, one_mul]
    nlinarith only [sign (flipCoord x i), sign x]
  have plus : J f + J v = C := by
    dsimp only [J,C]; rw [← sum_add_distrib]; apply sum_congr rfl; intro i _
    simp_rw [← mul_add, ← sum_add_distrib, ← mul_add, ex, ← sum_mul, ms]; ring
  let e := fun i => ∑ x, μ x * (v (flipCoord x i) - v x) ^ 2
  have en i : 0 ≤ e i := sum_nonneg fun x _ => mul_nonneg (m0 x) (sq_nonneg _)
  have j0 : 0 ≤ J v := sum_nonneg fun i _ => mul_nonneg (a0 i) (en i)
  have bound : J f ≤ C := by linarith
  refine ⟨plus, bound, ?_, ?_⟩
  · intro interior
    have ap i : 0 < a i := mul_pos (interior i).1 (sub_pos.mpr (interior i).2)
    have mp x : 0 < μ x := prod_pos fun i _ => by split <;> linarith [(interior i).1,(interior i).2]
    constructor
    · intro max
      have zero : (∑ i, a i * e i) = 0 := by change J v = 0; linarith
      have all := (sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (a0 i) (en i)).mp zero
      have same x i : v (flipCoord x i) = v x := by
        have ei := (mul_eq_zero.mp (all i (mem_univ i))).resolve_left (ap i).ne'
        have edges := (sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (m0 y) (sq_nonneg _)).mp ei
        have ed := (mul_eq_zero.mp (edges x (mem_univ x))).resolve_left (mp x).ne'
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp ed)
      obtain ⟨c, hc⟩ := flip_invariant_constant v same
      have signed x : f x = c * χ x := by
        rw [← hc x]; dsimp [v]; nlinarith only [chi2 x, congrArg (· * f x) (chi2 x)]
      let x : BoolCube n := fun _ => false
      refine ⟨c, ?_, signed⟩; rw [← hc x]; dsimp [v]; rw [mul_pow, chi2, sign, one_mul]
    · rintro ⟨c, _, h⟩
      have vc x : v x = c := by dsimp [v]; rw [h x]; nlinarith only [congrArg (· * c) (chi2 x)]
      have zz : J v = 0 := by simp [J,vc]
      linarith
  · intro pos common; have nn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
    have ec : C = 4 * (1 - 1 / n) := by simp [C,a,common]; field_simp
    refine ⟨ec, bound.trans ?_⟩; rw [ec]; linarith [show 0 ≤ 1 / (n : ℝ) by positivity]

end BooleanCube
