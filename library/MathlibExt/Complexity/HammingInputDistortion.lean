/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Real
open scoped BigOperators

private def opp {n : ℕ} (x : BoolCube n) : BoolCube n := fun i => !x i
private lemma antipodes {n : ℕ} (f : BoolCube n → ℝ) :
    (𝔼 x,(f x-f (opp x))^2) ≤ ∑ i, 𝔼 x,(f x-f (flipCoord x i))^2 := by
  let c := boolFourierCoeff n f
  have neg S x : cubeChi n S (opp x)=(-1:ℝ)^S.card*cubeChi n S x := by
    simp only [cubeChi,opp,cubeVal_not,Finset.prod_neg]
  have decomp x : f (opp x)=∑ S,((-1:ℝ)^S.card*c S)*cubeChi n S x := by
    rw [← sum_boolFourierCoeff_mul_cubeChi f (opp x)]; simp_rw [neg]
    apply sum_congr rfl; intro S _; ring
  have co S : boolFourierCoeff n (fun x => f (opp x)) S=(-1:ℝ)^S.card*c S := by
    simp_rw [decomp]; exact boolFourierCoeff_sum_mul_cubeChi _ _
  have R i : (𝔼 x,(f x-f (flipCoord x i))^2)=4*boolInfluence f i := by
    dsimp only [boolInfluence]; rw [mul_expect]; apply expect_congr rfl; intro x _; ring
  simp_rw [R]; rw [← mul_sum, ← boolTotalInfluence,boolTotalInfluence_eq_sum_card_mul_sq,mul_sum,
    expect_sq_eq_sum_boolFourierCoeff_sq]; apply sum_le_sum; intro S _
  rw [boolFourierCoeff_sub,co]; change (c S-(-1)^S.card*c S)^2≤4*(S.card*(c S)^2)
  rcases S.eq_empty_or_nonempty with rfl|ne
  · simp
  have k : 1≤(S.card:ℝ) := by exact_mod_cast ne.card_pos
  have t := mul_nonneg (sub_nonneg.mpr k) (sq_nonneg (c S))
  rcases neg_one_pow_eq_or ℝ S.card with h|h <;> rw [h] <;> nlinarith [sq_nonneg (c S)]

/-- **The Euclidean distortion of the Hamming cube is the square root of its dimension.**
For $n>0$ take Hamming distance on bit strings of length $n$. A map into a finite-dimensional
Euclidean space is noncontracting if no pair becomes closer; its expansion is at most $D$
if every image distance is at most $D$ times the original distance. Such a map exists in
some Euclidean dimension exactly when $D\ge\sqrt n$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.53(a–c), pp. 65–66, which asks for the antipodal energy bound
and the optimal Euclidean distortion of the Hamming cube. The lower bound and an attaining map
with the stated normalization are proved here. -/
theorem hamming_input_distortion (n : ℕ) (hn : 0 < n) (D : ℝ) :
    (∃ (m : ℕ) (F : BoolCube n → EuclideanSpace ℝ (Fin m)), ∀ x y,
      (hammingDist x y : ℝ) ≤ dist (F x) (F y) ∧ dist (F x) (F y) ≤ D*hammingDist x y) ↔
        sqrt n ≤ D := by
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  constructor
  · rintro ⟨m,F,h⟩
    have anti (x : BoolCube n) : hammingDist x (opp x)=n := by simp [hammingDist,opp]
    have flip (x : BoolCube n) (i : Fin n) : hammingDist x (flipCoord x i)=1 := by
      dsimp only [hammingDist]; rw [show (univ.filter fun j => x j≠flipCoord x i j)={i} by
        ext j; by_cases e : j=i <;> simp [e,flipCoord_apply_of_ne]]; simp
    have lower x : (n:ℝ)≤dist (F x) (F (opp x)) := by simpa only [anti] using (h x (opp x)).1
    have upper x i : dist (F x) (F (flipCoord x i))≤D := by
      simpa only [flip,Nat.cast_one,mul_one] using (h x (flipCoord x i)).2
    have d0 : 0≤D := (dist_nonneg ..).trans (upper (fun _ => true) ⟨0,hn⟩)
    have e := sum_le_sum (s := univ) fun j _ => antipodes (fun x => F x j)
    rw [sum_comm] at e; simp_rw [← expect_sum_comm] at e
    have dst x y : (∑ j,(F x j-F y j)^2)=dist (F x) (F y)^2 := by
      simp [EuclideanSpace.dist_sq_eq,Real.dist_eq]
    simp_rw [dst] at e
    have lo := expect_le_expect (s := univ) fun x _ =>
      pow_le_pow_left₀ np.le (lower x) 2
    rw [Fintype.expect_const] at lo
    have up i := expect_le_expect (s := univ) fun x _ =>
      pow_le_pow_left₀ (dist_nonneg ..) (upper x i) 2
    simp_rw [Fintype.expect_const] at up
    have z := sum_le_sum (s := univ) fun i _ => up i
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at z
    rw [expect_sum_comm] at e
    have le := lo.trans (e.trans z); apply sqrt_le_iff.mpr; refine ⟨d0,?_⟩
    exact (mul_le_mul_iff_right₀ np).mp (by simpa only [sq (n:ℝ)] using le)
  · intro hd
    let F (x : BoolCube n) : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i => if x i then sqrt n else 0
    refine ⟨n,F,?_⟩; intro x y
    have sq : dist (F x) (F y)^2=(n:ℝ)*hammingDist x y := by
      rw [EuclideanSpace.dist_sq_eq]; dsimp only [hammingDist]; rw [natCast_card_filter,mul_sum]
      apply sum_congr rfl; intro i _
      change dist (if x i then sqrt (n:ℝ) else 0) (if y i then sqrt (n:ℝ) else 0)^2=_
      cases hx : x i <;> cases hy : y i <;> simp [sq_sqrt,Real.dist_eq]
    have max : (hammingDist x y:ℝ)≤n := by
      exact_mod_cast (hammingDist_le_card_fintype (x := x) (y := y)).trans_eq (Fintype.card_fin n)
    have non : (0:ℝ)≤hammingDist x y := by positivity
    have lo := mul_le_mul_of_nonneg_right max non
    refine ⟨(sq_le_sq₀ non (dist_nonneg ..)).mp (by nlinarith only [lo,sq]),?_⟩
    apply le_trans _ (mul_le_mul_of_nonneg_right hd non)
    apply (sq_le_sq₀ (dist_nonneg ..) (mul_nonneg (sqrt_nonneg _) non)).mp
    rw [mul_pow,sq_sqrt np.le,sq]; apply mul_le_mul_of_nonneg_left _ np.le
    exact_mod_cast (show hammingDist x y≤hammingDist x y^2 by
      simpa only [pow_two] using Nat.le_mul_self (hammingDist x y))

end BooleanCube
