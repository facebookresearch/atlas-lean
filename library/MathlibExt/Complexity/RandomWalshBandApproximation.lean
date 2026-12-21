/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Real
open scoped BigOperators

private lemma mgf {J : Type*} [Fintype J] [DecidableEq J] (a : J → ℝ) (s : ℝ) :
    (𝔼 z : J → Bool, exp (s * ∑ j, a j * cubeVal (z j))) ≤ exp (s^2 * (∑ j, a j^2) / 2) := by
  classical
  let v := fun j (b : Bool) => exp (s * a j * cubeVal b)
  have ex (z : J → Bool) : exp (s * ∑ j, a j * cubeVal (z j)) = ∏ j, v j (z j) := by
    simp only [mul_sum,exp_sum,v,mul_assoc]
  simp_rw [ex]; rw [Fintype.expect_eq_sum_div_card,← Fintype.prod_sum v]
  have bit j : (∑ b : Bool, v j b) = 2 * cosh (s*a j) := by
    simp [v,cosh_eq]; ring
  simp_rw [bit,prod_mul_distrib,prod_const,card_univ,Fintype.card_fun,Fintype.card_bool]
  push_cast; rw [mul_div_cancel_left₀ _ (by positivity)]
  calc _ ≤ ∏ j, exp ((s*a j)^2/2) :=
            prod_le_prod₀ (fun _ _ => (cosh_pos _).le) fun _ _ => cosh_le_exp_half_sq _
       _ = _ := by rw [← exp_sum]; congr 1; simp_rw [mul_pow,← sum_div,← mul_sum]

/-- **Uniform random signs admit a simultaneous approximation in a prescribed Walsh band.**
Retain a nonempty proper family $F$ of $M$ frequencies on a cube of size $N$. Multiply the
usual Walsh projection onto $F$ by $N/M$. For a uniform sign table the probability that
its error reaches $t>0$ anywhere is at most $2N\exp(-t^2/(2(N/M-1)))$. The same family
of coefficients approximates all inputs of the sampled table.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.15(a–c), pp. 135–136, which asks for a band-supported
approximation to a uniform random sign table when few frequencies are missing. The explicit
failure probability for the normalized band projection at arbitrary positive tolerance and any
nonempty proper frequency family is proved here; the degree-threshold consequence is not
claimed. -/
theorem random_walsh_band_approximation {n : ℕ} (F : Finset (Finset (Fin n))) (hF : F.Nonempty)
    (proper : F.card < 2 ^ n) (t : ℝ) (ht : 0 < t) :
    let M := (F.card : ℝ); let N := (2:ℝ)^n
    let P := fun (z : BoolCube n → Bool) x => (N/M) * ∑ S ∈ F,
      boolFourierCoeff n (fun y => cubeVal (z y)) S * cubeChi n S x
    (𝔼 z : BoolCube n → Bool, if ∃ x, t ≤ |P z x - cubeVal (z x)| then (1:ℝ) else 0) ≤
      2*N*exp (-t^2/(2*(N/M-1))) := by
  classical
  intro M N P
  have mp : 0 < M := Nat.cast_pos.mpr hF.card_pos
  have np : 0 < N := by dsimp [N]; positivity
  let V := N/M-1
  have vp : 0 < V := sub_pos.mpr ((one_lt_div mp).mpr (by dsimp [M,N]; exact_mod_cast proper))
  let K := fun x y : BoolCube n => (∑ S ∈ F, cubeChi n S x * cubeChi n S y) / M
  have diag x : K x x = 1 := by dsimp [K]; simp [M,hF.ne_empty]
  have norm x : (∑ y, (K x y)^2) = N / M := by
    have row y : (∑ S ∈ F, cubeChi n S x * cubeChi n S y)^2 =
        ∑ S ∈ F, ∑ T ∈ F, (cubeChi n S x * cubeChi n T x) * (cubeChi n S y * cubeChi n T y) := by
      rw [sq,sum_mul_sum]; apply sum_congr rfl; intro S _; apply sum_congr rfl; intro T _; ring
    dsimp only [K]; simp_rw [div_pow,← sum_div,row]; rw [sum_comm]
    have inn S (hs : S ∈ F) : (∑ y, ∑ T ∈ F, (cubeChi n S x * cubeChi n T x) *
        (cubeChi n S y * cubeChi n T y)) = N := by
      rw [sum_comm]; simp_rw [← mul_sum,sum_cubeChi_mul_cubeChi_eq_ite,mul_ite,mul_zero]
      simp [hs,N]
    rw [sum_congr rfl inn]; simp only [sum_const,nsmul_eq_mul]; change M*N/M^2=N/M; field_simp
  let A := fun x y => if y=x then 0 else K x y
  have budget x : (∑ y, (A x y)^2) = V := by
    have h := sum_erase_add (s := univ) (fun y => (K x y)^2) (mem_univ x)
    rw [diag,one_pow,norm] at h
    dsimp [A,V]; rw [← sum_erase_add _ _ (mem_univ x)]
    simp only [ite_true,zero_pow two_ne_zero,add_zero]
    rw [sum_congr rfl (fun y hy => by rw [ite_eq_right (ne_of_mem_erase hy)])]; linarith
  have err z x : P z x - cubeVal (z x) = ∑ y, A x y * cubeVal (z y) := by
    have whole : P z x = ∑ y, K x y * cubeVal (z y) := by
      dsimp only [P,K]; simp_rw [boolFourierCoeff_eq_sum_div_two_pow, div_mul_eq_mul_div,
        sum_mul, ← sum_div]; rw [sum_comm]; dsimp only [N,M]
      field_simp; congr 1; funext y; apply sum_congr rfl; intro S _; ring
    rw [whole,← sum_erase_add _ _ (mem_univ x),diag,one_mul,add_sub_cancel_right,
      ← sum_erase_add _ _ (mem_univ x)]; simp only [A,ite_true,zero_mul,add_zero]
    apply sum_congr rfl; intro y hy; rw [ite_eq_right (ne_of_mem_erase hy)]
  let s := t/V; have sp : 0<s := div_pos ht vp
  let E := fun z x => P z x-cubeVal (z x)
  let B := fun z x => exp (s*E z x)+exp ((-s)*E z x)
  have point (z) : (if ∃ x, t ≤ |E z x| then (1:ℝ) else 0) * exp (s*t) ≤ ∑ x, B z x := by
    split_ifs with h
    · obtain ⟨x,hx⟩ := h; rw [one_mul]
      apply le_trans _ (single_le_sum
        (fun i _ => add_nonneg (exp_pos _).le (exp_pos _).le) (mem_univ x))
      rcases le_total 0 (E z x) with pos|neg
      · rw [abs_of_nonneg pos] at hx
        exact (exp_le_exp.mpr (by gcongr)).trans (le_add_of_nonneg_right (exp_pos _).le)
      · rw [abs_of_nonpos neg] at hx; apply le_trans _ (le_add_of_nonneg_left (exp_pos _).le)
        apply exp_le_exp.mpr; nlinarith only [mul_le_mul_of_nonneg_left hx sp.le]
    · simp only [zero_mul]; exact sum_nonneg fun i _ => add_nonneg (exp_pos _).le (exp_pos _).le
  have each x (u : ℝ) : (𝔼 z, exp (u*E z x)) ≤ exp (u^2*V/2) := by
    simpa only [E,err,budget] using mgf (A x) u
  have markov := expect_le_expect (s := univ) (fun z _ => point z)
  rw [← expect_mul,expect_sum_comm] at markov
  have row x : (𝔼 z, B z x) ≤ 2*exp (s^2*V/2) := by
    dsimp only [B]; rw [expect_add_distrib]; have neg := each x (-s); rw [neg_sq] at neg
    linarith only [each x s, neg]
  have upper := markov.trans (sum_le_sum (s := univ) fun x _ => row x)
  simp only [sum_const,card_univ,card_boolCube,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at upper
  apply le_trans ((le_div_iff₀ (exp_pos _)).mpr upper)
  change N*(2*exp (s^2*V/2))/exp (s*t) ≤ 2*N*exp (-t^2/(2*V))
  have eq : s^2*V/2-s*t = -t^2/(2*V) := by dsimp [s]; field_simp; ring
  rw [← eq, exp_sub]; exact le_of_eq (by ring)

end BooleanCube
