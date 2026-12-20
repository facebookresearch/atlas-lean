/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open Real
private lemma mgf {n} (w : Fin n → ℝ) :
    (𝔼 x : BoolCube n, exp (∑ j,w j*cubeVal (x j))) ≤ exp ((∑ j,w j^2)/2) := by
  have fac (F : Fin n → Bool → ℝ) : (𝔼 x : BoolCube n, ∏ j,F j (x j)) = ∏ j,𝔼 b,F j b := by
    simp only [Fintype.expect_eq_sum_div_card,BoolCube,Fintype.card_fun,Fintype.card_fin,
      Nat.cast_pow,prod_div_distrib,prod_const,card_univ, ← Fintype.prod_sum]
  simp_rw [Real.exp_sum]; rw [fac (fun j b => exp (w j*cubeVal b)),Finset.sum_div,Real.exp_sum]
  let A j := 𝔼 b, exp (w j*cubeVal b)
  have le j : A j ≤ exp (w j^2/2) := by
    dsimp only [A]; rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
    simpa [cosh_eq] using cosh_le_exp_half_sq (w j)
  have pos j : 0 ≤ A j := expect_nonneg fun b _ => (exp_pos _).le
  have prod (S : Finset (Fin n)) : (∏ j ∈ S,A j) ≤ ∏ j ∈ S,exp (w j^2/2) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S out ih => simp only [prod_insert out]; exact mul_le_mul (le j) ih
                             (prod_nonneg fun k _ => pos k) (exp_pos _).le
  exact prod univ

open Classical in
/-- **Other singleton coefficients of a near-dictator have little mass.**
Let a sign-valued truth table on uniform $n$-bit inputs differ from a specified signed
coordinate on a fraction $p>0$ of inputs. The squared Fourier coefficients of the other
singletons sum to at most $8p^2\ln(1/p)$. Consequently the deficit of total singleton
weight from one is at least $4p(1-p)-8p^2\ln(1/p)$. The table may be biased; the chosen
signed coordinate need not minimize disagreement.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Theorem 5.33 and its proof, pp. 129–130, refine a closeness bound for a
nearly first-level function. Remark 5.28, p. 126, gives the natural-log level-one inequality.
The stated finite spill and deficit estimates in terms of the actual disagreement with a
supplied signed coordinate are proved here. -/
theorem signed_dictator_spectral_spill {n} (f : BoolCube n → ℝ) (sg : ∀ x, f x = 1 ∨ f x = -1)
    (i : Fin n) (s : ℝ) (ss : s = 1 ∨ s = -1) :
    let p := boolDist f (fun x => s*cubeVal (x i))
    0 < p → (∑ j ∈ univ.erase i, boolFourierCoeff n f {j}^2) ≤ 8*p^2*log (1/p) ∧
      4*p*(1-p)-8*p^2*log (1/p) ≤ 1-∑ j : Fin n,boolFourierCoeff n f {j}^2 := by
  classical
  intro p pp
  let E x : ℝ := if f x ≠ s*cubeVal (x i) then 1 else 0
  have prob : (𝔼 x,E x)=p := rfl
  let z (x : BoolCube n) (j : Fin n) := if j=i then x i else (x i == x j)
  have inv : Function.Involutive z := by
    intro x; funext j; by_cases same : j=i <;> cases a : x i <;> cases b : x j <;> simp_all [z]
  let w j := if j=i then 0 else (𝔼 x,E x*cubeVal (z x j))/p
  let W := ∑ j,w j^2
  let L x := ∑ j,w j*cubeVal (z x j)
  have wm j : w j*(𝔼 x,E x*cubeVal (z x j))=p*w j^2 := by
    dsimp [w]; split <;> field_simp; ring
  have mean : (𝔼 x,E x*L x)=p*W := by
    dsimp [L,W]; simp_rw [mul_sum,expect_sum_comm]; apply sum_congr rfl
    intro j _; simp_rw [mul_left_comm (E _) (w j), ← mul_expect,wm]
  have upper : (𝔼 x,exp (L x)) ≤ exp (W/2) := by
    apply le_trans (le_of_eq (Fintype.expect_bijective z inv.bijective _ _ (fun _ => rfl))) (mgf w)
  have one x : E x*(exp W)*(1+(L x-W)) ≤ exp (L x) := by
    dsimp only [E]; split
    · simp only [one_mul]; conv_rhs => rw [show L x=W+(L x-W) by ring,exp_add]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le; linarith [add_one_le_exp (L x-W)]
    · simp [le_of_lt (exp_pos _)]
  have expand x : E x*exp W*(1+(L x-W)) = exp W*(E x+E x*L x-W*E x) := by ring
  have low := expect_le_expect (s := univ) fun x _ => one x
  simp only [expand, ← mul_expect,expect_sub_distrib,expect_add_distrib,mean,prob] at low
  have key : p*exp W ≤ exp (W/2) := by nlinarith only [low,upper]
  have logle := Real.log_le_log (mul_pos pp (exp_pos W)) key
  rw [log_mul pp.ne' (exp_pos _).ne',log_exp,log_exp] at logle
  have energy : W ≤ 2*log (1/p) := by rw [one_div,log_inv]; linarith
  have signed x : f x = s*cubeVal (x i)*(1-2*E x) := by
    rcases sg x with h|h <;> rcases ss with rfl|rfl <;> cases q : x i <;> norm_num [E,h,q]
  have coeff j (ne : j ≠ i) : boolFourierCoeff n f {j} = -2*s*p*w j := by
    have cross x : f x*cubeVal (x j) = s*(cubeChi n {i} x*cubeChi n {j} x) -
        2*s*(E x*cubeVal (z x j)) := by
      conv_lhs => rw [signed]
      cases hi : x i <;> cases hj : x j <;> simp [z,ne,hi,hj] <;> ring
    have orth : (𝔼 x,cubeChi n {i} x*cubeChi n {j} x)=0 := by
      rw [← boolFourierCoeff_eq_expect,boolFourierCoeff_cubeChi]; simp [ne.symm]
    simp only [cubeChi_singleton] at orth
    rw [boolFourierCoeff_eq_expect]; simp only [cubeChi_singleton,cross,expect_sub_distrib,
      ← mul_expect,orth,w,ne,ite_false]; field_simp; ring
  have mass : (∑ j ∈ univ.erase i, boolFourierCoeff n f {j}^2) = 4*p^2*W := by
    have sum : (∑ j ∈ univ.erase i, w j^2)=W := by
      dsimp only [W]; rw [← add_sum_erase univ (fun j => w j^2) (mem_univ i)]; simp [w]
    rw [← sum,mul_sum]; apply sum_congr rfl; intro j hj; rw [coeff j (mem_erase.mp hj).1]
    rcases ss with rfl|rfl <;> ring
  have diag : boolFourierCoeff n f {i}=s*(1-2*p) := by
    have d x : f x*cubeChi n {i} x=s*(1-2*E x) := by
      conv_lhs => rw [signed]
      cases hi : x i <;> simp [hi]
    rw [boolFourierCoeff_eq_expect]
    simp only [d, ← mul_expect,expect_sub_distrib,prob,Fintype.expect_const]
  have bound := mul_le_mul_of_nonneg_left energy (by positivity : 0≤4*p^2)
  refine ⟨by rw [mass]; linarith only [bound],?_⟩
  rw [← add_sum_erase univ (fun j => boolFourierCoeff n f {j}^2) (mem_univ i),mass,diag]
  rcases ss with rfl|rfl <;> nlinarith only [bound]

end BooleanCube
