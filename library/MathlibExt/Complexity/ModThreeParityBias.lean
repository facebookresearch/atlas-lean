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
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private def residue {n : ℕ} (x : BoolCube n) : Fin 3 := ∑ i, if x i then 1 else -1
private noncomputable def corr {n : ℕ} (m : Fin n → Bool) (r : Fin 3) : ℝ :=
  𝔼 x : BoolCube n, ((if residue x=r then (1:ℝ) else 0)-1/3)*
    ∏ i, if m i then cubeVal (x i) else 1
private lemma transfer {n : ℕ} (m : Fin (n + 1) → Bool) (r : Fin 3) :
    corr m r = (corr (fun i => m i.succ) (r-1) +
      (if m 0 then (-1:ℝ) else 1)*corr (fun i => m i.succ) (r+1))/2 := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
  let A (s : Fin 3) (x : BoolCube n) := ((if residue x=s then (1:ℝ) else 0)-1/3)*
    ∏ i, if m i.succ then cubeVal (x i) else 1
  let g (x : BoolCube (n+1)) := ((if residue x=r then (1:ℝ) else 0)-1/3)*
    ∏ i, if m i then cubeVal (x i) else 1
  have stepResidue (b : Bool) x : residue (e (b,x)) = (if b then 1 else -1) + residue x := by
    rw [residue,Fin.sum_univ_succ]; simp [e,residue,Fin.consEquiv_apply]
  have atom s x : g (e (s,x)) = if s then A (r-1) x else
      (if m 0 then (-1:ℝ) else 1)*A (r+1) x := by
    have up : ∀ a r : Fin 3, (1+a=r) ↔ a=r-1 := by decide
    have down : ∀ a r : Fin 3, (-1+a=r) ↔ a=r+1 := by decide
    dsimp only [g,A]; rw [stepResidue,Fin.prod_univ_succ]; cases s <;> cases h : m 0 <;>
      simp [e,Fin.consEquiv_apply,up,down]
  change (𝔼 x, g x) = _
  rw [Fintype.expect_equiv e.symm g (fun p => g (e p)) (fun _ => by simp),
    ← univ_product_univ,expect_product]; simp_rw [atom]
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
  simp only [Bool.false_eq_true,↓reduceIte,Fintype.card_bool,Nat.cast_ofNat, ← mul_expect]
  rfl

private lemma energy {n : ℕ} (m : Fin n → Bool) :
    (∑ r, corr m r) = 0 ∧ (∑ r, corr m r^2) = (2/3)*∏ i, if m i then (3/4:ℝ) else 1/4 := by
  induction n with
  | zero =>
    have eq r : corr m r = (if (0:Fin 3)=r then (1:ℝ) else 0)-1/3 := by simp [corr,residue]
    simp only [eq,Fin.sum_univ_three,Fin.prod_univ_zero]; norm_num
  | succ n ih =>
    let v := fun r => corr (fun i => m i.succ) r
    have p := ih (fun i => m i.succ); change (∑ r, v r)=0 ∧ (∑ r,v r^2)=_ at p
    rw [Fin.sum_univ_three,Fin.sum_univ_three] at p
    have formula (r : Fin 3) : corr m r =
        (v (r-1)+(if m 0 then (-1:ℝ) else 1)*v (r+1))/2 := transfer ..
    rw [Fin.sum_univ_three,Fin.sum_univ_three,Fin.prod_univ_succ]; simp only [formula]
    simp only [show (0:Fin 3)-1=2 by decide,show (0:Fin 3)+1=1 by decide,
      show (1:Fin 3)-1=0 by decide,show (1:Fin 3)+1=2 by decide,
      show (2:Fin 3)-1=1 by decide,show (2:Fin 3)+1=0 by decide]
    cases h : m 0 <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
      constructor <;> nlinarith only [p.1,p.2,congrArg (fun x : ℝ => x^2) p.1]

/-- **Parity-bias energy of the three residue gates.**
For each residue modulo three, consider the indicator that the sum of $n$ input signs has
that residue, centered by subtracting $1/3$. Fix a parity on the coordinate set $S$. The
sum over the three residues of their squared uniform correlations with this parity is
$(2/3)(3/4)^{|S|}(1/4)^{\max\{n-|S|,0\}}$. The three correlations sum to zero. In
particular, the squared correlation of any one centered residue gate is at most
$(4/9)(3/4)^n$. For nonempty $S$ the centering has no effect on the correlation.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Definition 6.2, p. 144, specifies regularity. Exercise 6.21, p. 166, asks
for the Fourier expansion and regularity of the indicator of divisibility by three. The energy
identity across all three centered residue indicators and its individual bounds are proved
here. -/
theorem mod_three_parity_bias (n : ℕ) (S : Finset (Fin n)) :
    let a := fun r : Fin 3 => boolFourierCoeff n (fun x =>
      (if (∑ i, if x i then (1:Fin 3) else -1) = r then (1:ℝ) else 0)-1/3) S
    (∑ r, a r)=0 ∧ (∑ r, a r^2) = (2/3)*(3/4)^S.card*(1/4:ℝ)^(n-S.card) ∧
      ∀ r, a r^2 ≤ (4/9)*(3/4:ℝ)^n := by
  classical
  intro a
  let m (i : Fin n) := decide (i ∈ S)
  have eq r : a r = corr m r := by
    rw [corr]; dsimp only [a]; rw [boolFourierCoeff_eq_expect]; congr 1; funext x
    congr 1
    dsimp only [m,cubeChi]
    simp only [decide_eq_true_eq, ← prod_filter,filter_mem_eq_inter,univ_inter]
  have p := energy m; simp_rw [← eq] at p
  have size : (∏ i, if m i then (3/4:ℝ) else 1/4) = (3/4)^S.card*(1/4:ℝ)^(n-S.card) := by
    rw [prod_ite]; simp [m,show (univ.filter fun i => i ∉ S) = Sᶜ by ext; simp,card_compl,div_pow]
  have up : (∏ i, if m i then (3/4:ℝ) else 1/4) ≤ (3/4:ℝ)^n := by
    have parts : (3/4:ℝ)^n = (3/4)^S.card*(3/4)^(n-S.card) := by
      rw [← pow_add, Nat.add_sub_of_le (show S.card ≤ n by simpa using S.card_le_univ)]
    rw [size,parts]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  refine ⟨p.1,p.2.trans (by rw [size]; ring),?_⟩
  intro r; rw [Fin.sum_univ_three,Fin.sum_univ_three] at p
  fin_cases r <;> dsimp <;> nlinarith [sq_nonneg (a 0-a 1),sq_nonneg (a 1-a 2),
    sq_nonneg (a 2-a 0),congrArg (fun v : ℝ => v*a 0) p.1,
    congrArg (fun v : ℝ => v*a 1) p.1,congrArg (fun v : ℝ => v*a 2) p.1]

end BooleanCube
