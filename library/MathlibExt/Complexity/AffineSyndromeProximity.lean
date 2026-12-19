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
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private noncomputable def pack {n h : ℕ} (row : Fin h → BoolCube n) (J : Finset (Fin h))
    (i : Fin n) :=
  decide (∏ j ∈ J, cubeVal (row j i) = 1)
private lemma prod_sign {I : Type*} (s : Finset I) (g : I → ℝ) (sg : ∀ i, g i = 1 ∨ g i = -1) :
    (∏ i ∈ s, g i) = 1 ∨ (∏ i ∈ s, g i) = -1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    rcases sg a with h|h <;> rcases ih with t|t <;> norm_num [h,t]
private lemma encoded {n h} (row : Fin h → BoolCube n) (J : Finset (Fin h)) (S : Finset (Fin n)) :
    cubeChi n S (pack row J) = ∏ j ∈ J, cubeChi n S (row j) := by
  have bit i : cubeVal (pack row J i) = ∏ j ∈ J, cubeVal (row j i) := by
    have sg j : cubeVal (row j i)=1 ∨ cubeVal (row j i)= -1 := by cases row j i <;> simp
    rcases prod_sign J _ sg with e|e <;> norm_num [pack,e]
  dsimp only [cubeChi]; simp_rw [bit]; rw [prod_comm]
private lemma correctPair {n} (S : Finset (Fin n)) (g : BoolCube n → ℝ) (y : BoolCube n) :
    (𝔼 x, if g x*g (cubeMul x y) ≠ cubeChi n S y then (1:ℝ) else 0) ≤
      2*boolDist g (cubeChi n S) := by
  let bad x := if g x ≠ cubeChi n S x then (1:ℝ) else 0
  have pt x : (if g x*g (cubeMul x y) ≠ cubeChi n S y then (1:ℝ) else 0) ≤
      bad x + bad (cubeMul x y) := by
    dsimp only [bad]; split_ifs <;> norm_num
    rename_i ne a b; push Not at a b
    rw [a,b,cubeChi_cubeMul, ← mul_assoc,cubeChi_mul_self,one_mul] at ne; contradiction
  have le := expect_le_expect (s := univ) fun x _ => pt x
  rw [expect_add_distrib,expect_comp_cubeMul] at le
  change _ ≤ boolDist g _ + boolDist g _ at le; linarith

/-- **A three-probe proximity proof for affine parity checks.**
An $n$-bit word with $n>0$ is encoded by the positions carrying a negative sign. A finite
list of $h$ checks prescribes the parity on specified coordinate sets, with either right-hand
side. A proof is a table of $2^n$ signs. Choose equally among BLR linearity, checking a
uniform random subset of equations together, or checking a uniform word position. The last
two tests recover one parity answer from a pair of translated proof probes; the position
test also reads that input bit. A satisfying word has a perfectly accepted proof. For
$0\le\varepsilon\le1$, rejection at most $\varepsilon/24$ implies the word differs from
some satisfying word on at most an $\varepsilon$ fraction of its coordinates.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 7.16, p. 197, asks for a three-query, length-$2^n$ proximity system
for affine subspaces with positive constant rejection rate. The explicit parity-check verifier
and its $1/24$ guarantee are proved here; no general circuit reduction is asserted. -/
theorem affine_syndrome_proximity {n h : ℕ} [NeZero n] (row : Fin h → BoolCube n)
    (rhs : Fin h → Bool) :
    let valid := fun S : Finset (Fin n) => ∀ j, cubeChi n S (row j) = cubeVal (rhs j)
    let word := fun (S : Finset (Fin n)) (i : Fin n) => if i ∈ S then (-1:ℝ) else 1
    let reject := fun (w : Fin n → Bool) (g : BoolCube n → ℝ) => (1-blrAcceptProb g +
      (𝔼 J : Finset (Fin h), 𝔼 x,
        if g x*g (cubeMul x (fun i => decide (∏ j ∈ J, cubeVal (row j i) = 1))) ≠
        (∏ j ∈ J, cubeVal (rhs j)) then (1:ℝ) else 0) + (𝔼 i : Fin n, 𝔼 x,
        if g x*g (cubeMul x (fun t => decide (t ≠ i))) ≠ cubeVal (w i) then (1:ℝ) else 0))/3
    (∀ S, valid S → reject (fun i => decide (i ∉ S)) (cubeChi n S) = 0) ∧
      ∀ w g, (∀ x, g x = 1 ∨ g x = -1) → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → reject w g ≤ ε/24 →
        ∃ S, valid S ∧ (𝔼 i, if cubeVal (w i) ≠ word S i then (1:ℝ) else 0) ≤ ε := by
  classical
  intro valid word reject
  let unit (i t : Fin n) := decide (t ≠ i)
  have single S i : cubeChi n S (unit i) = word S i := by
    simp only [cubeChi,unit,word]; by_cases h : i ∈ S
    · rw [ite_eq_left h, ← mul_prod_erase S _ h]
      simp only [ne_eq,not_true_eq_false,decide_false,cubeVal_false];
      rw [prod_eq_one (fun j hj => by simp [(mem_erase.mp hj).1])]; ring
    · rw [ite_eq_right h]
      exact prod_eq_one fun j hj => by simp [show j ≠ i from fun e => h (e ▸ hj)]
  have pair S x y : cubeChi n S x * cubeChi n S (cubeMul x y) = cubeChi n S y := by
    rw [cubeChi_cubeMul, ← mul_assoc,cubeChi_mul_self,one_mul]
  constructor
  · intro S yes; have blr : blrAcceptProb (cubeChi n S)=1 := by simp [blrAcceptProb,cubeChi_cubeMul]
    have all J : cubeChi n S (pack row J) = ∏ j ∈ J, cubeVal (rhs j) := by
      rw [encoded]; exact prod_congr rfl fun j _ => yes j
    have coordinate i : word S i = cubeVal (decide (i ∉ S)) := by
      by_cases m : i ∈ S <;> simp [word,m]
    dsimp only [reject]
    change (1-blrAcceptProb _ + (𝔼 J, 𝔼 x,
      if _*cubeChi n S (cubeMul x (pack row J)) ≠ _ then (1:ℝ) else 0) +
      (𝔼 i, 𝔼 x, if _*cubeChi n S (cubeMul x (unit i)) ≠ _ then (1:ℝ) else 0))/3=0
    simp [blr,pair,all,single,coordinate]
  intro w g sign ε _ he small
  let check (y : BoolCube n) (b : ℝ) := 𝔼 x, if g x*g (cubeMul x y) ≠ b then (1:ℝ) else 0
  let A := 1-blrAcceptProb g
  let B := 𝔼 J, check (pack row J) (∏ j ∈ J, cubeVal (rhs j))
  let C := 𝔼 i, check (unit i) (cubeVal (w i))
  change (A+B+C)/3 ≤ ε/24 at small
  have b0 : 0 ≤ B := expect_nonneg fun J _ => expect_nonneg fun x _ => by split <;> norm_num
  have c0 : 0 ≤ C := expect_nonneg fun i _ => expect_nonneg fun x _ => by split <;> norm_num
  have a0 : 0 ≤ A := by
    apply sub_nonneg.mpr; apply expect_le univ_nonempty; intro x _
    exact expect_le univ_nonempty fun y _ => by split <;> norm_num
  obtain ⟨S,close⟩ := blr_test sign (ε := A) (by dsimp [A]; linarith)
  have point y b : (if cubeChi n S y ≠ b then (1:ℝ) else 0) ≤ check y b + 2*A := by
    have le := expect_le_expect (s := univ) fun x _ =>
      show (if cubeChi n S y ≠ b then (1:ℝ) else 0) ≤
        (if g x*g (cubeMul x y) ≠ b then 1 else 0) +
          (if g x*g (cubeMul x y) ≠ cubeChi n S y then 1 else 0) by split_ifs <;> grind
    rw [Fintype.expect_const,expect_add_distrib] at le; linarith [correctPair S g y]
  have legal : valid S := by
    by_contra no; change ¬∀ j, _ at no; obtain ⟨j,bad⟩ := not_forall.mp no
    let fail J := if cubeChi n S (pack row J) ≠ (∏ t ∈ J,cubeVal (rhs t)) then (1:ℝ) else 0
    let toggle (J : Finset (Fin h)) := if j ∈ J then J.erase j else insert j J
    have inv : Function.Involutive toggle := by intro J; by_cases m : j ∈ J <;> simp [toggle,m]
    have comp J : fail J + fail (toggle J) = 1 := by
      have flip (K : Finset (Fin h)) (out : j ∉ K) : fail K + fail (insert j K) = 1 := by
        have toggles (u v a b : ℝ) (su : u=1 ∨ u= -1) (sv : v=1 ∨ v= -1)
            (sa : a=1 ∨ a= -1) (sb : b=1 ∨ b= -1) (dif : u ≠ v) :
            (if a ≠ b then (1:ℝ) else 0) + (if u*a ≠ v*b then 1 else 0) = 1 := by
          rcases su with rfl|rfl <;> rcases sv with rfl|rfl <;>
            rcases sa with rfl|rfl <;> rcases sb with rfl|rfl <;> norm_num at *
        simp only [fail,encoded,prod_insert out]; apply toggles
        · exact cubeChi_eq_one_or_neg_one ..
        · cases rhs j <;> simp
        · exact prod_sign K _ fun t => cubeChi_eq_one_or_neg_one S (row t)
        · exact prod_sign K _ fun t => by cases rhs t <;> simp
        · exact bad
      by_cases m : j ∈ J
      · simpa [toggle,m,add_comm] using flip (J.erase j) (by simp)
      · simpa [toggle,m] using flip J m
    have avg := congrArg (fun F : Finset (Fin h) → ℝ => 𝔼 J,F J) (funext comp)
    change (𝔼 J, (fail J+fail (toggle J))) = 𝔼 _J : Finset (Fin h), (1:ℝ) at avg
    rw [expect_add_distrib,Fintype.expect_equiv (inv.toPerm toggle)
      (fun J => fail (toggle J)) fail (fun _ => rfl),Fintype.expect_const] at avg
    have le := expect_le_expect (s := univ) (fun J _ =>
      point (pack row J) (∏ t ∈ J,cubeVal (rhs t)))
    rw [expect_add_distrib,Fintype.expect_const] at le; change (𝔼 J,fail J) ≤ B+2*A at le; linarith
  refine ⟨S,legal,?_⟩
  have le := expect_le_expect (s := univ) (fun i _ => point (unit i) (cubeVal (w i)))
  simp only [single,expect_add_distrib,Fintype.expect_const] at le; change _ ≤ C+2*A at le
  simpa only [ne_comm] using le.trans (show C+2*A ≤ ε by linarith)

end BooleanCube
