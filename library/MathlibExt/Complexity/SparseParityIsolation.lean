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

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma halve {n : ℕ} (F : Finset (Finset (Fin n))) {S} (hs : S ∈ F) (large : 1 < F.card) :
    ∃ x : BoolCube n, 2*(F.filter fun U => cubeChi n U x = cubeChi n S x).card ≤ F.card := by
  classical
  let count x := (F.filter fun U => cubeChi n U x = cubeChi n S x).card
  have test U x : (if cubeChi n U x = cubeChi n S x then (1:ℝ) else 0) =
      (1+cubeChi n U x*cubeChi n S x)/2 := by
    rcases cubeChi_eq_one_or_neg_one U x with a|a <;>
      rcases cubeChi_eq_one_or_neg_one S x with b|b <;> norm_num [a,b]
  have avg U : (𝔼 x, if cubeChi n U x = cubeChi n S x then (1:ℝ) else 0) =
      (1+(if U=S then 1 else 0))/2 := by
    simp_rw [test,div_eq_mul_inv]; rw [← expect_mul,expect_add_distrib,Fintype.expect_const,
      Fintype.expect_eq_sum_div_card,sum_cubeChi_mul_cubeChi_eq_ite]
    by_cases e : U=S <;> simp [e,BoolCube]
  have num x : (count x:ℝ) = ∑ U ∈ F, if cubeChi n U x = cubeChi n S x then 1 else 0 := by
    simp [count,sum_boole]
  have mean : (𝔼 x, (count x:ℝ)) = ((F.card:ℝ)+1)/2 := by
    simp_rw [num,expect_sum_comm,avg]; simp_rw [div_eq_mul_inv]
    rw [← sum_mul,sum_add_distrib]; simp [hs]
  by_contra! fail
  have ge x : ((F.card:ℝ)+1)/2 ≤ count x := by
    have hn : F.card+1 ≤ 2*count x := fail x
    exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (Nat.mul_comm .. ▸ hn))
  have idc : count (fun _ => true) = F.card := by simp [count,cubeChi]
  have lt := expect_lt_expect (s := univ) (f := fun _ : BoolCube n => ((F.card:ℝ)+1)/2)
    (g := fun x => (count x:ℝ)) (fun x _ => ge x) ⟨fun _ => true,mem_univ _,by
      rw [idc]
      have pos : (1:ℝ)<F.card := by exact_mod_cast large
      linarith⟩
  rw [Fintype.expect_const,mean] at lt; exact lt_irrefl _ lt

private lemma separate {n} (k : ℕ) (F : Finset (Finset (Fin n))) {S} (hs : S ∈ F)
    (lim : F.card < 2 ^ (k + 1)) : ∃ y : Fin k → BoolCube n, ∀ U ∈ F,
      (∀ i, cubeChi n U (y i) = cubeChi n S (y i)) → U=S := by
  classical
  induction k generalizing F with
  | zero => exact ⟨Fin.elim0,fun U h _ => card_le_one_iff.mp (by norm_num at lim; omega) h hs⟩
  | succ k ih =>
    by_cases tiny : F.card ≤ 1
    · exact ⟨fun _ _ => true,fun U h _ => card_le_one_iff.mp tiny h hs⟩
    obtain ⟨v,cut⟩ := halve F hs (by omega)
    let G := F.filter fun U => cubeChi n U v = cubeChi n S v
    have small : G.card < 2 ^ (k + 1) := by change 2*G.card ≤ _ at cut; rw [pow_succ] at lim; omega
    obtain ⟨y,uniq⟩ := ih G (by simp [G,hs]) small
    exact ⟨Fin.cons v y,fun U h a => uniq U (mem_filter.mpr ⟨h,by simpa using a 0⟩)
      (fun i => by simpa using a i.succ)⟩

private noncomputable def word {n k : ℕ} (y : Fin k → BoolCube n) (b : Fin k → Bool) (i : Fin n) :=
  decide ((∏ j, if b j then (1:ℝ) else cubeVal (y j i)) = 1)
private lemma eval_word {n k : ℕ} (y : Fin k → BoolCube n) (b : Fin k → Bool) (U : Finset (Fin n)) :
    cubeChi n U (word y b) = ∏ j, if b j then 1 else cubeChi n U (y j) := by
  have bit i : cubeVal (word y b i) = ∏ j, if b j then 1 else cubeVal (y j i) := by
    let p := ∏ j, if b j then (1:ℝ) else cubeVal (y j i)
    have h : |p|=1 := by simp only [p,abs_prod]; apply prod_eq_one; intro j _; split <;> simp
    change cubeVal (decide (p=1)) = p
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with eq|eq <;> norm_num [eq]
  dsimp only [cubeChi]; simp_rw [bit]; rw [prod_comm]; apply prod_congr rfl
  intro j _; cases b j <;> simp

/-- **Exact extraction of one coefficient from a supplied sparse spectrum.**
Suppose all nonzero parity coefficients of a real table on the uniform $n$-bit sign cube
lie in a known family $F$ of fewer than $2^{k+1}$ frequencies. For any chosen $S\in F$
there exist $k$ sign words whose parity responses distinguish $S$ from every other member
of $F$. At the $2^k$ products of subcollections of those words (multiplicities retained,
empty product all positive), average the table value times the $S$-parity. This average
is exactly $\hat f(S)$. The words may depend on $F$ and $S$, not on the table values.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 3.32(a–b), p. 89, asks about retaining a coefficient under a
restriction and about granularity; Theorem 6.43, p. 159, concerns exact learning of sparse
sign functions. The finite extraction certificate for a real table with supplied support is
proved here. -/
theorem sparse_parity_isolation {n k : ℕ} (F : Finset (Finset (Fin n))) {S} (hs : S ∈ F)
    (lim : F.card < 2 ^ (k + 1)) : ∃ y : Fin k → BoolCube n,
      (∀ U ∈ F, (∀ i, cubeChi n U (y i) = cubeChi n S (y i)) → U=S) ∧
      ∀ f : BoolCube n → ℝ, (∀ U ∉ F, boolFourierCoeff n f U=0) →
        let x := fun (b : Fin k → Bool) (l : Fin n) =>
          decide ((∏ j, if b j then (1:ℝ) else cubeVal (y j l)) = 1)
        (𝔼 b, f (x b)*cubeChi n S (x b)) = boolFourierCoeff n f S := by
  classical
  obtain ⟨y,uniq⟩ := separate k F hs lim
  refine ⟨y,uniq,?_⟩; intro f support x
  have orth U (h : U ∈ F) : (𝔼 b, cubeChi n U (x b)*cubeChi n S (x b)) = if U=S then 1 else 0 := by
    change (𝔼 b, cubeChi n U (word y b)*cubeChi n S (word y b)) = _
    simp_rw [eval_word, ← prod_mul_distrib]
    let a (j : Fin k) (v : Bool) := (if v then 1 else cubeChi n U (y j)) *
      (if v then 1 else cubeChi n S (y j))
    have fac : (𝔼 b : Fin k → Bool, ∏ j, a j (b j)) = ∏ j, 𝔼 v, a j v := by
      simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
        prod_div_distrib,prod_const,card_univ, ← Fintype.prod_sum]
    have inner j : (𝔼 v : Bool, a j v) =
        (1+cubeChi n U (y j)*cubeChi n S (y j))/2 := by
      rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]; simp [a]
    rw [fac]; simp_rw [inner]; by_cases e : U=S
    · subst U; simp [cubeChi_mul_self]
    · obtain ⟨j,ne⟩ := not_forall.mp (fun all => e (uniq U h all))
      rw [ite_eq_right e]; apply prod_eq_zero (mem_univ j)
      have opp (a b : ℝ) (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) (diff : a≠b) :
          (1+a*b)/2=0 := by
        rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num at *
      exact opp _ _ (cubeChi_eq_one_or_neg_one ..) (cubeChi_eq_one_or_neg_one ..) ne
  have expand b : f (x b) = ∑ U ∈ F, boolFourierCoeff n f U*cubeChi n U (x b) := by
    rw [← sum_boolFourierCoeff_mul_cubeChi f (x b)]; symm; apply sum_subset (subset_univ _)
    intro U _ h; simp [support _ h]
  simp_rw [expand,sum_mul,expect_sum_comm,mul_assoc, ← mul_expect];
  rw [sum_congr rfl (fun U h => congrArg (boolFourierCoeff n f U * ·) (orth U h))]; simp [hs]

end BooleanCube
