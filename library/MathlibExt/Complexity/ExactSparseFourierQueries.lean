/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open Polynomial

private def supp {m} (v : Fin m → ZMod 2) := univ.filter fun j => v j ≠ 0
private def phase {m} (v : Fin m → ZMod 2) (x : BoolCube m) := cubeChi m (supp v) x
private lemma ph_add {m} (v u : Fin m → ZMod 2) (x) : phase (v+u) x = phase v x * phase u x := by
  have ex (v : Fin m → ZMod 2) : phase v x = ∏ j, if v j ≠ 0 then cubeVal (x j) else 1 := by
    simp [phase,supp,cubeChi,prod_filter]
  rw [ex,ex,ex, ← prod_mul_distrib]; apply prod_congr rfl; intro j _
  have cases₂ (a : ZMod 2) : a=0 ∨ a=1 := (by decide : ∀ a : ZMod 2, a=0 ∨ a=1) a
  rcases cases₂ (v j) with a|a <;> rcases cases₂ (u j) with b|b <;>
    norm_num [a,b,show (1:ZMod 2)+1=0 by decide]
private lemma ph_sum {m} {A : Type*} (s : Finset A) (v : A → Fin m → ZMod 2) (x) :
    phase (∑ i ∈ s, v i) x = ∏ i ∈ s, phase (v i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase,supp,cubeChi]
  | insert i s hi ih => simp [hi,ph_add,ih]
private lemma ph_orth {m} (v u : Fin m → ZMod 2) : (𝔼 x, phase v x * phase u x) =
    if v=u then 1 else 0 := by
  have eq : supp v = supp u ↔ v = u := by
    constructor
    · intro h; funext i; have at_i := Finset.ext_iff.mp h i
      simp [supp] at at_i
      exact (by decide : ∀ a b : ZMod 2, (a=0 ↔ b=0) → a=b) _ _ (by tauto)
    · rintro rfl; rfl
  simp only [phase,Fintype.expect_eq_sum_div_card,sum_cubeChi_mul_cubeChi_eq_ite,eq]
  by_cases e : v=u <;> simp [e,BoolCube]
private noncomputable def code {F : Type*} [Field F] {n} (S : Finset (Fin n)) : F[X] :=
  ∑ i ∈ S, X^(i.val)
private lemma coeff_code {F : Type*} [Field F] {n} (S : Finset (Fin n)) (i : Fin n) :
    (code (F := F) S).coeff i.val = if i ∈ S then 1 else 0 := by
  simp only [code,finsetSum_coeff,coeff_X_pow,Fin.val_inj]; simp

/-- **Fixed queries identify a Fourier-sparse table.** Write a finite field $K$ in $m$ binary
coordinates by a linear bijection. Let $n,s$ be natural numbers with $|K|>2sn$. Consider two
real functions on $n$ input signs, each with at most $s$ nonzero Fourier coefficients (uniform
means against products of coordinate signs). For $a\in K$ and an $m$-bit sign vector $b$,
query the input whose $i$th sign is the product of $b_j$ over the nonzero binary coordinates
$j$ of $a^i$, with $0\le i<n$. If the functions agree at all these $|K|2^m$ query positions,
they agree at every input. This query list does not depend on the answers.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Theorem 6.43, p. 159, gives a deterministic exact learner for sign-valued
Fourier-sparse targets; Theorem 6.30, pp. 153–154, constructs small-bias multisets. The fixed
tests from the supplied field distinguishing arbitrary real-valued sparse targets are proved
here. -/
theorem sparse_fourier_queries_identify {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {n m s : ℕ} (bits : F ≃ₗ[ZMod 2] (Fin m → ZMod 2)) (large : 2 * s * n < Fintype.card F)
    (f g : BoolCube n → ℝ) (sf : (univ.filter (fun S => boolFourierCoeff n f S ≠ 0)).card ≤ s)
    (sg : (univ.filter (fun S => boolFourierCoeff n g S ≠ 0)).card ≤ s) :
    let q := fun (a : F) (b : BoolCube m) (i : Fin n) =>
      decide (cubeChi m (univ.filter (fun j => bits (a^i.val) j ≠ 0)) b = 1)
    (∀ a b, f (q a b) = g (q a b)) → f = g := by
  classical
  intro q agree
  let v (a : F) (S : Finset (Fin n)) := bits ((code S).eval a)
  have char (a b S) : cubeChi n S (q a b) = phase (v a S) b := by
    have bit (i : Fin n) : cubeVal (q a b i) = phase (bits (a^i.val)) b := by
      change cubeVal (decide (phase (bits (a^i.val)) b = 1)) = phase (bits (a^i.val)) b
      rcases cubeChi_eq_one_or_neg_one (supp (bits (a^i.val))) b with e|e <;>
        dsimp only [phase] <;> norm_num [e]
    simp only [v,code,eval_finsetSum,eval_pow,eval_X,map_sum,ph_sum,cubeChi,bit]
  let c S := boolFourierCoeff n f S - boolFourierCoeff n g S
  let A := univ.filter (fun S => c S ≠ 0)
  have num : A.card ≤ 2*s := by
    have sub : A ⊆ univ.filter (fun S => boolFourierCoeff n f S ≠ 0) ∪
        univ.filter (fun S => boolFourierCoeff n g S ≠ 0) := by
      intro S hs; by_contra h
      simp only [mem_union,mem_filter,mem_univ,true_and,not_or,not_not] at h
      exact (mem_filter.mp hs).2 (by simp [c,h])
    exact ((card_le_card sub).trans (card_union_le ..)).trans (by omega)
  have collision (S T : Finset (Fin n)) (ne : T ≠ S) :
      (univ.filter (fun a : F => v a T = v a S)).card ≤ n := by
    let p : F[X] := code T - code S
    have nz : p ≠ 0 := by
      intro h; apply ne; ext i
      have eq := congrArg (fun z : F[X] => z.coeff i.val) (sub_eq_zero.mp h)
      simp only [coeff_code] at eq; by_cases t : i ∈ T <;> by_cases u : i ∈ S <;> simp_all
    have dg (U : Finset (Fin n)) : (code (F := F) U).natDegree ≤ n :=
      natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_X_pow_le _).trans i.isLt.le
    refine (card_le_degree_of_subset_roots (p := p) ?_).trans
      ((natDegree_sub_le ..).trans (max_le (dg _) (dg _)))
    intro a ha; rw [mem_roots nz,IsRoot]; simp only [p,eval_sub,sub_eq_zero]
    exact bits.injective (mem_filter.mp ha).2
  have zero S : c S = 0 := by
    by_contra non
    have hS : S ∈ A := mem_filter.mpr ⟨mem_univ _,non⟩
    let bad := (A.erase S).biUnion fun T => univ.filter (fun a : F => v a T = v a S)
    have small : bad.card < Fintype.card F := by
      apply lt_of_le_of_lt _ large
      calc _ ≤ _ := card_biUnion_le
           _ ≤ ∑ _T ∈ A.erase S, n := sum_le_sum fun T ht => collision S T (mem_erase.mp ht).1
           _ ≤ _ := by simp only [sum_const,smul_eq_mul]
                       exact Nat.mul_le_mul_right _ ((card_le_card (erase_subset ..)).trans num)
    obtain ⟨a,ha⟩ : ∃ a : F, a ∉ bad := by
      by_contra! h; exact small.not_ge (by rw [eq_univ_of_forall h,card_univ])
    have unique (T) (ht : T ∈ A) (h : v a T = v a S) : T = S := by
      by_contra ne
      exact ha (mem_biUnion.mpr ⟨T,mem_erase.mpr ⟨ne,ht⟩,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    have ex b : ∑ T, c T * phase (v a T) b = 0 := by
      simp only [c,sub_mul,sum_sub_distrib, ← char,sum_boolFourierCoeff_mul_cubeChi,agree,sub_self]
    have eq : (𝔼 b, (∑ T, c T * phase (v a T) b) * phase (v a S) b) = 0 := by simp [ex]
    simp only [sum_mul,mul_assoc,expect_sum_comm, ← mul_expect,ph_orth] at eq
    rw [sum_eq_single S] at eq
    · exact non (by simpa using eq)
    · intro T _ ne; by_cases z : c T = 0
      · simp [z]
      · have different : v a T ≠ v a S := fun h => ne (unique T (mem_filter.mpr ⟨mem_univ _,z⟩) h)
        simp [different]
    · simp
  funext x; rw [← sum_boolFourierCoeff_mul_cubeChi f x, ← sum_boolFourierCoeff_mul_cubeChi g x]
  exact sum_congr rfl fun S _ => congrArg (· * cubeChi n S x) (sub_eq_zero.mp (zero S))

private lemma query_set_from_field {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {n m s B : ℕ} (bits : F ≃ₗ[ZMod 2] (Fin m → ZMod 2)) (large : 2 * s * n < Fintype.card F)
    (small : Fintype.card F * 2 ^ m ≤ B) : ∃ Q : Finset (BoolCube n), Q.card ≤ B ∧
      ∀ f g : BoolCube n → ℝ, (univ.filter (fun S => boolFourierCoeff n f S ≠ 0)).card ≤ s →
        (univ.filter (fun S => boolFourierCoeff n g S ≠ 0)).card ≤ s →
        (∀ x ∈ Q, f x = g x) → f = g := by
  classical
  let q (u : F × BoolCube m) (i : Fin n) :=
    decide (cubeChi m (univ.filter (fun j => bits (u.1^i.val) j ≠ 0)) u.2 = 1)
  refine ⟨univ.image q,card_image_le.trans (by simpa [BoolCube] using small),?_⟩
  intro f g sf sg agree; apply sparse_fourier_queries_identify bits large f g sf sg
  intro a x; exact agree (q (a,x)) (mem_image_of_mem _ (mem_univ _))

/-- **Polynomially many fixed evaluations suffice for sparse Fourier learning.** For each
input length $n$ and sparsity bound $s$ there is a set of at most $4(2sn+1)^2$ sign strings
with this property: any two real truth tables having at most $s$ nonzero Fourier coefficients
each are identical if they give the same answers on the set. A coefficient is the uniform
mean of the table times a product of input signs. Thus the set is chosen before seeing any
answers and identifies every target in the class exactly.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Theorems 6.43 (p. 159) and 6.30 (pp. 153–154) concern efficient learning of
sign-valued sparse targets and construction of small-bias sets, respectively. The explicit
size bound for a separating query set for real-valued tables is proved here, with no
decoder-time claim. -/
theorem exists_sparse_fourier_query_set (n s : ℕ) :
    ∃ Q : Finset (BoolCube n), Q.card ≤ 4*(2*s*n+1)^2 ∧ ∀ f g : BoolCube n → ℝ,
      (univ.filter (fun S => boolFourierCoeff n f S ≠ 0)).card ≤ s →
      (univ.filter (fun S => boolFourierCoeff n g S ≠ 0)).card ≤ s →
      (∀ x ∈ Q, f x = g x) → f = g := by
  classical
  let N := 2*s*n+1
  let m := Nat.log 2 N + 1
  let F := GaloisField 2 m
  let : Fintype F := Fintype.ofFinite F
  have nz : m ≠ 0 := Nat.succ_ne_zero _
  let b := Module.finBasisOfFinrankEq (ZMod 2) F (GaloisField.finrank 2 nz)
  let bits : F ≃ₗ[ZMod 2] (Fin m → ZMod 2) := b.equivFun
  have card : Fintype.card F = 2^m := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card _ _ nz
  have large : 2*s*n < Fintype.card F := by
    rw [card]
    exact Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N)
  have small : 2^m ≤ 2*N := by
    dsimp only [m]; rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.succ_ne_zero _))
  apply query_set_from_field (F := F) (m := m) bits large
  rw [card]; exact (Nat.mul_le_mul small small).trans_eq (by dsimp [N]; ring)

end BooleanCube
