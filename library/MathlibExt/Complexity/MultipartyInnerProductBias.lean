/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open BooleanCube
private abbrev Rows (n k : ℕ) := Fin k → BoolCube n
private def phase {n k} (M : Finset (Fin n)) (x : Rows n k) : ℝ :=
  ∏ j ∈ M, if ∀ i,x i j=true then -1 else 1
private def filt {n k} (L : Fin k → Rows n k → Bool) (x : Rows n k) : ℝ :=
  ∏ i, if L i x then 1 else 0
private def localOnly {n k} (L : Fin k → Rows n k → Bool) :=
  ∀ i x y, (∀ j, j ≠ i → x j = y j) → L i x = L i y
private lemma splitMean {A : Type*} [Fintype A] {k} (F : (Fin (k + 1) → A) → ℝ) :
    (𝔼 x,F x) = 𝔼 a : A,𝔼 y : Fin k → A, F (Fin.cons a y) := by
  rw [← expect_product',univ_product_univ]
  exact (Fintype.expect_equiv (Fin.consEquiv (fun _ => A)) _ F (fun _ => rfl)).symm
private lemma sqAvg {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) : (𝔼 a,f a)^2 ≤ 𝔼 a,f a^2 := by
  simpa using expect_mul_sq_le_sq_mul_sq univ (fun _ : A => (1:ℝ)) f
private lemma jensen {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) (k : ℕ) :
    |𝔼 a,f a|^(2^k) ≤ 𝔼 a,|f a|^(2^k) := by
  induction k with
  | zero => simpa using abs_expect_le univ f
  | succ k ih =>
    simp_rw [pow_succ (2:ℕ),pow_mul]; exact (pow_le_pow_left₀ (by positivity) ih 2).trans (sqAvg _)
private lemma eliminate {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (g : B → Bool) (F : A → B → ℝ) :
    (𝔼 a,𝔼 x, (if g x then 1 else 0)*F a x)^2 ≤ 𝔼 u : A × A,𝔼 x,F u.1 x*F u.2 x := by
  rw [expect_comm]; simp_rw [← mul_expect]; apply (sqAvg _).trans
  rw [← univ_product_univ,expect_product]
  conv_rhs => rw [expect_comm]; enter [2,b]; rw [expect_comm]
  conv_rhs => rw [expect_comm]
  apply expect_le_expect; intro x _
  change ((if g x then (1:ℝ) else 0)*(𝔼 a,F a x))^2 ≤ 𝔼 b,𝔼 a,F a x*F b x
  simp_rw [← expect_mul, ← mul_expect, ← sq]; cases g x <;> simp [sq_nonneg]
private lemma factor {A : Type*} [Fintype A] (n : ℕ) (g : Fin n → A → ℝ) :
    (𝔼 x : Fin n → A, ∏ i,g i (x i))=∏ i,𝔼 a,g i a := by
  simp only [Fintype.expect_eq_sum_div_card,prod_div_distrib, ← Fintype.prod_sum,prod_const,
    card_univ,Fintype.card_fin,Fintype.card_fun,Nat.cast_pow]
private lemma thin {n} (M : Finset (Fin n)) (c : ℝ) :
    (𝔼 u : BoolCube n × BoolCube n,c^(M.filter fun j => u.1 j≠u.2 j).card)=((1+c)/2)^M.card := by
  let w (j : Fin n) (a b : Bool) : ℝ := if j∈M ∧ a≠b then c else 1
  have id (a b : BoolCube n) : c^(M.filter fun j => a j≠b j).card=∏ j,w j (a j) (b j) := by
    unfold w; rw [← prod_filter]; simp only [prod_const]; congr 2; ext j; simp
  rw [← univ_product_univ,expect_product]
  change (𝔼 a : BoolCube n,𝔼 b : BoolCube n,c^(M.filter fun j => a j≠b j).card) = _
  simp_rw [id]; conv_lhs => enter [2,a]; rw [factor]
  rw [factor n (fun j a => 𝔼 b,w j a b)]
  have h j : (𝔼 a : Bool,𝔼 b : Bool,w j a b)=if j∈M then (1+c)/2 else 1 := by
    simp only [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat]
    by_cases e : j∈M <;> simp [w,e]; ring
  simp_rw [h]; rw [← prod_filter]; simp [div_pow]
private lemma shrink {n k} (M : Finset (Fin n)) (a b : BoolCube n) (y : Rows n k) :
    phase M (Fin.cons a y)*phase M (Fin.cons b y) = phase (M.filter fun j => a j≠b j) y := by
  classical
  unfold phase; rw [← prod_mul_distrib,prod_filter]; apply prod_congr rfl; intro j _
  simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]; cases a j <;> cases b j <;>
    by_cases e : ∀ i,y i j=true <;> simp [e]
private lemma iter {n} (k : ℕ) (M : Finset (Fin n)) (L : Fin (k + 1) → Rows n (k + 1) → Bool)
    (ok : localOnly L) : |𝔼 x,filt L x*phase M x|^(2^k) ≤ (1-1/(2:ℝ)^k)^M.card := by
  classical
  induction k generalizing M with
  | zero =>
    let k0 := L 0 (fun _ => fun _ => false)
    have con x : L 0 x=k0 := ok 0 _ _ (fun j ne => False.elim (ne (Fin.ext (by omega))))
    have single (a : BoolCube n) (y : Rows n 0) : filt L (Fin.cons a y)*phase M (Fin.cons a y) =
        (if k0 then 1 else 0)*∏ j, (if j∈M ∧ a j=true then (-1:ℝ) else 1) := by
      rw [show filt L (Fin.cons a y)=(if k0 then 1 else 0) by
        unfold filt; rw [Fin.prod_univ_succ]; simp [con]]
      apply congrArg ((if k0 then (1:ℝ) else 0) * ·); unfold phase
      simp only [Fin.forall_fin_succ,Fin.cons_zero,
        IsEmpty.forall_iff,and_true]
      rw [← prod_filter]; conv_rhs => rw [← prod_filter]
      simp only [prod_const]; congr 2; ext; simp
    rw [splitMean]; simp_rw [single,Fintype.expect_const, ← mul_expect]
    rw [factor n (fun j a => if j∈M ∧ a=true then (-1:ℝ) else 1)]
    have h j : (𝔼 a : Bool,if j∈M ∧ a=true then (-1:ℝ) else 1)=if j∈M then 0 else 1 := by
      simp only [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat]
      by_cases e : j∈M <;> simp [e]
    simp_rw [h]; rw [← prod_filter]; simp; cases k0 <;> simp [abs_pow]
  | succ k ih =>
    let g y := L 0 (Fin.cons (fun _ => false) y)
    let p a y := ∏ i : Fin (k + 1),if L i.succ (Fin.cons a y) then (1:ℝ) else 0
    let F a y := p a y*phase M (Fin.cons a y)
    have expand a y : filt L (Fin.cons a y)*phase M (Fin.cons a y)=
        (if g y then 1 else 0)*F a y := by
      have eq : L 0 (Fin.cons a y)=g y := ok 0 _ _ (fun j => Fin.cases (by simp) (by simp) j)
      simp [filt,Fin.prod_univ_succ,eq,F,p,mul_assoc]
    let corr := 𝔼 x,filt L x*phase M x
    let H (u : BoolCube n × BoolCube n) := 𝔼 y,F u.1 y*F u.2 y
    have sq : corr^2 ≤ 𝔼 u,H u := by
      dsimp only [corr]; rw [splitMean]; simp_rw [expand]; exact eliminate g F
    have term u : |H u|^(2^k) ≤ (1-1/(2:ℝ)^k)^(M.filter fun j => u.1 j≠u.2 j).card := by
      let K (i : Fin (k + 1)) (y : Rows n (k + 1)) :=
        L i.succ (Fin.cons u.1 y) && L i.succ (Fin.cons u.2 y)
      have keep : localOnly K := by
        intro i x y agree; have eq a : L i.succ (Fin.cons a x)=L i.succ (Fin.cons a y) :=
          ok _ _ _ (fun j => Fin.cases (by simp)
            (fun t ne => by simpa using agree t (by simpa using ne)) j)
        dsimp [K]; rw [eq,eq]
      have id y : F u.1 y*F u.2 y=filt K y*phase (M.filter fun j => u.1 j≠u.2 j) y := by
        rw [← shrink]; dsimp only [F]; rw [mul_mul_mul_comm]; congr 1
        dsimp only [p,filt]; rw [← prod_mul_distrib]; apply prod_congr rfl; intro j _
        dsimp only [K]; split_ifs <;> simp_all
      simpa only [H,id] using ih (M.filter fun j => u.1 j≠u.2 j) K keep
    change |corr|^_ ≤ _; rw [pow_succ' (2:ℕ),pow_mul,sq_abs]
    calc _ ≤ |𝔼 u,H u|^(2^k) := pow_le_pow_left₀ (sq_nonneg _) (sq.trans (le_abs_self _)) _
         _ ≤ _ := jensen H k
         _ ≤ _ := expect_le_expect (s := univ) fun u _ => term u
         _ = _ := by rw [thin,pow_succ]; congr 1; ring

/-- **Cylinder discrepancy of multiparty generalized inner product.**
Give $k+1$ players independent uniform $n$-bit rows. A cylinder intersection requires
all $k+1$ Boolean predicates to pass, each insensitive to changes in its own row.
The generalized inner product counts the all-one columns modulo two. Its discrepancy
on the intersection is the absolute mean of the corresponding parity sign times
the intersection indicator. Its $2^k$-th power is at most $(1-2^{-k})^n$.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644),
Chapter 5, Lemma 5.7 and its proof (not read; unverified). The lemma states the weaker bound
$e^{-n/4^{k}}$ for $k+1$ players; the bound on the $2^k$-th power above is the inequality its
proof establishes. -/
theorem multiparty_inner_product_bias (n k : ℕ)
    (L : Fin (k + 1) → (Fin (k + 1) → BoolCube n) → Bool)
    (locality : ∀ i x y, (∀ j, j ≠ i → x j = y j) → L i x = L i y) :
    |𝔼 x,(∏ i,if L i x then (1:ℝ) else 0) *
      ∏ j : Fin n,if ∀ i,x i j=true then (-1:ℝ) else 1|^(2^k) ≤
      (1-1/(2:ℝ)^k)^n := by simpa [phase,filt] using iter k univ L locality

end MathlibExt.Computability.CommunicationComplexity
