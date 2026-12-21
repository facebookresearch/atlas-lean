/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Compressing Bernoulli probability profiles for extremal tails

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.1, Definition 8.3 and Theorem 8.4, pp. 288–289. Vadhan defines the gridded Poisson-binomial
tail by a supremum and uses it for a unified pseudorandom object. The reduction to compressed
maximizers and the finite success-polynomial proof are given here. It does not assert identical
biases are optimal.
-/

@[expose] public section
namespace ProbabilityTheory.BernoulliTailCompression
open Finset Polynomial

/-- **Unnormalized success-count polynomial.** For $t$ numerators $a_i\in\{0,\ldots,q\}$, this
is the integer polynomial $\prod_{i}(q+a_i(X-1))$; it is defined for every $q$, including $q=0$.
The theorem `counts` shows that its coefficient $j$ is the number of words in
$\{0,\ldots,q-1\}^t$ with exactly $j$ coordinates $i$ below $a_i$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.1, Definition 8.3, p. 288, optimizes tails of independent Bernoulli variables with
grid-constrained means. Here the common denominator is $q$ and the coefficients are counts. -/
noncomputable def profile {t q : ℕ} (a : Fin t → Fin (q + 1)) : ℤ[X] :=
  ∏ i, (C (q : ℤ) + C ((a i).val : ℤ) * (X - 1))

private def patch {t q : ℕ} (a : Fin t → Fin (q + 1)) (i j : Fin t) (x y : Fin (q + 1))
    (k : Fin t) := if k = i then x else if k = j then y else a k

private lemma pair_sum {M : Type*} [AddCommMonoid M] {t q : ℕ} (a : Fin t → Fin (q + 1))
    (i j : Fin t) (ne : i ≠ j) (f : Fin (q + 1) → M) :
    ∃ b : M, ∀ x y, (∑ k, f (patch a i j x y k)) = b + f x + f y := by
  let S := (univ : Finset (Fin t)).erase j
  refine ⟨∑ k ∈ S.erase i, f (a k),fun x y ↦ ?_⟩
  let F k := f (patch a i j x y k)
  have hj := sum_erase_add univ F (mem_univ j)
  have hi := sum_erase_add S F (show i ∈ S by simp [S,ne])
  have same : (∑ k ∈ S.erase i, F k) = ∑ k ∈ S.erase i, f (a k) := by
    apply sum_congr rfl; intro k hk
    have h := mem_erase.mp hk
    have h' := mem_erase.mp (show k ∈ (univ : Finset (Fin t)).erase j from h.2)
    simp [F,patch,h.1,h'.1]
  change ∑ k, F k = _; rw [← hj,← hi,same]; simp [F,patch,Ne.symm ne]

private lemma pair_score {t q : ℕ} (a : Fin t → Fin (q + 1)) (i j : Fin t) (ne : i ≠ j)
    (L : ℤ[X] →ₗ[ℤ] ℤ) : ∃ A B E : ℤ, ∀ x y : Fin (q + 1),
    L (profile (patch a i j x y)) = A + ((x.val:ℤ)+y.val)*B + (x.val:ℤ)*y.val*E := by
  let f (x : Fin (q + 1)) : ℤ[X] := C (q:ℤ) + C (x.val:ℤ) * (X-1)
  let S := (univ : Finset (Fin t)).erase j
  let R := ∏ k ∈ S.erase i, f (a k)
  let U := (X-1 : ℤ[X])
  refine ⟨L (R * C (q:ℤ)^2), L (R * C (q:ℤ) * U), L (R * U^2),fun x y ↦ ?_⟩
  let F k := f (patch a i j x y k)
  have hj := prod_erase_mul univ F (mem_univ j)
  have hi := prod_erase_mul S F (show i ∈ S by simp [S,ne])
  have same : (∏ k ∈ S.erase i, F k) = R := by
    apply prod_congr rfl; intro k hk; have h := mem_erase.mp hk
    have h' := mem_erase.mp (show k ∈ (univ : Finset (Fin t)).erase j from h.2)
    simp [F,patch,h.1,h'.1]
  have geom : profile (patch a i j x y) = R * C (q:ℤ)^2 + ((x.val:ℤ)+y.val) • (R*C (q:ℤ)*U) +
      ((x.val:ℤ)*y.val) • (R*U^2) := by
    change ∏ k, F k = _; rw [← hj,← hi,same]
    simp only [F,patch,ite_true,ite_eq_right (Ne.symm ne),f,U,smul_eq_C_mul,map_add,map_mul]; ring
  rw [geom]; simp only [map_add,map_smul,smul_eq_mul]

/-- **Compressed form of an extremal profile.** A profile of numerators
$a_i\in\{0,\ldots,q\}$ is compressed when all numerators strictly between $0$ and $q$ differ
by at most one. Numerators $0$ and $q$ may both occur and are exempt from this restriction. The
theorem `maximize` shows that a maximizer of any linear score can be chosen compressed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.1, Definition 8.3, p. 288, specifies a supremum with grid and mean constraints. This
compression condition is defined here. -/
def Compressed {t q : ℕ} (a : Fin t → Fin (q + 1)) : Prop :=
  ∀ i j, 0 < (a i).val → (a j).val < q → (a j).val ≤ (a i).val + 1

/-- **Attained compressed maximizer for a linear score.** Fix $t$ coordinates, common
denominator $q$, and any upper bound $b$ on the sum of the $t$ integer numerators. For
every integer linear score on the success-count polynomial, a maximizing feasible profile
exists. Its numerators strictly between $0$ and $q$ differ by at most one. No monotonicity
of the score, divisibility of the budget, or common Bernoulli bias is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.1, Definition 8.3, p. 288, constrains the average and grid of the means. The extremizer
theorem and its extension to arbitrary linear scores are proved here. -/
theorem maximize (t q b : ℕ) (L : ℤ[X] →ₗ[ℤ] ℤ) : ∃ a : Fin t → Fin (q + 1),
    (∑ i, (a i).val) ≤ b ∧ Compressed a ∧
      ∀ a' : Fin t → Fin (q + 1), (∑ i, (a' i).val) ≤ b → L (profile a') ≤ L (profile a) := by
  classical
  let feasible := univ.filter (fun a : Fin t → Fin (q + 1) ↦ (∑ i, (a i).val) ≤ b)
  have existsF : feasible.Nonempty := ⟨fun _ ↦ 0,by simp [feasible]⟩
  let score (a : Fin t → Fin (q + 1)) := L (profile a)
  obtain ⟨u,hu,top⟩ := feasible.exists_max_image score existsF
  let winners := feasible.filter (fun a ↦ score a = score u)
  have win : winners.Nonempty := ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
  let energy (a : Fin t → Fin (q + 1)) := ∑ i, ((a i).val : ℤ)^2
  obtain ⟨a,ha,energyTop⟩ := winners.exists_max_image energy win
  have A := mem_filter.mp ha
  have fits := (mem_filter.mp A.1).2
  have best (v) (hv : (∑ i, (v i).val) ≤ b) : score v ≤ score a := by
    rw [A.2]; exact top v (mem_filter.mpr ⟨mem_univ _,hv⟩)
  refine ⟨a,fits,?_,best⟩
  intro i j lo hi; by_contra! gap
  have ne : i ≠ j := by rintro rfl; omega
  obtain ⟨C,B,E,model⟩ := pair_score a i j ne L
  obtain ⟨w,weights⟩ := pair_sum a i j ne Fin.val
  obtain ⟨v,energies⟩ := pair_sum a i j ne (fun x ↦ (x.val : ℤ)^2)
  have original : patch a i j (a i) (a j) = a := by funext k; simp [patch]; split_ifs <;> simp_all
  have O := model (a i) (a j); rw [original] at O
  have W := weights (a i) (a j); rw [original] at W
  have V := energies (a i) (a j); rw [original] at V
  let down : Fin (q + 1) := ⟨(a i).val-1,by have := (a i).isLt; omega⟩
  let up : Fin (q + 1) := ⟨(a j).val+1,by omega⟩
  let l : Fin (q + 1) := ⟨(a i).val+1,by omega⟩
  let r : Fin (q + 1) := ⟨(a j).val-1,by omega⟩
  have f₁ := weights down up; have f₂ := weights l r
  have fit₁ : (∑ k, (patch a i j down up k).val) ≤ b := by
    rw [f₁]; change w + ((a i).val - 1) + ((a j).val + 1) ≤ b; omega
  have P₁ := best _ fit₁
  have fit₂ : (∑ k, (patch a i j l r k).val) ≤ b := by
    rw [f₂]; change w + ((a i).val + 1) + ((a j).val - 1) ≤ b; omega
  have P₂ := best _ fit₂
  have M₁ := model down up; have M₂ := model l r
  change L (profile _) ≤ L (profile _) at P₁ P₂
  rw [M₁,O] at P₁; rw [M₂,O] at P₂
  dsimp only [down,up,l,r] at *
  push_cast [Nat.cast_sub lo, Nat.cast_sub (by omega : 1 ≤ (a j).val)] at P₁ P₂
  have D₁ : 0 ≤ (((a j).val : ℤ) - (a i).val + 1) * E := by linarith only [P₁]
  have D₂ : (((a j).val : ℤ) - (a i).val - 1) * E ≤ 0 := by linarith only [P₂]
  have sign₁ : 0 < ((a j).val : ℤ) - (a i).val + 1 := by omega
  have sign₂ : 0 < ((a j).val : ℤ) - (a i).val - 1 := by omega
  have zero : E = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right D₂ sign₂) (nonneg_of_mul_nonneg_right D₁ sign₁)
  have tied : score (patch a i j down up) = score u := by
    rw [← A.2]; change L (profile _) = L (profile _); rw [M₁,O,zero]; simp [Nat.cast_sub lo]
  have F : patch a i j down up ∈ feasible := by
    exact mem_filter.mpr ⟨mem_univ _,fit₁⟩
  have contradiction := energyTop _ (mem_filter.mpr ⟨F,tied⟩)
  change (∑ k, ((patch a i j down up k).val : ℤ)^2) ≤ ∑ k, ((a k).val : ℤ)^2 at contradiction
  rw [energies,V] at contradiction; dsimp [down,up] at contradiction
  push_cast [Nat.cast_sub lo] at contradiction; nlinarith only [contradiction,sign₁]


/-- **Number of successes for one labeled outcome.** At coordinate $i$, the first $a_i$
labels out of $q$ are successes. Count the successful positions of the word $w$; the same
label used in two coordinates is counted independently at each coordinate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.1, third bullet after Theorem 8.4, pp. 289–290, views a Bernoulli variable of mean $m_i/q$ as
the indicator that a uniformly random word $R:[D]\to[q]$ has $R(i)\in\{1,\ldots,m_i\}$, and
counts such coordinates; Definition 8.3, p. 288, defines tails using independent Bernoulli
variables with gridded means. Here labels start at $0$. -/
def successes {t q : ℕ} (a : Fin t → Fin (q + 1)) (w : Fin t → Fin q) :=
  (univ.filter fun i ↦ (w i).val < (a i).val).card

private lemma factor (q : ℕ) (x : Fin (q + 1)) :
    (∑ b : Fin q, if b.val < x.val then (X : ℤ[X]) else 1) = C (q:ℤ) + C (x.val:ℤ)*(X-1) := by
  have h : (univ.filter fun b : Fin q ↦ b.val < x.val).card = x.val := by
    by_cases lt : x.val < q
    · have eq : (univ.filter fun b : Fin q ↦ b.val < x.val) = Iio (⟨x.val,lt⟩ : Fin q) := by
        ext; simp [Fin.lt_def]
      rw [eq,Fin.card_Iio]
    · have eq : x.val = q := by omega
      simp [eq, filter_true_of_mem]
  have H := card_filter_add_card_filter_not (s := (univ : Finset (Fin q))) (fun b ↦ b.val < x.val)
  rw [h,card_univ,Fintype.card_fin] at H
  rw [sum_ite]; simp only [sum_const,nsmul_eq_mul,h,mul_one]
  have cast (k : ℕ) : (k:ℤ[X]) = C (k:ℤ) := by simp
  simp_rw [cast]; have H' := congrArg (fun n : ℕ ↦ C (n:ℤ) : ℕ → ℤ[X]) H
  push_cast at H'; rw [map_add] at H'; linear_combination H'

/-- **Counting polynomial for labeled words.** For all $t,q$ and numerators
$a_i\in\{0,\ldots,q\}$, the coefficient at $j$ of $\prod_i(q+a_i(X-1))$ equals the number of
words $w\in\{0,\ldots,q-1\}^t$ with exactly $j$ coordinates $i$ such that $w_i<a_i$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.1, Definition 8.3, p. 288, uses independent trials. Their polynomial-to-count correspondence
for these finite labeled words is proved here. -/
theorem counts {t q : ℕ} (a : Fin t → Fin (q + 1)) (j : ℕ) :
    (profile a).coeff j = ((univ.filter fun w ↦ j = successes a w).card : ℤ) := by
  have eq : profile a = ∑ w : Fin t → Fin q, (X : ℤ[X]) ^ successes a w := by
    unfold profile; simp_rw [← factor]; rw [Fintype.prod_sum]; apply sum_congr rfl; intro w _
    rw [prod_ite]; simp [successes]
  rw [eq,finsetSum_coeff]; simp only [coeff_X_pow,sum_boole]

/-- **Reduction of a gridded upper-tail maximum.** Fix a threshold $h$, a length $t$, a
denominator $q$ and a budget $b$. Among profiles of numerators $a_i\in\{0,\ldots,q\}$ with
$\sum_i a_i\le b$, there is one maximizing the number of words $w\in\{0,\ldots,q-1\}^t$
having at least $h$ coordinates $i$ with $w_i<a_i$, and whose numerators strictly between $0$
and $q$ differ by at most one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.1, Definition 8.3 and Theorem 8.4, pp. 288–289, use a supremum over all admissible biases.
This finite reduction of its search space is proved here; it does not assert an iid maximizer. -/
theorem tail (t q b h : ℕ) : ∃ a : Fin t → Fin (q + 1), (∑ i, (a i).val) ≤ b ∧ Compressed a ∧
    ∀ v : Fin t → Fin (q + 1), (∑ i, (v i).val) ≤ b →
      (univ.filter fun w ↦ h ≤ successes v w).card ≤
        (univ.filter fun w ↦ h ≤ successes a w).card := by
  let L : ℤ[X] →ₗ[ℤ] ℤ := ∑ j ∈ (range (t+1)).filter (h ≤ ·), lcoeff ℤ j
  have val (a : Fin t → Fin (q + 1)) : L (profile a) =
      ((univ.filter fun w ↦ h ≤ successes a w).card : ℤ) := by
    simp only [L, LinearMap.sum_apply, lcoeff_apply, counts, ← sum_boole]
    rw [sum_comm]; apply sum_congr rfl; intro w _
    have ht : successes a w < t+1 :=
      Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin t))
    simp [ht]
  obtain ⟨a,ha,comp,best⟩ := maximize t q b L
  refine ⟨a,ha,comp,fun v hv ↦ ?_⟩; have hb := best v hv; rw [val,val] at hb; exact_mod_cast hb

end ProbabilityTheory.BernoulliTailCompression
