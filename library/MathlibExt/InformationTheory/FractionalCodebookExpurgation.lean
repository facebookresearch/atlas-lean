/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real

private lemma pairMean {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I]
    (p : X → ℝ) (pn : ∑ x, p x = 1) (F : X → X → ℝ) (i j : I) (ne : i ≠ j) :
    (∑ c : I → X, (∏ k,p (c k))*F (c i) (c j)) = ∑ a, ∑ b,p a*p b*F a b := by
  classical
  let g := fun (a b : X) (k : I) (x : X) => p x *
    (if k=i then (if x=a then (1:ℝ) else 0) else 1) *
    (if k=j then (if x=b then (1:ℝ) else 0) else 1)
  have gprod a b (c : I → X) : (∏ k,g a b k (c k)) =
      (∏ k,p (c k))*(if c i=a then 1 else 0)*(if c j=b then 1 else 0) := by
    dsimp only [g];rw [prod_mul_distrib,prod_mul_distrib];simp
  have tot a b : (∑ c : I → X,∏ k,g a b k (c k))=p a*p b := by
    rw [← Fintype.prod_sum (g a b)]
    have eq k : (∑ x,g a b k x) = (if k=i then p a else 1)*(if k=j then p b else 1) := by
      by_cases u : k=i <;> by_cases v : k=j <;> simp_all [g,mul_ite]
    simp_rw [eq];rw [prod_mul_distrib];simp
  calc _ = ∑ c : I → X, ∑ a, ∑ b,(∏ k,g a b k (c k))*F a b := by
         apply sum_congr rfl;intro c _;simp_rw [gprod];simp [mul_ite,ite_mul]
       _ = ∑ a, ∑ b,(∑ c : I → X,∏ k,g a b k (c k))*F a b := by
         rw [sum_comm];apply sum_congr rfl;intro a _;rw [sum_comm];simp_rw [sum_mul]
       _ = _ := by simp_rw [tot]

private lemma power_sum_bound {I : Type*} (s : Finset I) (f : I → ℝ) (h : ∀ i, 0 ≤ f i)
    (r : ℝ) (hr : 1 ≤ r) : ∑ i ∈ s, (f i)^r ≤ (∑ i ∈ s, f i)^r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_rpow (by linarith : r≠0)]
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (add_le_add_right ih _).trans
      (Real.add_rpow_le_rpow_add (h i) (sum_nonneg fun k _ => h k) hr)

/-- **Expurgation controls every retained message by a fractional moment of pairwise affinity.**
Let $p$ be any input distribution for a finite channel $W$, with nonempty finite alphabets.
For $\rho\ge1$, put $K=\sum_{a,b}p_a p_b (\sum_y\sqrt{W_{ay}W_{by}})^{1/\rho}$.
For blocklength $n$ and $M>0$ one can select at least $M$ entries of a list of $2M$ words
such that, for every selected message, the sum of its product affinities to all other
selected messages is at most $[2(2M-1)K^n]^\rho$. This controls the pairwise union bound
for maximum-likelihood decoding; the count refers to message labels, not distinct words.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part IV, Exercise IV.31(c,d), p. 469, asks for an expurgated coding bound
via a median estimate in base-two exponent form. The finite list-selection statement,
including its retained size and explicit factors, is proved here in affinity units.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem fractional_codebook_expurgation {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (pp : ∀ x, 0 ≤ p x) (pn : ∑ x, p x = 1) (W : X → Y → ℝ)
    (wp : ∀ x y, 0 ≤ W x y) (wn : ∀ x, ∑ y, W x y = 1) (n M : ℕ) (hM : 0 < M) (r : ℝ) (hr : 1 ≤ r) :
    let A := fun a b => ∑ y,√(W a y*W b y)
    let K := ∑ a,∑ b,p a*p b*(A a b)^(1/r)
    (∀ a,A a a=1) ∧ ∃ (c : Fin (2*M) → Fin n → X) (S : Finset (Fin (2*M))), S.Nonempty ∧ M≤S.card ∧
      ∀ i ∈ S, (∑ j ∈ S.erase i,∏ k,A (c i k) (c j k)) ≤ (2*((2*M:ℕ)-1:ℕ)*K^n : ℝ)^r := by
  classical
  intro A K
  have ann a b : 0≤A a b := sum_nonneg fun y _ => sqrt_nonneg _
  have rp : 0<r := by linarith
  let N := 2*M
  let T := Fin n → X
  let P := fun x : T => ∏ k,p (x k)
  let F := fun (x y : T) => ∏ k,(A (x k) (y k))^(1/r)
  have FP x y : 0≤F x y := prod_nonneg fun _ _ => rpow_nonneg (ann _ _) _
  have PP x : 0≤P x := prod_nonneg fun k _ => pp (x k)
  have PN : ∑ x : T,P x=1 := by
    dsimp only [P];rw [← Fintype.prod_sum (fun (_ : Fin n) a => p a)];simp [pn]
  have moment : (∑ x : T,∑ y : T,P x*P y*F x y)=K^n := by
    let b := fun a c => p a*p c*(A a c)^(1/r)
    have eq x y : P x*P y*F x y=∏ k,b (x k) (y k) := by simp [P,F,b,prod_mul_distrib]
    simp_rw [eq]
    have row (x : T) : (∑ y : T,∏ k,b (x k) (y k))=∏ k,∑ c,b (x k) c :=
      (Fintype.prod_sum (fun k c => b (x k) c)).symm
    simp_rw [row];rw [← Fintype.prod_sum (fun (_ : Fin n) a => ∑ c,b a c)];simp [K,b]
  let S := fun (c : Fin N → T) (i : Fin N) => ∑ j ∈ univ.erase i,F (c i) (c j)
  let L := fun c : Fin N → T => ∏ i,P (c i)
  have norm : (∑ c : Fin N → T,L c)=1 := by
    dsimp only [L];rw [← Fintype.prod_sum (fun (_ : Fin N) a => P a)];simp [PN]
  have lp c : 0≤L c := prod_nonneg fun _ _ => PP _
  let B := ((N-1:ℕ):ℝ)*K^n
  have avg i : (∑ c : Fin N → T,L c*S c i)=B := by
    dsimp only [S];simp_rw [mul_sum];rw [sum_comm];calc
      _ = ∑ _ ∈ (univ : Finset (Fin N)).erase i,K^n := by
        apply sum_congr rfl;intro j hj
        exact (pairMean P PN F i j (ne_of_mem_erase hj).symm).trans moment
      _ = _ := by simp only [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),
        card_univ,Fintype.card_fin,B]
  have total : (∑ c : Fin N → T,L c*(∑ i,S c i))=(N:ℝ)*B := by
    simp_rw [mul_sum];rw [sum_comm];simp [avg,nsmul_eq_mul]
  have ex : ∃ c : Fin N → T, (∑ i,S c i)≤(N:ℝ)*B := by
    by_contra! h
    have positive : ∃ c : Fin N → T,0<L c := by
      by_contra! bad;have z c := le_antisymm (bad c) (lp c);simp [z] at norm
    obtain ⟨c,hc⟩ := positive
    have less := sum_lt_sum (s := univ) (f := fun c => L c*((N:ℝ)*B))
      (g := fun c => L c*(∑ i,S c i)) (fun c _ => mul_le_mul_of_nonneg_left (h c).le (lp c))
      ⟨c,mem_univ _,mul_lt_mul_of_pos_left (h c) hc⟩
    rw [← sum_mul,norm,one_mul,total] at less;exact less.false
  obtain ⟨c,hc⟩ := ex
  let good := univ.filter (fun i => S c i≤2*B)
  have mass i : 0≤S c i := sum_nonneg fun j _ => FP _ _
  have kn : 0 ≤ K := sum_nonneg fun a _ => sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (pp a) (pp b)) (rpow_nonneg (ann a b) _)
  have bp : 0≤B := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg kn _)
  have count : M≤good.card := by
    by_contra! h
    let bad := univ.filter fun i => ¬S c i≤2*B
    have z := card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) (fun i => S c i≤2*B)
    change good.card+bad.card=_ at z;rw [card_univ,Fintype.card_fin] at z
    have num : M<bad.card := by dsimp [N] at z;omega
    have pos := card_pos.mp (by omega : 0<bad.card)
    have lt := sum_lt_sum_of_nonempty pos (fun i hi => lt_of_not_ge (mem_filter.mp hi).2)
    have ub := sum_le_sum_of_subset_of_nonneg (subset_univ bad) (fun i _ _ => mass i)
    simp only [sum_const,nsmul_eq_mul] at lt
    have nr : (M:ℝ)≤bad.card := by exact_mod_cast num.le
    have bound := mul_le_mul_of_nonneg_right nr bp
    dsimp [N] at hc;push_cast at hc;linarith
  refine ⟨fun a => by simpa [A,sqrt_mul_self (wp _ _)] using wn a, c,good,
    card_pos.mp (hM.trans_le count),count,?_⟩
  intro i hi
  have el j : (F (c i) (c j))^r = ∏ k,A (c i k) (c j k) := by
    have aux (t : Finset (Fin n)) : (∏ k ∈ t,(A (c i k) (c j k))^(1/r))^r =
        ∏ k ∈ t,A (c i k) (c j k) := by
      induction t using Finset.induction_on with
      | empty => simp
      | insert k t hk ih =>
        rw [prod_insert hk,prod_insert hk,Real.mul_rpow (rpow_nonneg (ann _ _) _)
          (prod_nonneg fun _ _ => rpow_nonneg (ann _ _) _),ih,← Real.rpow_mul (ann _ _)]
        simp [rp.ne']
    exact aux univ
  simp_rw [← el]
  apply (power_sum_bound _ _ (fun j => FP _ _) _ hr).trans
  apply rpow_le_rpow (sum_nonneg fun j _ => FP _ _) _ rp.le
  have sub := sum_le_sum_of_subset_of_nonneg (erase_subset_erase i (subset_univ good))
    (fun j _ _ => FP (c i) (c j))
  exact sub.trans (by convert (mem_filter.mp hi).2 using 1;dsimp [B,N];ring)

end InformationTheory
