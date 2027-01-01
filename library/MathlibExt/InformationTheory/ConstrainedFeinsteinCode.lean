/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

namespace InformationTheory

open Finset

/-- **Feinstein packing with an input constraint.** Let $W$ be a channel on finite alphabets,
$p$ any input law, $q=pW$ its output law and $F$ a nonempty set of permitted inputs. At
threshold $\gamma>0$ and message count $M\ge1$, there are a deterministic encoder into $F$
and a decoder whose error for every message, multiplied by $p(F)$, is at most
$\Pr[W(Y\mid X)<\gamma q(Y)]+M/\gamma$ under the joint law $pW$. A decoder failure counts
as an error. The input law need not be supported on $F$. The cited Theorem 20.7 of Polyanskiy
and Wu takes $M \ge 1$; the construction for all $M \in \mathbb{N}$ (including $M = 0$) is proved
here.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §20.2, Theorem 20.7, pp. 397–398, for finite alphabets.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem constrained_feinstein_code {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (W : X → Y → ℝ) (hp : ∀ x, 0 ≤ p x) (pn : ∑ x, p x = 1)
    (hw : ∀ x y, 0 ≤ W x y) (wn : ∀ x, ∑ y, W x y = 1) (F : Finset X) (hF : F.Nonempty)
    (M : ℕ) {γ : ℝ} (hg : 0 < γ) :
    let q := fun y => ∑ x, p x * W x y
    let T := ∑ x, p x * ∑ y, if W x y < γ*q y then W x y else 0
    (∑ y, q y = 1) ∧ ∃ (c : Fin M → X) (d : Y → Option (Fin M)), (∀ i, c i ∈ F) ∧ ∀ i,
      (∑ x ∈ F, p x) * (∑ y, if d y = some i then 0 else W (c i) y) ≤ T + M/γ := by
  classical
  intro q T
  let E := fun x => univ.filter fun y => γ*q y ≤ W x y
  let w := fun (A : Finset Y) => ∑ y ∈ A, q y
  let err := fun x (A : Finset Y) => ∑ y, if y ∈ A then 0 else W x y
  have qn : ∑ y, q y = 1 := by dsimp only [q]; rw [sum_comm]; simp only [← mul_sum,wn,mul_one,pn]
  have q0 y : 0 ≤ q y := sum_nonneg fun x _ => mul_nonneg (hp _) (hw _ _)
  refine ⟨qn,?_⟩
  have thin x : w (E x) ≤ 1/γ := by
    apply (le_div_iff₀ hg).mpr; rw [mul_comm]; dsimp only [w]; rw [mul_sum]
    exact (sum_le_sum fun y hy => (mem_filter.mp hy).2).trans ((sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun y _ _ => hw x y)).trans_eq (wn x))
  have e0 x A : 0 ≤ err x A := sum_nonneg fun y _ => by split <;> simp [hw]
  have chooseNext (U : Finset Y) : ∃ x ∈ F, (∑ j ∈ F, p j)*err x (E x \ U) ≤ T+w U := by
    obtain ⟨x,hx,minimal⟩ := exists_min_image F (fun x => err x (E x \ U)) hF
    refine ⟨x,hx,?_⟩; rw [sum_mul]
    have a := sum_le_sum (s := F) fun j hj => mul_le_mul_of_nonneg_left (minimal j hj) (hp j)
    have b := sum_le_sum_of_subset_of_nonneg (subset_univ F)
      (fun j _ _ => mul_nonneg (hp j) (e0 j (E j \ U)))
    have term j y : (if y ∈ E j \ U then 0 else W j y) ≤
        (if W j y < γ*q y then W j y else 0)+(if y ∈ U then W j y else 0) := by
      by_cases h : W j y < γ*q y <;> by_cases z : y ∈ U <;> simp [E,h,z,not_le.mpr,le_of_not_gt,hw]
    have row j := sum_le_sum (s := univ) fun y _ => term j y
    have h := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (row j) (hp j)
    apply (a.trans (b.trans h)).trans_eq
    simp only [sum_add_distrib,mul_add]; rw [add_right_inj]; dsimp only [w,q]
    simp only [← sum_filter,filter_mem_eq_inter,univ_inter]; simp_rw [mul_sum]; rw [sum_comm]
  have build (n : ℕ) (hn : n ≤ M) : ∃ (U : Finset Y) (c : ℕ → X) (A : ℕ → Finset Y),
      w U ≤ n/γ ∧ (∀ i < n, c i ∈ F ∧ A i ⊆ U ∧ (∑ x ∈ F, p x)*err (c i) (A i) ≤ T+M/γ) ∧
      ∀ i < n, ∀ j < n, i ≠ j → Disjoint (A i) (A j) := by
    induction n with
    | zero => exact ⟨∅,fun _ => hF.choose,fun _ => ∅,by simp [w],by simp,by simp⟩
    | succ n ih =>
      obtain ⟨U,c,A,uw,ok,dis⟩ := ih (by omega)
      obtain ⟨x,hx,good⟩ := chooseNext U
      let B := E x \ U
      have dU : Disjoint B U := sdiff_disjoint
      have bw : w B ≤ 1/γ :=
        (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun y _ _ => q0 y)).trans (thin x)
      refine ⟨B ∪ U,fun j => if j=n then x else c j,fun j => if j=n then B else A j,?_,?_,?_⟩
      · dsimp only [w]; rw [sum_union dU]; change w B+w U ≤ _; push_cast; rw [add_div]; linarith
      · intro i hi; by_cases h : i=n
        · subst i; simp only [ite_true]; refine ⟨hx,subset_union_left,
            good.trans (add_le_add_right ?_ _)⟩
          exact uw.trans
            (div_le_div_of_nonneg_right (by exact_mod_cast (show n ≤ M by omega)) hg.le)
        · simp only [h,ite_false]; obtain ⟨a,b,d⟩ := ok i (by omega)
          exact ⟨a,b.trans subset_union_right,d⟩
      · intro i hi j hj ne; by_cases e : i=n <;> by_cases f : j=n
        · exact (ne (e.trans f.symm)).elim
        · simpa only [e,ite_true,f,ite_false] using dU.mono_right (ok j (by omega)).2.1
        · simpa only [e,ite_false,f,ite_true] using dU.symm.mono_left (ok i (by omega)).2.1
        · simpa only [e,ite_false,f] using dis i (by omega) j (by omega) ne
  obtain ⟨_,c,A,_,ok,dis⟩ := build M le_rfl
  let d := fun y => if h : ∃ i : Fin M, y ∈ A i then some h.choose else none
  refine ⟨fun i => c i,d,fun i => (ok i i.isLt).1,?_⟩
  intro i; apply le_trans _ (ok i i.isLt).2.2
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun x _ => hp x); apply sum_le_sum; intro y _
  by_cases h : y ∈ A i
  · have ex : ∃ j : Fin M, y ∈ A j := ⟨i,h⟩
    have e : ex.choose=i := by
      by_contra ne
      exact disjoint_left.mp (dis _ ex.choose.isLt _ i.isLt (fun e => ne (Fin.ext e)))
        ex.choose_spec h
    simp [d,ex,e,h]
  · simp only [h,ite_false]; split <;> simp [hw]

end InformationTheory
