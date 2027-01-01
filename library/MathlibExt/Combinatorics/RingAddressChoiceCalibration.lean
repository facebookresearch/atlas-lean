/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Adjacent conflicts on a two-choice cyclic directory

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, hash maps and address collisions, pp. 64–67. Vadhan discusses key addresses and
collisions. The cyclic two-choice experiment and its two-solution bound are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.RingAddressChoiceCalibration
open Finset

/-- **Collision score at the bucket between successive two-choice keys.** For a collision
interpretation require a cycle of at least two keys. The second address of $i$ and the first
address of $s(i)$ are the indicated shared bucket. The two keys choose independently, and $p$
records the probabilities of choosing the first address. On a singleton cycle `edge` is only
an algebraic score.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, hash maps and address collisions, pp. 64–67. Vadhan uses pair collision
probabilities in hashing. The neighboring choice geometry is defined here. -/
def edge {I : Type*} (s : I → I) (p : I → ℝ) (i : I) := (1-p i)*p (s i)

/-- **At most two interior routing profiles fit a cycle's adjacent collision rates.**
Let the finite nonempty keys form one cycle under the supplied successor permutation.
For a collision interpretation require at least two keys, with the second address of $i$
and the first address of $s(i)$ at the indicated shared bucket. On a singleton cycle
`edge` is only an algebraic score.
All choice probabilities lie strictly between zero and one. Distinct fits are strictly
ordered in every coordinate. The product of the higher first-choice probabilities equals
the product of the complementary lower probabilities. Three distinct fits are impossible;
a single named first-choice reading or the sum of all such probabilities resolves the
ambiguity. Constant complementary profiles show that two fits can really occur.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, hash maps and address collisions, pp. 64–67. Vadhan considers collisions of keys.
The ordering, product constraint and sharp ambiguity on a two-choice ring are proved here. -/
theorem calibrate {I : Type*} [Fintype I] [Nonempty I] (s : I ≃ I)
    (orbit : ∀ i j, ∃ k : ℕ, (s^[k]) i = j) (p q : I → ℝ)
    (P : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) (Q : ∀ i, q i ∈ Set.Ioo (0 : ℝ) 1)
    (obs : edge s p = edge s q) :
    (p=q ∨ (∀ i,p i < q i) ∨ ∀ i,q i < p i) ∧
      (p≠q → (∏ i,q i)=∏ i,(1-p i)) ∧ (p≠q → ∀ r : I → ℝ,
        (∀ i,r i ∈ Set.Ioo (0 : ℝ) 1) → edge s r=edge s p → r=p ∨ r=q) ∧
      ((∑ i,p i)=(∑ i,q i) → p=q) ∧ edge s (fun _ ↦ (1/4:ℝ))=edge s (fun _ ↦ 3/4) := by
  classical
  have compare (x y : I → ℝ) (X : ∀ i,x i ∈ Set.Ioo (0:ℝ) 1) (Y : ∀ i,y i ∈ Set.Ioo (0:ℝ) 1)
      (e : edge s x=edge s y) : x=y ∨ (∀ i,x i < y i) ∨ ∀ i,y i < x i := by
    have push i : x i < y i ↔ x (s i) < y (s i) := by
      have t := congrFun e i; dsimp [edge] at t
      have f : (1-x i)*(y (s i)-x (s i))=y (s i)*(y i-x i) := by linear_combination -t
      constructor
      · intro h; apply sub_pos.mp; apply (mul_pos_iff_of_pos_left (sub_pos.mpr (X i).2)).mp
        rw [f]; exact mul_pos (Y _).1 (sub_pos.mpr h)
      · intro h; apply sub_pos.mp; apply (mul_pos_iff_of_pos_left (Y (s i)).1).mp
        rw [← f]; exact mul_pos (sub_pos.mpr (X i).2) (sub_pos.mpr h)
    have all (i j : I) : x i < y i ↔ x j < y j := by
      obtain ⟨k,rfl⟩ := orbit i j; induction k with
      | zero => rfl
      | succ k ih => simpa only [Function.iterate_succ_apply'] using ih.trans (push ((s^[k]) i))
    by_cases lt : ∃ i,x i < y i
    · obtain ⟨i,h⟩ := lt; exact Or.inr (Or.inl (fun j ↦ (all i j).mp h))
    · by_cases eq : x=y; · exact Or.inl eq
      push Not at lt; obtain ⟨i,ne⟩ : ∃ i,x i≠y i := Function.ne_iff.mp eq
      have rev i : y i < x i → y (s i) < x (s i) := by
        intro le; have t := congrFun e i; dsimp [edge] at t; by_contra! wrong
        nlinarith only [t,mul_pos (sub_pos.mpr le) (X (s i)).1,
          mul_nonneg (sub_nonneg.mpr wrong) (sub_nonneg.mpr (Y i).2.le)]
      right; right; intro j; obtain ⟨k,rfl⟩ := orbit i j
      induction k with
      | zero => exact lt_of_le_of_ne (lt i) ne.symm
      | succ k ih => simpa only [Function.iterate_succ_apply'] using rev _ ih
  have prodEq (x y : I → ℝ) (e : edge s x=edge s y) (lt : ∀ i,x i < y i) :
      (∏ i,y i)=∏ i,(1-x i) := by
    have f i : (1-x i)*(y (s i)-x (s i))=y (s i)*(y i-x i) := by
      have t := congrFun e i; dsimp [edge] at t; linear_combination -t
    have h := congrArg (fun v : I → ℝ ↦ ∏ i,v i) (funext f)
    simp only [prod_mul_distrib] at h; rw [s.prod_comp (fun i ↦ y i-x i),s.prod_comp y] at h
    exact (mul_right_cancel₀ (prod_pos (fun i _ ↦ sub_pos.mpr (lt i))).ne' h).symm
  have order := compare p q P Q obs
  have allProd (x y : I → ℝ) (X : ∀ i,x i ∈ Set.Ioo (0:ℝ) 1) (Y : ∀ i,y i ∈ Set.Ioo (0:ℝ) 1)
      (e : edge s x=edge s y) (ne : x≠y) : (∏ i,y i)=∏ i,(1-x i) := by
    rcases compare x y X Y e with eq|le|ge; · contradiction
    · exact prodEq x y e le
    · have f i : (1-x i)*(x (s i)-y (s i))=y (s i)*(x i-y i) := by
        have z := congrFun e i; dsimp [edge] at z; linear_combination z
      have h := congrArg (fun v : I → ℝ ↦ ∏ i,v i) (funext f)
      simp only [prod_mul_distrib] at h; rw [s.prod_comp (fun i ↦ x i-y i),s.prod_comp y] at h
      exact (mul_right_cancel₀ (prod_pos (fun i _ ↦ sub_pos.mpr (ge i))).ne' h).symm
  refine ⟨order,allProd p q P Q obs,?_,?_,?_⟩
  · intro pq r R e; by_cases rp : r=p; · exact Or.inl rp
    have h := (allProd p r P R e.symm (Ne.symm rp)).trans (allProd p q P Q obs pq).symm
    have logs := congrArg Real.log h
    rw [Real.log_prod (fun i _ ↦ (R i).1.ne'),Real.log_prod (fun i _ ↦ (Q i).1.ne')] at logs
    rcases compare r q R Q (e.trans obs) with eq|lt|gt
    · exact Or.inr eq
    · have strict := sum_lt_sum_of_nonempty univ_nonempty (fun i _ ↦ Real.log_lt_log (R i).1 (lt i))
      exact (strict.ne logs).elim
    · have strict := sum_lt_sum_of_nonempty univ_nonempty (fun i _ ↦ Real.log_lt_log (Q i).1 (gt i))
      exact (strict.ne logs.symm).elim
  · intro sum; rcases order with eq|lt|gt; · exact eq
    · exact ((sum_lt_sum_of_nonempty univ_nonempty (fun i _ ↦ lt i)).ne sum).elim
    · exact ((sum_lt_sum_of_nonempty univ_nonempty (fun i _ ↦ gt i)).ne sum.symm).elim
  · funext i; norm_num [edge]

end MathlibExt.Combinatorics.RingAddressChoiceCalibration
