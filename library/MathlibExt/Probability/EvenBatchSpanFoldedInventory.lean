/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Mean spans of even-sized batches on an ordered grid

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent samples, pp. 24–25. Vadhan uses independent finite sampling. The folded
cumulative inventory and finite even-size inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.EvenBatchSpanFoldedInventory
open Finset

/-- **Mean span in a positive-size iid batch measured on equally spaced cuts.**
At a cut with cumulative probability $u$, a batch of $k$ spans it unless all draws lie
on one side. Summing those crossing probabilities counts the expected number of cuts spanned.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent samples, pp. 24–25. Vadhan considers independent draws on a finite domain.
The grid-span measurement used for this inverse is defined here. -/
noncomputable def span {I : Type*} [Fintype I] (F : I → ℝ) (k : ℕ) := ∑ i,(1-F i^k-(1-F i)^k)

/-- **A finite even-batch span curve identifies folded cumulative multiplicities.**
Take the same finite cut grid in both experiments and strictly interior cumulative masses.
Even sample sizes from two up to eight times the number of cuts suffice. The observations
agree precisely when the pooled multiset of masses and complementary masses agrees, after
which all positive batch sizes agree. Two strictly increasing real-valued profiles on three cuts,
distinct and not related by reversing the score axis, have the same span at every batch size.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent samples, pp. 24–25. Vadhan samples independently. The folded histogram from
even batch sizes and the example of two nonreflected strictly increasing real profiles are proved
here. -/
theorem identify {I : Type*} [Fintype I] (F G : I → ℝ) (p : ∀ i, F i ∈ Set.Ioo (0 : ℝ) 1)
    (q : ∀ i, G i ∈ Set.Ioo (0 : ℝ) 1) :
    let pair := fun (H : I → ℝ) (a : I × Bool) ↦ if a.2 then H a.1 else 1-H a.1
    let count := fun H (t : ℝ) ↦ (univ.filter (fun a ↦ pair H a=t)).card
    ((∀ j,j < 4*Fintype.card I → span F (2*(j+1))=span G (2*(j+1))) ↔ ∀ t,count F t=count G t) ∧
      ((∀ t,count F t=count G t) → ∀ k,span F k=span G k) ∧
      ∃ A B : Fin 3 → ℝ,StrictMono A ∧ StrictMono B ∧ A≠B ∧ (∃ i,A i+B i.rev≠1) ∧
        ∀ k,span A k=span B k := by
  classical
  intro pair count
  let V := univ.image (pair F) ∪ univ.image (pair G)
  have positive t (ht : t∈V) : 0 < t := by
    rcases mem_union.mp ht with h|h <;> obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp h <;> cases b <;>
      dsimp only [pair] <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
      first | exact (p i).1 | exact (q i).1 | exact sub_pos.mpr (p i).2 | exact sub_pos.mpr (q i).2
  have cover (H : I → ℝ) (inc : ∀ i,pair H i∈V) k :
      (∑ t ∈ V,(count H t:ℝ)*t^k)=Fintype.card I-span H k := by
    dsimp only [count]; simp_rw [card_filter,Nat.cast_sum,sum_mul]; rw [sum_comm]
    have cell a : (∑ t ∈ V,((if pair H a=t then 1 else 0 : ℕ):ℝ)*t^k)=pair H a^k := by
      by_cases z : pair H a∈V; · simp [z]
      exact (z (inc a)).elim
    simp_rw [cell]; rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_bool]; dsimp [pair,span]
    simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]; ring
  have HF := cover F (fun i ↦ mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
  have HG := cover G (fun i ↦ mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
  have back (h : ∀ t,count F t=count G t) k : span F k=span G k := by
    have a := HF k; have b := HG k; simp_rw [h] at a; linarith only [a,b]
  refine ⟨⟨?_,fun h _ _ ↦ back h _⟩,back,?_⟩
  · intro obs; let e := (Fintype.equivFin V).symm; let x := fun j ↦ (e j).val
    let f := fun j ↦ ((count F (x j):ℝ)-count G (x j))*(x j)^2
    have nz j := positive (x j) (e j).property
    have inj : Function.Injective (fun j ↦ (x j)^2) := by
      intro i j h; apply e.injective; apply Subtype.ext; change x i=x j
      nlinarith only [h,nz i,nz j]
    have cap : V.card ≤ 4*Fintype.card I := (card_union_le ..).trans (by
      have a := card_image_le (s := univ) (f := pair F)
      have b := card_image_le (s := univ) (f := pair G)
      simp only [card_univ,Fintype.card_prod,Fintype.card_bool] at a b; omega)
    have z := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (v := f) inj (fun j ↦ by
      have ob := obs j.val (lt_of_lt_of_le (by simpa using j.isLt) cap)
      have tr := e.sum_comp (fun a : V ↦ ((count F a.val:ℝ)-count G a.val)*a.val^(2*(j.val+1)))
      change (∑ i,f i*((x i)^2)^j.val)=0
      have term i : f i*((x i)^2)^j.val=((count F (x i):ℝ)-count G (x i))*(x i)^(2*(j.val+1)) := by
        dsimp [f]; rw [pow_mul,pow_succ]; ring
      simp_rw [term]; rw [tr,sum_coe_sort V (fun t ↦ ((count F t:ℝ)-count G t)*t^(2*(j.val+1)))]
      simp_rw [sub_mul,sum_sub_distrib,HF,HG,ob,sub_self])
    intro t; by_cases ht : t∈V
    · let i := e.symm ⟨t,ht⟩; have eq := congrFun z i; have xt : x i=t := by simp [x,i]
      change ((count F (x i):ℝ)-count G (x i))*(x i)^2=0 at eq; rw [xt] at eq
      have h := (mul_eq_zero.mp eq).resolve_right (pow_ne_zero _ (positive t ht).ne')
      exact_mod_cast sub_eq_zero.mp h
    · have none (H : I → ℝ) (h : ∀ a,pair H a∈V) : count H t=0 := by
        dsimp [count]; simp [show ∀ a,pair H a ≠ t from fun a he ↦ ht (he ▸ h a)]
      exact (none F (fun a ↦ mem_union_left _ (mem_image_of_mem _ (mem_univ a)))).trans
        (none G (fun a ↦ mem_union_right _ (mem_image_of_mem _ (mem_univ a)))).symm
  · let A : Fin 3 → ℝ := ![1/5,3/10,3/5]; let B : Fin 3 → ℝ := ![1/5,2/5,7/10]
    refine ⟨A,B,?_,?_,?_,⟨0,?_⟩,?_⟩
    · intro i j h; fin_cases i <;> fin_cases j <;> norm_num [A] at *
    · intro i j h; fin_cases i <;> fin_cases j <;> norm_num [B] at *
    · intro h; have he := congrFun h 1; norm_num [A,B] at he
    · norm_num [A,B,Fin.rev]
    · intro k; norm_num [A,B,span,Fin.sum_univ_three]; ring

end MathlibExt.Probability.EvenBatchSpanFoldedInventory
