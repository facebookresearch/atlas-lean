/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Selective disclosure of a binary output seed

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, statistical distance, p. 169; §6.1–6.2, strong extraction, pp. 178–180. Vadhan retains the
full seed in strong extraction. The selective tag, two packing problems and sharp full-accuracy
cost are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.BudgetedSelectiveSeedRevelation
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Distinguishing distance after disclosing the names of selected seeds.**
For a binary output let $x_i$ be the signed difference of the joint masses at seed $i$ and
output one, with the same seed marginal under either law. A disclosed seed has its own tag;
all undisclosed seeds share one blank tag. Each tag contributes the absolute excess at one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, statistical distance, p. 169; §6.1–6.2, strong extraction, pp. 178–180. Vadhan compares
laws in variation and considers a public seed. This selectively disclosed distance is defined
here. -/
noncomputable def distance (x : I → ℝ) (S : Finset I) :=
  (∑ i ∈ S,|x i|)+|∑ i ∈ Sᶜ,x i|

/-- **An optimal seed disclosure solves one of two one-sided budget problems.**
On a finite seed alphabet with binary outputs and equal seed marginals, give each seed a
nonnegative integral cost and fix a budget. Optimize the disclosed sum of positive excesses
and the disclosed sum of negative excess magnitudes separately. At least one maximizing
set gives the optimal distance. Compare $b+2N$ with $-b+2P$, where $b$ is the total signed
excess, $N$ the optimal negative magnitude and $P$ the optimal positive sum. The full
public-seed distance is attainable precisely when disclosing all seeds of one strict sign
is affordable. Zero excesses require no disclosure.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, statistical distance, p. 169; §6.1–6.2, strong extraction, pp. 178–180. Vadhan retains
the seed in strong extraction. The budget optimum and the minimum cost for preserving the full
distinction are proved here. -/
theorem optimize (x : I → ℝ) (cost : I → ℕ) (budget : ℕ) :
    let p := fun i ↦ max (x i) 0; let n := fun i ↦ max (-x i) 0
    let ok := fun S : Finset I ↦ (∑ i ∈ S,cost i) ≤ budget
    let b := ∑ i,x i; let full := ∑ i,|x i|
    (∀ S,distance x S=max (b+2*(∑ i ∈ S,n i)) (-b+2*(∑ i ∈ S,p i))) ∧
      (∃ P N : Finset I,ok P ∧ ok N ∧
        (∀ S,ok S → (∑ i ∈ S,p i) ≤ ∑ i ∈ P,p i) ∧
        (∀ S,ok S → (∑ i ∈ S,n i) ≤ ∑ i ∈ N,n i) ∧
        IsGreatest {r : ℝ | ∃ S,ok S ∧ r=distance x S}
          (max (b+2*(∑ i ∈ N,n i)) (-b+2*(∑ i ∈ P,p i)))) ∧
      ((∃ S,ok S ∧ distance x S=full) ↔
        min (∑ i ∈ univ.filter (fun i ↦ x i>0),cost i)
          (∑ i ∈ univ.filter (fun i ↦ x i<0),cost i) ≤ budget) := by
  classical
  intro p n ok b full
  have parts i : |x i|=p i+n i ∧ x i=p i-n i := by
    dsimp [p,n]; rw [abs_eq_max_neg]; simp only [max_def]; split_ifs <;> constructor <;> linarith
  have formula S : distance x S=max (b+2*(∑ i ∈ S,n i)) (-b+2*(∑ i ∈ S,p i)) := by
    have dec := sum_add_sum_compl S x; change _=b at dec
    have small := sum_congr (s₁ := S) rfl (fun i _ ↦ (parts i).2)
    rw [sum_sub_distrib] at small
    dsimp only [distance]; simp_rw [(parts _).1,sum_add_distrib]
    rw [abs_eq_max_neg]; simp only [max_def]; split_ifs <;> linarith
  refine ⟨formula,?_,?_⟩
  · let opts := (univ : Finset (Finset I)).filter ok
    have eligible S : S∈opts ↔ ok S := by simp [opts]
    have non : opts.Nonempty := ⟨∅,eligible _ |>.mpr (by simp [ok])⟩
    obtain ⟨P,hP,pmax⟩ := exists_max_image opts (fun S ↦ ∑ i ∈ S,p i) non
    obtain ⟨N,hN,nmax⟩ := exists_max_image opts (fun S ↦ ∑ i ∈ S,n i) non
    have upper S (h : ok S) : distance x S ≤ max (b+2*(∑ i ∈ N,n i)) (-b+2*(∑ i ∈ P,p i)) := by
      rw [formula]; exact max_le_max (by linarith [nmax S ((eligible S).mpr h)])
        (by linarith [pmax S ((eligible S).mpr h)])
    refine ⟨P,N,(eligible P).mp hP,(eligible N).mp hN,fun S h ↦ pmax S ((eligible S).mpr h),
      fun S h ↦ nmax S ((eligible S).mpr h),?_,?_⟩
    · rcases le_total (b+2*(∑ i ∈ N,n i)) (-b+2*(∑ i ∈ P,p i)) with h|h
      · refine ⟨P,(eligible P).mp hP,le_antisymm ?_ (upper P ((eligible P).mp hP))⟩
        rw [max_eq_right h,formula]; exact le_max_right ..
      · refine ⟨N,(eligible N).mp hN,le_antisymm ?_ (upper N ((eligible N).mp hN))⟩
        rw [max_eq_left h,formula]; exact le_max_left ..
    · rintro _ ⟨S,h,rfl⟩; exact upper S h
  · let P := univ.filter (fun i ↦ 0 < x i); let N := univ.filter (fun i ↦ x i < 0)
    have exact' S : distance x S=full ↔ P⊆S ∨ N⊆S := by
      have total := sum_add_sum_compl S (fun i ↦ |x i|); dsimp only [distance,full]
      rw [← total,add_right_inj]; constructor
      · intro h; rcases le_total 0 (∑ i ∈ Sᶜ,x i) with ge|le
        · right; rw [abs_of_nonneg ge] at h
          have z : (∑ i ∈ Sᶜ,(|x i|-x i))=0 := by rw [sum_sub_distrib,h,sub_self]
          intro i hi; by_contra no; have e := (sum_eq_zero_iff_of_nonneg
            (fun i _ ↦ sub_nonneg.mpr (le_abs_self (x i)))).mp z i (mem_compl.mpr no)
          have neg := (mem_filter.mp hi).2; rw [abs_of_neg neg] at e; linarith
        · left; rw [abs_of_nonpos le] at h
          have z : (∑ i ∈ Sᶜ,(|x i|+x i))=0 := by rw [sum_add_distrib,← h]; ring
          intro i hi; by_contra no; have e := (sum_eq_zero_iff_of_nonneg
            (fun i _ ↦ by linarith [neg_abs_le (x i)] : ∀ i ∈ Sᶜ,0 ≤ |x i|+x i)).mp
              z i (mem_compl.mpr no)
          have pos := (mem_filter.mp hi).2; rw [abs_of_pos pos] at e; linarith
      · rintro (ps|ns)
        · have le i (hi : i∈Sᶜ) : x i ≤ 0 :=
            le_of_not_gt (fun h ↦ (mem_compl.mp hi) (ps (by simp [P,h])))
          rw [abs_of_nonpos (sum_nonpos le),← sum_neg_distrib]
          exact sum_congr rfl (fun i hi ↦ (abs_of_nonpos (le i hi)).symm)
        · have ge i (hi : i∈Sᶜ) : 0 ≤ x i :=
            le_of_not_gt (fun h ↦ (mem_compl.mp hi) (ns (by simp [N,h])))
          rw [abs_of_nonneg (sum_nonneg ge)]
          exact sum_congr rfl (fun i hi ↦ (abs_of_nonneg (ge i hi)).symm)
    change _ ↔ min (∑ i ∈ P,cost i) (∑ i ∈ N,cost i) ≤ budget
    rw [min_le_iff]; constructor
    · rintro ⟨S,bs,h⟩; rcases (exact' S).mp h with e|e
      · exact Or.inl ((sum_le_sum_of_subset e).trans bs)
      · exact Or.inr ((sum_le_sum_of_subset e).trans bs)
    · rintro (h|h)
      · exact ⟨P,h,(exact' P).mpr (Or.inl (Subset.rfl))⟩
      · exact ⟨N,h,(exact' N).mpr (Or.inr (Subset.rfl))⟩

end MathlibExt.Probability.BudgetedSelectiveSeedRevelation
