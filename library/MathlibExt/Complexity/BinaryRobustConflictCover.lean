/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set MeasureTheory
open scoped BigOperators

/-- **Conflicts of opposite labels determine optimal worst-case classification error.**
Each observation has a binary label, nonnegative weight, and a nonempty finite set of
possible reports. A rule errs robustly if some allowed report is mislabeled. Its least
possible error weight equals the least weight of a cover of opposite-label pairs with
intersecting report sets. Randomized binary decisions cannot improve the optimum: for
any table of probabilities of answering true, a common threshold gives error weight at
most the sum of the observation weights times their worst misclassification probabilities.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.43, p. 54, describes label disagreement under random bit
changes. The worst-case neighborhood risk and common threshold rounding result are proved here. -/
theorem binary_robust_conflict_cover {I X : Type*} [Fintype I] [Finite X]
    (y : I → Bool) (w : I → ℝ) (pw : ∀ i, 0 ≤ w i) (B : I → Finset X) (ne : ∀ i, (B i).Nonempty) :
    let err := fun (f : X → Bool) => univ.filter (fun i => ∃ x∈B i,f x≠y i)
    let wt := fun (S : Finset I) => ∑ i∈S,w i
    let cover := fun (S : Finset I) => ∀ i j,y i≠y j → ¬Disjoint (B i) (B j) → i∈S ∨ j∈S
    let risk := fun (q : X → ℝ) => ∑ i,w i*
      (if y i then 1-(B i).inf' (ne i) q else (B i).sup' (ne i) q)
    (∃ f,cover (err f) ∧ (∀ S,cover S → wt (err f)≤wt S) ∧ ∀ g,wt (err f)≤wt (err g)) ∧
      ∀ q,(∀ x,q x∈Set.Icc (0:ℝ) 1) → ∃ t∈Ioc (0:ℝ) 1,
        wt (err (fun x => decide (t≤q x)))≤risk q := by
  classical
  let _ := Fintype.ofFinite X
  intro err wt cover risk
  have hits f : cover (err f) := by
    intro i j diff overlap; obtain ⟨x,ix,jx⟩ := not_disjoint_iff.mp overlap
    by_cases e : f x=y i
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _,x,jx,fun h => diff (e.symm.trans h)⟩)
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,x,ix,e⟩)
  have rule S (c : cover S) : ∃ f,err f⊆S := by
    let f := fun x => decide (∃ i,i∉S ∧ y i=true ∧ x∈B i)
    refine ⟨f,?_⟩; intro i bad; by_contra off; obtain ⟨x,hx,mismatch⟩ := (mem_filter.mp bad).2
    cases e : y i with
    | true => exact mismatch (e ▸ decide_eq_true ⟨i,off,e,hx⟩)
    | false => have yes : f x=true := by cases v : f x <;> simp_all
               obtain ⟨j,out,hj,m⟩ := of_decide_eq_true yes
               exact (c i j (by simp [e,hj]) (not_disjoint_iff.mpr ⟨x,hx,m⟩)).elim off out
  obtain ⟨f,_,best⟩ := (univ : Finset (X → Bool)).exists_min_image
    (fun f => wt (err f)) univ_nonempty
  refine ⟨⟨f,hits f,?_,fun g => best g (mem_univ _)⟩,?_⟩
  · intro S h; obtain ⟨g,sub⟩ := rule S h
    exact (best g (mem_univ _)).trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pw i))
  · intro q bounds
    let low := fun i => (B i).inf' (ne i) q; let high := fun i => (B i).sup' (ne i) q
    have lo i : low i∈Icc (0:ℝ) 1 := by
      obtain ⟨x,_,h⟩ := exists_mem_eq_inf' (ne i) q
      change (B i).inf' _ q∈Set.Icc _ _; rw [h]; exact bounds x
    have hi i : high i∈Icc (0:ℝ) 1 := by
      obtain ⟨x,_,h⟩ := exists_mem_eq_sup' (ne i) q
      change (B i).sup' _ q∈Set.Icc _ _; rw [h]; exact bounds x
    let D := fun i => if y i then Ioc (low i) 1 else Ioc 0 (high i)
    have ds i : MeasurableSet (D i) := by dsimp only [D]; split <;> exact measurableSet_Ioc
    have subset i : D i⊆Ioc (0:ℝ) 1  := by
      dsimp only [D]; split
      · intro t h; exact ⟨(lo i).1.trans_lt h.1,h.2⟩
      · intro t h; exact ⟨h.1,h.2.trans (hi i).2⟩
    let cost := fun t : ℝ => ∑ i,(D i).indicator (fun _ => w i) t
    have costEq t (ht : t∈Ioc (0:ℝ) 1) : wt (err (fun x => decide (t≤q x)))=cost t := by
      dsimp only [cost,wt,err]; rw [sum_filter]; apply sum_congr rfl; intro i _
      dsimp only [D]; cases y i with
      | false => simp [Set.indicator,ht.1,high,le_sup'_iff]
      | true => simp [Set.indicator,ht.2,low,inf'_lt_iff]
    have part i : Integrable ((D i).indicator (fun _ => w i)) volume := by
      apply (integrable_indicator_iff (ds i)).mpr
      exact integrableOn_const (C := w i)
        (hs := ((measure_mono (μ := volume) (subset i)).trans_lt measure_Ioc_lt_top).ne)
    have integ : Integrable cost volume := integrable_finsetSum _ (fun i _ => part i)
    have tot : (∫ t in Ioc (0:ℝ) 1,cost t)=risk q := by
      rw [show cost=fun t => ∑ i,(D i).indicator (fun _ => w i) t from rfl,
        integral_finsetSum _ (fun i _ => (part i).integrableOn)]
      apply sum_congr rfl; intro i _
      rw [setIntegral_indicator (ds i),inter_eq_right.mpr (subset i),setIntegral_const]
      dsimp only [D]; cases y i <;> simp [(lo i).2,(hi i).1,low,high,smul_eq_mul,mul_comm]
    obtain ⟨t,ht,e⟩ := exists_le_setAverage (μ := volume) (s := Ioc (0:ℝ) 1)
      (by simp) measure_Ioc_lt_top.ne integ.integrableOn
    refine ⟨t,ht,?_⟩; rw [costEq t ht]; simpa [setAverage_eq,tot] using e

end MathlibExt.Probability
