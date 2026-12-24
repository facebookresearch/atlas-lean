/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Classical in
/-- **Matching fractional rectangle certificates tensorize under conjunction.**
Let a Boolean table on finite row and column sets have a finite collection of accepting
rectangles with nonnegative weights totaling $c$, covering each one-entry with weight at
least one. Suppose nonnegative masses on the one-entries also total $c$ and every accepting
rectangle carries at most one unit of mass. For $k$ independent input positions (without
any probabilistic assumption), require all $k$ entries to be one. The product cover has
weight $c^k$, and every fractional cover of this conjunction costs at least $c^k$, even
when its rectangles need not split coordinatewise. The empty conjunction is true.

Source: M. Karchmer, E. Kushilevitz and N. Nisan, *Fractional covers and communication
complexity*, SIAM J. Discrete Math. 8(1) (1995), 76–92 (Definition 2.3 and the dual program in
the proof of Lemma 2.4, p. 79; Theorem 2.6, credited there to L. Lovász (1975); Lemma 2.9;
Section 2.3 and Theorem 2.12; pp. 79–81) (not read; unverified). The source states these for
the optimal fractional cover numbers; this declaration instead takes a fractional cover and a
packing of equal total weight as hypotheses. -/
theorem fractional_rectangle_product {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
    (f : X → Y → Bool) (A : I → Finset X) (B : I → Finset Y) (v : I → ℝ)
    (w : X × Y → ℝ) (v0 : ∀ i, 0 ≤ v i) (w0 : ∀ t, 0 ≤ w t)
    (support : ∀ t, f t.1 t.2 = false → w t = 0)
    (mono : ∀ i, ∀ x ∈ A i, ∀ y ∈ B i, f x y = true)
    (cover : ∀ x y, f x y = true → 1 ≤ ∑ i, if x ∈ A i ∧ y ∈ B i then v i else 0)
    (pack : ∀ (U : Finset X) (V : Finset Y), (∀ x ∈ U, ∀ y ∈ V, f x y = true) →
      ∑ t ∈ U ×ˢ V, w t ≤ 1)
    (matchCost : ∑ t, w t = ∑ i, v i) (k : ℕ) :
    let P := fun t : Fin k → X × Y => ∀ j,f (t j).1 (t j).2=true
    let R := fun (a : Fin k → I) (t : Fin k → X × Y) => ∀ j,(t j).1 ∈ A (a j) ∧ (t j).2 ∈ B (a j)
    (∀ a : Fin k → I, 0 ≤ ∏ j,v (a j)) ∧ (∀ a t, R a t → P t) ∧
    (∀ t, P t → 1 ≤ ∑ a, if R a t then ∏ j,v (a j) else 0) ∧
    (∑ a : Fin k → I, ∏ j,v (a j)) = (∑ i,v i)^k ∧
    ∀ (J : Type) [Fintype J] (U : J → Finset (Fin k → X)) (V : J → Finset (Fin k → Y))
      (weight : J → ℝ), (∀ h, 0 ≤ weight h) →
      (∀ h (x : Fin k → X) (_ : x ∈ U h) (y : Fin k → Y) (_ : y ∈ V h), ∀ j,f (x j) (y j)=true) →
      (∀ t, P t → 1 ≤ ∑ h,
        if (fun j => (t j).1) ∈ U h ∧ (fun j => (t j).2) ∈ V h then weight h else 0) →
      (∑ i,v i)^k ≤ ∑ h,weight h := by
  classical
  intro P R
  let W := fun t : Fin k → X × Y => ∏ j,w (t j)
  refine ⟨fun a => prod_nonneg (fun j _ => v0 _),
    fun a t mem j => mono (a j) _ (mem j).1 _ (mem j).2,?_,
    by rw [← Fintype.prod_sum]; simp,?_⟩
  · intro t good
    have eq a : (if R a t then ∏ j,v (a j) else 0) =
        ∏ j, if (t j).1 ∈ A (a j) ∧ (t j).2 ∈ B (a j) then v (a j) else 0 := by
      by_cases h : R a t
      · rw [ite_eq_left h]; exact prod_congr rfl fun j _ => (ite_eq_left (h j)).symm
      · rw [ite_eq_right h]; symm; obtain ⟨j,ne⟩ := not_forall.mp h
        exact prod_eq_zero (mem_univ j) (ite_eq_right ne)
    simp_rw [eq]; rw [← Fintype.prod_sum (fun j i =>
      if (t j).1 ∈ A i ∧ (t j).2 ∈ B i then v i else 0)]
    let F j := ∑ i, if (t j).1 ∈ A i ∧ (t j).2 ∈ B i then v i else 0
    have le (S : Finset (Fin k)) : 1 ≤ ∏ j ∈ S,F j := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S hj ih => rw [prod_insert hj]
                            exact one_le_mul_of_one_le_of_one_le (cover _ _ (good j)) ih
    exact le univ
  intro J inst U V weight nonneg accepted all
  let hit h (t : Fin k → X × Y) := (fun j => (t j).1) ∈ U h ∧ (fun j => (t j).2) ∈ V h
  have cap h : (∑ t, if hit h t then W t else 0) ≤ 1 := by
    let Xs j := (U h).image fun x => x j
    let Ys j := (V h).image fun y => y j
    have each j := pack (Xs j) (Ys j) (by
      intro x hx y hy; obtain ⟨a,ha,rfl⟩ := mem_image.mp hx; obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact accepted h a ha b hb j)
    let z j (xy : X × Y) := if xy ∈ Xs j ×ˢ Ys j then w xy else 0
    have le t : (if hit h t then W t else 0) ≤ ∏ j,z j (t j) := by
      split_ifs with ok
      · exact le_of_eq (prod_congr rfl fun j _ => by
          have mem : t j ∈ Xs j ×ˢ Ys j := mem_product.mpr
            ⟨mem_image_of_mem _ ok.1,mem_image_of_mem _ ok.2⟩
          exact (ite_eq_left mem).symm)
      · apply prod_nonneg; intro j _; dsimp [z]; split <;> simp [w0]
    refine (sum_le_sum fun t _ => le t).trans ?_
    rw [← Fintype.prod_sum]
    have nn j : 0 ≤ ∑ t,z j t := sum_nonneg fun t _ => by dsimp [z]; split <;> simp [w0]
    have row j : (∑ t,z j t) ≤ 1 := by
      dsimp only [z]; rw [← sum_filter,filter_mem_eq_inter,univ_inter]; exact each j
    have leS (S : Finset (Fin k)) : (∏ j ∈ S, ∑ t,z j t) ≤ 1 := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S hj ih => rw [prod_insert hj]
                            simpa only [one_mul] using (mul_le_mul (row j) ih
                              (prod_nonneg fun i _ => nn i) zero_le_one)
    exact leS univ
  have total : ∑ t, W t = (∑ i,v i)^k := by
    dsimp only [W]; rw [← Fintype.prod_sum (fun (_ : Fin k) t => w t)]; simp [matchCost]
  rw [← total]; calc _ ≤ ∑ t, ∑ h, if hit h t then W t*weight h else 0 := by
                       apply sum_le_sum; intro t _
                       have pull h : (if hit h t then W t*weight h else 0) =
                           W t*(if hit h t then weight h else 0) := by split <;> simp
                       simp_rw [pull, ← mul_sum]
                       by_cases good : P t
                       · exact le_mul_of_one_le_right (prod_nonneg fun j _ => w0 _) (all t good)
                       · obtain ⟨j,out⟩ := not_forall.mp good
                         have zero : W t=0 :=
                           prod_eq_zero (mem_univ j) (support _ (by simpa using out))
                         simp [zero]
                     _ ≤ _ := by
                       rw [sum_comm]; apply sum_le_sum; intro h _
                       have e t : (if hit h t then W t*weight h else 0) =
                           (if hit h t then W t else 0)*weight h := by
                         split <;> simp
                       simp_rw [e, ← sum_mul]; exact mul_le_of_le_one_left (nonneg h) (cap h)

end MathlibExt.Computability.CommunicationComplexity
