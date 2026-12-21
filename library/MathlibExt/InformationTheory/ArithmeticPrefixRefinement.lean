/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace InformationTheory

open Finset

private lemma prefix_bounds {A : Type*} [Fintype A] [LinearOrder A] (w : A → ℝ)
    (w0 : ∀ i, 0 ≤ w i)
    (wn : ∑ i, w i = 1) (a : A) :
    let f := fun b => ∑ i, if i < b then w i else 0
    0 ≤ f a ∧ f a + w a ≤ 1 ∧ ∀ b, a < b → f a + w a ≤ f b := by
  intro f
  have atom i : (if i < a then w i else 0)+(if i = a then w a else 0) ≤ w i := by
    split_ifs <;> simp_all
  have e := sum_le_sum (s := univ) fun i _ => atom i
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,wn] at e
  refine ⟨sum_nonneg (fun i _ => by split <;> first | exact w0 _ | rfl),e,?_⟩
  intro b ab
  have atom' i : (if i < a then w i else 0)+(if i = a then w a else 0) ≤
      if i < b then w i else 0 := by split_ifs <;> simp_all; grind
  simpa only [f,sum_add_distrib,sum_ite_eq',mem_univ,ite_true] using
    sum_le_sum (s := univ) fun i _ => atom' i

/-- **Appending a symbol refines the arithmetic-coding interval of a prefix.**
Let the prefixes at one depth have a probability law $P$ on a finite ordered set, and let
$q_u$ be the conditional law of the next letter on a finite ordered alphabet. Give the pairs
$(u,x)$ lexicographic order and mass $P(u)q_u(x)$. If $F(u)$ is the cumulative mass strictly
before $u$, the new left endpoint is $F(u)+P(u)\sum_{z<x}q_u(z)$. Its half-open interval
has width $P(u)q_u(x)$, lies inside the parent interval, and is disjoint from the other
children of that parent. All parent intervals lie in $[0,1)$; zero masses give empty intervals.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part II, Exercise II.13(a–b), p. 268, asks about cumulative endpoints
and disjoint intervals for iid words. The refinement with prefix-dependent letter laws,
including zero-width cells, is proved here; no dyadic encoding theorem is claimed.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem arithmetic_prefix_refinement {U X : Type*} [Fintype U] [LinearOrder U]
    [Fintype X] [LinearOrder X] (p : U → ℝ) (q : U → X → ℝ) (hp : ∀ u, 0 ≤ p u)
    (pn : ∑ u, p u = 1) (hq : ∀ u x, 0 ≤ q u x) (qn : ∀ u, ∑ x, q u x = 1) :
    let F := fun u => ∑ v, if v < u then p v else 0
    let Q := fun u x => ∑ z, if z < x then q u z else 0
    let G := fun u x => ∑ z : U × X,
      if z.1 < u ∨ z.1 = u ∧ z.2 < x then p z.1 * q z.1 z.2 else 0
    let J := fun u x => Set.Ico (G u x) (G u x + p u * q u x)
    (∀ u x, G u x = F u + p u * Q u x) ∧
      (∀ u, Set.Ico (F u) (F u + p u) ⊆ Set.Ico 0 1) ∧
      (∀ u x, J u x ⊆ Set.Ico (F u) (F u + p u)) ∧
      ∀ u x y, x ≠ y → Disjoint (J u x) (J u y) := by
  intro F Q G J
  have form u x : G u x=F u+p u*Q u x := by
    dsimp only [G]; rw [Fintype.sum_prod_type]; have row v :
        (∑ z,if v < u ∨ v = u ∧ z < x then p v*q v z else 0) =
          (if v < u then p v else 0)+(if v = u then p u*Q u x else 0) := by
      rcases lt_trichotomy v u with lt|eq|gt
      · simp [lt,lt.ne,← mul_sum,qn]
      · subst v; simp only [lt_irrefl,false_or,true_and,ite_false,ite_true,zero_add]
        dsimp only [Q]; rw [mul_sum]; apply sum_congr rfl; intro z _; split <;> simp_all
      · simp [not_lt.mpr gt.le,gt.ne']
    simp only [row,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]; rfl
  refine ⟨form,?_,?_,?_⟩
  · intro u z hz; have h := prefix_bounds p hp pn u; exact ⟨h.1.trans hz.1,hz.2.trans_le h.2.1⟩
  · intro u x z hz; have h := prefix_bounds (q u) (hq u) (qn u) x
    change G u x ≤ z ∧ z < G u x+p u*q u x at hz; rw [form] at hz
    exact ⟨by linarith [mul_nonneg (hp u) h.1],
      by nlinarith [mul_le_mul_of_nonneg_left h.2.1 (hp u),hz.2]⟩
  · have before u x y (lt : x<y) : Disjoint (J u x) (J u y) := by
      apply Set.disjoint_left.mpr; intro z hz hz'
      have e := mul_le_mul_of_nonneg_left ((prefix_bounds (q u) (hq u) (qn u) x).2.2 y lt) (hp u)
      change _ ≤ z ∧ z < G u x+p u*q u x at hz; change G u y ≤ z ∧ _ at hz'
      rw [form] at hz hz'; linarith [hz.2,hz'.1,show p u*(Q u x+q u x)=p u*Q u x+p u*q u x by ring]
    intro u x y ne; rcases lt_or_gt_of_ne ne with h|h
    · exact before _ _ _ h
    · exact (before _ _ _ h).symm

end InformationTheory
