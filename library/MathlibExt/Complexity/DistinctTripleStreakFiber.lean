/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **All distinct-triple streak probabilities can miss a genuine change of source within batches.**
One positive ternary iid source is selected for each batch. For a streak of overlapping
all-distinct triples, after the first three draws each extra symbol is forced. On a
known finite grid of distinct, positive three-probability products, the whole streak
curve identifies exactly the mass and mass-weighted pair sum at each product. In
particular even an infinite list of streak readings can miss within-product mixing;
an independent-pair repeat audit within the same batch can detect it.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies the product law for letters within a
class; Exercise 1.23(b), p. 38, motivates the independent-pair collision audit. The fiber of
hidden-class triple streak observations is proved here. -/
theorem distinct_triple_streak_fiber {I : Type*} [Fintype I] (z : I → ℝ)
    (pos : ∀ i, 0 < z i) (sep : Function.Injective z) :
    let read := fun (u v : I → ℝ) (n : ℕ) => ∑ i,
      (z i)^(n/3+1)*(if n%3=0 then 6*u i else if n%3=1 then 2*u i else 2*v i)
    (∀ u v U V : I → ℝ,(∀ n,read u v n=read U V n) ↔ u=U ∧ v=V) ∧
      (let prod := fun a b c : ℝ => a*b*c
       let pair := fun a b c : ℝ => a*b+b*c+a*c
       let sq := fun t : ℝ => (1-2*t)^2
       let w := pair (5/39) (10/39) (24/39)
       let l := pair (6/39) (8/39) (25/39)
       let h := pair (4/39) (15/39) (20/39)
       let a := 2/7
       prod (5/39) (10/39) (24/39)=prod (6/39) (8/39) (25/39) ∧
         prod (5/39) (10/39) (24/39)=prod (4/39) (15/39) (20/39) ∧
         w=a*h+(1-a)*l ∧ sq w<a*sq h+(1-a)*sq l) := by
  classical
  intro read
  have moments (d : I → ℝ) (zero : ∀ j : ℕ,∑ i,d i*(z i)^j=0) : ∀ i,d i=0 := by
    have isolate (S : Finset I) (k : ℕ) : ∑ i,d i*(z i)^k*(∏ j∈S,(z i-z j))=0 := by
      induction S using Finset.induction_on generalizing k with
      | empty => simpa using zero k
      | insert x T hx ih =>
        simp_rw [prod_insert hx]; have id i : d i*(z i)^k*((z i-z x)*∏ j∈T,(z i-z j))=
            d i*(z i)^(k+1)*(∏ j∈T,(z i-z j))-z x*(d i*(z i)^k*(∏ j∈T,(z i-z j))) := by
              rw [pow_succ]; ring
        simp_rw [id]; rw [sum_sub_distrib,←mul_sum,ih,ih]; ring
    intro i; let S := (univ : Finset I).erase i; have e := isolate S 0
    have out j (ne : j≠i) : (∏ t∈S,(z j-z t))=0 :=
      prod_eq_zero (mem_erase.mpr ⟨ne,mem_univ _⟩) (sub_self _)
    have yes : (∏ t∈S,(z i-z t))≠0 := prod_ne_zero_iff.mpr fun j hj =>
       sub_ne_zero.mpr (sep.ne (Ne.symm (mem_erase.mp hj).1))
    rw [sum_eq_single i (fun j _ ne => by rw [out j ne,mul_zero]) (by simp),pow_zero,mul_one] at e
    exact (mul_eq_zero.mp e).resolve_right yes
  refine ⟨?_,by norm_num⟩; intro u v U V; constructor
  · intro all
    have pick (a b : I → ℝ) (c : ℝ) (pc : 0<c)
        (eq : ∀ k : ℕ,(∑ i,(z i)^(k+1)*(c*a i))=∑ i,(z i)^(k+1)*(c*b i)) : a=b := by
      have zro k := sub_eq_zero.mpr (eq k); simp_rw [←sum_sub_distrib] at zro
      have m := moments (fun i => (a i-b i)*c*z i) (by
        intro j; convert zro j using 1; apply sum_congr rfl; intro i _; rw [pow_succ]; ring)
      funext i
      exact sub_eq_zero.mp
        ((mul_eq_zero.mp ((mul_eq_zero.mp (m i)).resolve_right (pos i).ne')).resolve_right pc.ne')
    constructor
    · apply pick _ _ 6 (by norm_num); intro k; simpa [read] using all (3*k)
    · apply pick _ _ 2 (by norm_num); intro k
      have q : (3*k+2)/3=k := by omega
      have r : (3*k+2)%3=2 := by omega
      simpa [read,q,r] using all (3*k+2)
  · rintro ⟨rfl,rfl⟩; exact fun _ => rfl

end MathlibExt.Probability
