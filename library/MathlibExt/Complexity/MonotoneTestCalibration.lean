/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.CylinderDerivative
import MathlibExt.Probability.Percolation.SharpThreshold
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open StatMech StatMech.Percolation Finset Polynomial Set
open scoped BigOperators

/-- **A nonconstant monotone Boolean event has a unique bias for each target volume.**
Give the bits of a finite input independent Bernoulli trials at the common bias $p$.
Suppose an increasing event contains some but not all inputs. Its probability increases
strictly as $p$ goes from zero to one. For every prescribed probability strictly
between zero and one there is exactly one bias in that open interval attaining it.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.27, p. 238, which asks for existence of an interior bias
giving a prescribed acceptance probability, and the uniqueness used in Exercise 8.28 on the same
page. Exercise 8.29 on the same page states that, for a nonconstant monotone function, the
probability of the value True is strictly increasing in the bias $p$ on $[0, 1]$. -/
theorem monotone_test_calibration {E : Type*} [Fintype E] [DecidableEq E]
    (A : Set (ConfigSpace E)) (inc : IsIncreasing A) (yes : A.Nonempty) (no : Aᶜ.Nonempty) :
    StrictMonoOn (measureProb A) (Icc 0 1) ∧
      ∀ α ∈ Ioo (0:ℝ) 1, ∃! p, p ∈ Ioo (0:ℝ) 1 ∧ measureProb A p=α := by
  classical
  let f := fun p => prob p A
  let Q : ℝ[X] := ∑ ω : ConfigSpace E,C (A.indicator (fun _ => (1:ℝ)) ω)*
    ∏ i,if ω i then X else 1-X
  have ev x : Q.eval x=f x := by
    change (evalRingHom x) Q=_
    dsimp only [Q,f,prob,configWeight,edgeWeight]
    rw [map_sum]; apply sum_congr rfl; intro ω _
    rw [map_mul,map_prod]; simp [apply_ite]
  have bot : (fun _ : E => false) ∉ A := by
    intro h; obtain ⟨y,hy⟩ := no
    exact hy (inc (show (fun _ => false)≤y from fun i => Bool.false_le _) h)
  have top : (fun _ : E => true) ∈ A := by
    obtain ⟨y,hy⟩ := yes; exact inc (show y≤(fun _ => true) from fun i => Bool.le_true _) hy
  have endpoint (b : Bool) : f (if b then 1 else 0)=if (fun _ : E => b)∈A then 1 else 0 := by
    dsimp only [f,prob]; rw [sum_eq_single (fun _ => b)]
    · cases b <;> simp [configWeight,edgeWeight,Set.indicator_apply]
    · intro y _ ne; obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
      have w : configWeight (if b then 1 else 0) y=0 := by
        apply prod_eq_zero (mem_univ i); dsimp only [edgeWeight]
        cases b <;> cases h : y i <;> simp_all
      simp [w]
    · simp
  have zero : f 0=0 := by simpa [bot] using endpoint false
  have one : f 1=1 := by simpa [top] using endpoint true
  have mon := TwoDim.sth_prob_monotoneOn A inc
  have strict : StrictMonoOn f (Icc 0 1) := by
    intro x hx y hy xy; refine lt_of_le_of_ne (mon hx hy xy.le) ?_
    intro eq
    have same : Q=C (f x) := Q.eq_of_infinite_eval_eq _ ((Icc_infinite xy).mono fun z hz => by
      change Q.eval z=(C (f x)).eval z
      have inside : z∈Set.Icc (0:ℝ) 1 := ⟨hx.1.trans hz.1,hz.2.trans hy.2⟩
      rw [ev,eval_C]
      exact le_antisymm ((mon inside hy hz.2).trans_eq eq.symm) (mon hx inside hz.1))
    have a := ev 0; have b := ev 1; rw [same,eval_C,zero] at a; rw [same,eval_C,one] at b; linarith
  have realEq p (hp : p∈Icc (0:ℝ) 1) : measureProb A p=f p := measureProb_eq_prob A hp.1 hp.2
  have S : StrictMonoOn (measureProb A) (Icc 0 1) := fun x hx y hy h => by
    rw [realEq x hx,realEq y hy]; exact strict hx hy h
  refine ⟨S,?_⟩; intro α hα
  obtain ⟨p,hp,hit⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1)
    (TwoDim.sth_prob_differentiable A).continuous.continuousOn
    (show α∈Icc (f 0) (f 1) by rw [zero,one]; exact ⟨hα.1.le,hα.2.le⟩)
  have inter : p∈Ioo (0:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hp.1 ?_,lt_of_le_of_ne hp.2 ?_⟩ <;> intro e <;> subst p <;> simp_all [f]
  refine ⟨p,⟨inter,(realEq p hp).trans hit⟩,?_⟩
  intro z hz; exact S.injOn ⟨hz.1.1.le,hz.1.2.le⟩ hp (hz.2.trans ((realEq p hp).trans hit).symm)

end MathlibExt.Complexity
