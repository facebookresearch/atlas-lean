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
open Finset
open scoped BigOperators

/-- **Ternary one- and two-step self-return readings identify a state-dependent refresh.**
At every step, conditional on the entire past ending at $i$, retain the current label
unless a redraw is triggered with strictly positive chance $s_i>0$. Given that history
and a trigger, draw afresh from the same positive law $p$ at every state. For each of the
three starting states $i$, record only the chances of seeing $i$ after one and two steps.
These diagonal readings identify all three redraw probabilities and the redraw law.
No direct observation of a transition between different labels is needed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.12, p. 236, asks about a coordinate refresh kernel for a
uniform alphabet. Recovery of a nonuniform ternary reset law with three unknown move
probabilities is proved here. -/
theorem ternary_return_refresh_inverse (s p t q : Fin 3 → ℝ) (ps : ∀ i, 0 < s i)
    (pp : ∀ i, 0 < p i) (pt : ∀ i, 0 < t i) (pq : ∀ i, 0 < q i) :
    let K := fun (s p : Fin 3 → ℝ) (i j : Fin 3) => (if i=j then 1-s i else 0)+s i*p j
    let R := fun s p i => ∑ j,K s p i j*K s p j i
    ((∀ i,K s p i i=K t q i i ∧ R s p i=R t q i) ↔ s=t ∧ p=q) := by
  classical
  intro K R
  let u := fun i => s i*p i; let v := fun i => t i*q i
  have pair (s p : Fin 3 → ℝ) i : R s p i-(K s p i i)^2=
      ∑ j∈univ.erase i,(s i*p i)*(s j*p j) := by
    dsimp only [R]; rw [←sum_erase_add _ _ (mem_univ i)]; rw [←pow_two,add_sub_cancel_right]
    apply sum_congr rfl; intro j hj; have ne := ne_of_mem_erase hj
    dsimp only [K]; rw [ite_eq_right ne,ite_eq_right ne.symm]; ring
  constructor
  · intro data
    have row i : (∑ j∈univ.erase i,u i*u j)=∑ j∈univ.erase i,v i*v j := by
      dsimp only [u,v]; rw [←pair,←pair,(data i).1,(data i).2]
    let f := fun (u : Fin 3 → ℝ) =>
      (![u 0*u 1+u 0*u 2,u 0*u 1+u 1*u 2,u 0*u 2+u 1*u 2] : Fin 3 → ℝ)
    have form (v : Fin 3 → ℝ) (i : Fin 3) : (∑ j∈univ.erase i,v i*v j)=f v i := by
      have z := sum_erase_add univ (fun j => v i*v j) (mem_univ i)
      rw [show (∑ j∈univ.erase i,v i*v j)=(∑ j,v i*v j)-v i*v i by linarith only [z]]
      fin_cases i <;> simp [f,Fin.sum_univ_succ] <;> ring
    have e i : f u i=f v i := by rw [←form,←form,row]
    have a := e 0; have b := e 1; have c := e 2
    change u 0*u 1+u 0*u 2=v 0*v 1+v 0*v 2 at a
    change u 0*u 1+u 1*u 2=v 0*v 1+v 1*v 2 at b
    change u 0*u 2+u 1*u 2=v 0*v 2+v 1*v 2 at c
    have p01 : u 0*u 1=v 0*v 1 := by linear_combination (a+b-c)/2
    have p02 : u 0*u 2=v 0*v 2 := by linear_combination (a+c-b)/2
    have p12 : u 1*u 2=v 1*v 2 := by linear_combination (b+c-a)/2
    have up i : 0<u i := mul_pos (ps i) (pp i); have vp i : 0<v i := mul_pos (pt i) (pq i)
    have z : (u 0)^2=(v 0)^2 := by
      apply mul_right_cancel₀ (mul_pos (up 1) (up 2)).ne'
      calc (u 0)^2*(u 1*u 2) = (u 0*u 1)*(u 0*u 2) := by ring
           _ = (v 0*v 1)*(v 0*v 2) := by rw [p01,p02]
           _ = (v 0)^2*(u 1*u 2) := by rw [p12]; ring
    have zero : u 0=v 0 := by nlinarith only [z,up 0,vp 0]
    rw [zero] at p01 p02
    have eq (i : Fin 3) : u i=v i := by
      fin_cases i; · exact zero
      · exact mul_left_cancel₀ (vp 0).ne' p01
      · exact mul_left_cancel₀ (vp 0).ne' p02
    have st : s=t := funext fun i => by
      have v' := (data i).1; change (if i=i then 1-s i else 0)+s i*p i=
        (if i=i then 1-t i else 0)+t i*q i at v'
      simp only [ite_true] at v'; have h := eq i; dsimp only [u,v] at h; linarith only [v',h]
    refine ⟨st,funext fun i => ?_⟩; have z := eq i; dsimp only [u,v] at z; rw [st] at z
    exact mul_left_cancel₀ (pt i).ne' z
  · rintro ⟨rfl,rfl⟩; exact fun _ => ⟨rfl,rfl⟩

end MathlibExt.Probability
