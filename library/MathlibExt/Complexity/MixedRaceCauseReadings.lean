/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **Sharp number of survivor readings needed to detect a latent cause–time association.**
There are $m\ge2$ latent classes with positive mixing weights and distinct factors $0<z_i<1$.
Class $i$ has survival probability $z_i^k$ through $k$ periods for every $k$. Within class $i$,
a binary final label has probability $a_i$ independent of survival. Report its fraction among
survivors of $k$ periods. Equality
to a fixed value at lags $0$ through $m-1$ means that every class has that same label
probability. For any fixed weights and factors there are also interior label probabilities,
not all one half, giving exactly one half at every lag from $0$ through $m-2$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, fixes a positive finite reference law. The sharp
finite number of readings for testing a hidden association of winner label with survival time is
proved here. -/
theorem mixed_race_cause_readings (n : ℕ) (p z : Fin (n + 2) → ℝ) (pp : ∀ i, 0 < p i)
    (hz : ∀ i, z i ∈ Set.Ioo 0 1) (inj : Function.Injective z) :
    let R := fun (a : Fin (n+2) → ℝ) (k : ℕ) => (∑ i,p i*a i*z i^k)/(∑ i,p i*z i^k)
    (∀ a c,(∀ k<n+2,R a k=c) ↔ ∀ i,a i=c) ∧
      ∃ a,(∀ i,a i∈Set.Ioo (0:ℝ) 1) ∧ (∃ i,a i≠1/2) ∧ ∀ k<n+1,R a k=1/2 := by
  classical
  intro R
  have den k : 0<∑ i,p i*z i^k :=
    sum_pos (fun i _ => mul_pos (pp i) (pow_pos (hz i).1 k)) univ_nonempty
  have eq a c k : R a k=c ↔ (∑ i,(p i*(a i-c))*z i^k)=0 := by
    dsimp only [R]; rw [div_eq_iff (den k).ne',mul_sum,←sub_eq_zero,←sum_sub_distrib]
    simp_rw [show ∀ i,p i*a i*z i^k-c*(p i*z i^k)=p i*(a i-c)*z i^k from fun _ => by ring]
  constructor
  · intro a c; constructor
    · intro h; have v := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero inj
          (v := fun i => p i*(a i-c)) (fun k => (eq a c k).mp (h k k.isLt))
      intro i; exact sub_eq_zero.mp ((mul_eq_zero.mp (congrFun v i)).resolve_left (pp i).ne')
    · intro h k _; apply (eq a c k).mpr; simp [h]
  · let v := fun (i : Fin (n+2)) (k : Fin (n+1)) => z i^k.val
    have dep : ¬LinearIndependent ℝ v := by
      intro e; have h := e.fintype_card_le_finrank; simp at h
    obtain ⟨g,zero,j,ne⟩ := Fintype.not_linearIndependent_iff.mp dep
    let u := fun i => g i/p i; let A := 1+∑ i,|u i|
    have ge i : |u i|<A := by
      have h := single_le_sum (s := univ) (fun k _ => abs_nonneg (u k)) (mem_univ i)
      dsimp only [A]; linarith only [h]
    have pa : 0<A := (abs_nonneg _).trans_lt (ge j)
    let a := fun i => 1/2+u i/(2*A); refine ⟨a,?_,⟨j,?_⟩,?_⟩
    · intro i; obtain ⟨l,h⟩ := abs_lt.mp (ge i); dsimp only [a]; have pd : 0<2*A := by positivity
      have low := (lt_div_iff₀ pd).mpr (by linarith only [l] : -(1/2:ℝ)*(2*A)<u i)
      have hi := (div_lt_iff₀ pd).mpr (by linarith only [h] : u i<(1/2:ℝ)*(2*A))
      constructor <;> linarith only [low,hi]
    · intro e; change 1/2+u j/(2*A)=1/2 at e
      have h : u j/(2*A)=0 := by linarith only [e]
      have h' := (div_eq_zero_iff.mp h).resolve_right (by positivity)
      exact ne ((div_eq_zero_iff.mp h').resolve_right (pp j).ne')
    · intro k hk; apply (eq a (1/2) k).mpr; let K : Fin (n+1) := ⟨k,hk⟩
      have e := congrFun zero K
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at e
      change (∑ i,g i*z i^k)=0 at e
      have term i : p i*(a i-1/2)*z i^k=(g i*z i^k)/(2*A) := by
        dsimp only [a,u]; field_simp [(pp i).ne',pa.ne']; ring
      simp_rw [term,←sum_div,e,zero_div]

end MathlibExt.Probability
