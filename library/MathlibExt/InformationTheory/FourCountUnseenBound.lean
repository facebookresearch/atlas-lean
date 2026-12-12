/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Finset Real

/-- **A four-count lower bound for unseen Poisson species.**
Consider finitely many species, all of strictly positive Poisson rate. Let $F_j$ be the
expected number of species observed exactly $j$ times and put
$m_j=j!F_j$. The first four positive-count moments give an explicit lower bound for
$m_0$. When the two-by-two moment determinant is positive, its improvement over the
one-term bound $m_1^2/m_2$ is explicit and strictly positive. Its remaining error is a
weighted squared quadratic residual in the species rates. In particular it is exact
when every rate lies in a given pair of positive numbers and the determinant is nonzero.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.12, p. 177 (Poisson mass function).
Proved here: the four-count correction, remaining error and two-rate exactness.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem four_count_unseen_bound {I : Type*} [Fintype I] (r : I → ℝ) (hr : ∀ i, 0 < r i) :
    let E := fun (f : I → ℝ) => ∑ i,exp (-r i)*f i
    let m := fun j : ℕ => E fun i => (r i)^j
    let D := m 2*m 4-(m 3)^2
    let A := (m 1*m 4-m 2*m 3)/D
    let B := ((m 2)^2-m 1*m 3)/D
    let L := A*m 1+B*m 2
    0<D → m 0-L=E (fun i => (1-A*r i-B*(r i)^2)^2) ∧ L≤m 0 ∧ m 1^2/m 2<L ∧
      L-m 1^2/m 2=((m 2)^2-m 1*m 3)^2/(m 2*D) ∧
      (∀ x y : ℝ,0<x → 0<y → (∀ i,r i=x ∨ r i=y) → L=m 0) := by
  intro E m D A B L det
  have e₂ : 0≤m 2 := sum_nonneg fun i _ => mul_nonneg (exp_pos _).le (sq_nonneg _)
  have p₂ : 0<m 2 := lt_of_le_of_ne e₂ fun h => by
    dsimp only [D] at det; rw [←h,zero_mul] at det; nlinarith only [det,sq_nonneg (m 3)]
  have norm₁ : A*m 2+B*m 3=m 1 := by dsimp only [A,B]; field_simp [det.ne']; dsimp only [D]; ring
  have norm₂ : A*m 3+B*m 4=m 2 := by dsimp only [A,B]; field_simp [det.ne']; dsimp only [D]; ring
  let F := fun (a b : ℝ) => E fun i => (1-a*r i-b*(r i)^2)^2
  have quad a b : F a b=m 0-2*a*m 1-2*b*m 2+a^2*m 2+2*a*b*m 3+b^2*m 4 := by
    have pt i : exp (-r i)*(1-a*r i-b*(r i)^2)^2=exp (-r i)*(r i)^0-
        2*a*(exp (-r i)*(r i)^1)-2*b*(exp (-r i)*(r i)^2)+a^2*(exp (-r i)*(r i)^2)+
        2*a*b*(exp (-r i)*(r i)^3)+b^2*(exp (-r i)*(r i)^4) := by ring
    dsimp only [F,E,m]; simp_rw [pt,sum_add_distrib,sum_sub_distrib,←mul_sum]
  have eq : m 0-L=F A B := by rw [quad]; dsimp only [L]; linear_combination -A*norm₁-B*norm₂
  have nn a b : 0≤F a b := sum_nonneg fun i _ => mul_nonneg (exp_pos _).le (sq_nonneg _)
  have lower a b : F A B≤F a b := by
    have pos : 0≤E (fun i => ((a-A)*r i+(b-B)*(r i)^2)^2) :=
      sum_nonneg fun i _ => mul_nonneg (exp_pos _).le (sq_nonneg _)
    have pt i : exp (-r i)*((a-A)*r i+(b-B)*(r i)^2)^2=
        (a-A)^2*(exp (-r i)*(r i)^2)+2*(a-A)*(b-B)*(exp (-r i)*(r i)^3)+
          (b-B)^2*(exp (-r i)*(r i)^4) := by ring
    dsimp only [E] at pos; simp_rw [pt,sum_add_distrib,←mul_sum] at pos
    change 0≤(a-A)^2*m 2+2*(a-A)*(b-B)*m 3+(b-B)^2*m 4 at pos
    rw [quad,quad]; nlinarith only [pos,congrArg (fun x : ℝ => (2*a-2*A)*x) norm₁,
      congrArg (fun x : ℝ => (2*b-2*B)*x) norm₂]
  have gain : L-m 1^2/m 2=((m 2)^2-m 1*m 3)^2/(m 2*D) := by
    dsimp only [L,A,B]; field_simp [det.ne',p₂.ne']; dsimp only [D]; ring
  have some : (univ : Finset I).Nonempty := by
    by_contra no; have e := not_nonempty_iff_eq_empty.mp no
    dsimp only [m,E] at p₂; rw [e,sum_empty] at p₂; exact (lt_irrefl _ p₂)
  have p₁ : 0<m 1 := sum_pos (fun i _ => mul_pos (exp_pos _) (pow_pos (hr i) _)) some
  have distinct : (m 2)^2-m 1*m 3≠0 := by
    intro bad; let t := m 2/m 1
    have pt i : exp (-r i)*r i*(r i-t)^2=exp (-r i)*(r i)^3-
        2*t*(exp (-r i)*(r i)^2)+t^2*(exp (-r i)*(r i)^1) := by ring
    have z : (∑ i,exp (-r i)*r i*(r i-t)^2)=0 := by
      simp_rw [pt,sum_add_distrib,sum_sub_distrib,←mul_sum]; change m 3-2*t*m 2+t^2*m 1=0
      dsimp only [t]; field_simp [p₁.ne']; linarith only [bad]
    have nn i := mul_nonneg (mul_pos (exp_pos (-r i)) (hr i)).le (sq_nonneg (r i-t))
    have flat i : r i=t := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp z i (mem_univ _))).resolve_left
        (mul_pos (exp_pos _) (hr i)).ne'))
    have fixed j : m j=(∑ i,exp (-r i))*t^j := by
      dsimp only [m,E]; rw [Finset.sum_mul]; exact sum_congr rfl fun i _ => by rw [flat i]
    dsimp only [D] at det; rw [fixed,fixed,fixed] at det; ring_nf at det; exact (lt_irrefl _ det)
  have strict := div_pos (sq_pos_of_ne_zero distinct) (mul_pos p₂ det)
  refine ⟨eq,sub_nonneg.mp (eq ▸ nn A B),sub_pos.mp (gain ▸ strict),gain,?_⟩
  · intro x y hx hy pair
    have z : F (1/x+1/y) (-1/(x*y))=0 := by
      dsimp only [F,E]; apply sum_eq_zero; intro i _; rcases pair i with e|e <;> rw [e] <;>
        field_simp [hx.ne',hy.ne'] <;> ring
    have l := lower (1/x+1/y) (-1/(x*y)); rw [z] at l; linarith only [eq,l,nn A B]

end InformationTheory
