/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Three-address source recovery from adjacent collision counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.4, address collisions and second moments, pp. 64–69. Vadhan discusses address
collisions and second moments. The overlapping two-test observation, the ternary inverse and its
four-address limit are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.AdjacentCollisionTernarySpectrum
open Finset Polynomial

/-- **First two moments of a two-comparison collision counter.** For three iid
addresses, test equality on the first two and on the last two. Either test alone succeeds
with the pair-collision probability; their simultaneous success requires all three to be
equal. Return the mean and variance of the sum of the test indicators.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.4, address collisions and second moments, pp. 64–69. Vadhan discusses address
collisions and variance. This overlapping collision-count readout is defined here. -/
noncomputable def summary {I : Type*} [Fintype I] (p : I → ℝ) :=
  let a := ∑ i,p i^2; let b := ∑ i,p i^3
  (2*a,2*a+2*b-(2*a)^2)

/-- **Mean and variance from the three possible counter values.** For independent
addresses drawn from the same law $p$, the expected first and last comparison indicators
both equal the pair rate and
the probability both fire equals the triple rate. These determine the probabilities at zero,
one, and two. Their ordinary mean and centered second moment give the stated readout.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.4, address collisions and second moments, pp. 64–69. Vadhan uses second moments for
finite observations. This calculation handles the overlap of two adjacent equality tests. -/
theorem moments {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ) (unit : (∑ i, p i) = 1) :
    let E := fun f : I → I → I → ℝ ↦ ∑ i,∑ j,∑ k,p i*p j*p k*f i j k
    let S := fun i j k : I ↦ (if i=j then (1:ℝ) else 0)+(if j=k then 1 else 0)
    let m := E S
    summary p=(m,E (fun i j k ↦ (S i j k-m)^2)) := by
  classical
  intro E S m
  let L := fun i j _k : I ↦ if i=j then (1:ℝ) else 0
  let R := fun _i j k : I ↦ if j=k then (1:ℝ) else 0
  have Lm : E L=∑ i,p i^2 := by
    dsimp only [E,L]; simp only [mul_ite,mul_one,mul_zero,sum_ite_irrel,← mul_sum,unit,
      sum_const_zero,sum_ite_eq,mem_univ,ite_true,pow_two]
  have Rm : E R=∑ i,p i^2 := by
    dsimp [E,R]; simp only [mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]
    simp_rw [mul_assoc,← mul_sum,← sum_mul,unit,one_mul,pow_two]
  have both : E (fun i j k ↦ L i j k*R i j k)=∑ i,p i^3 := by
    dsimp [E,L,R]; simp only [mul_ite,mul_one,mul_zero,
      sum_ite_eq,mem_univ,ite_true]; apply sum_congr rfl; intro i _; ring
  have mass : E (fun _ _ _ ↦ 1)=1 := by dsimp only [E]; simp only [mul_one,← mul_sum,unit]
  have add (f g : I → I → I → ℝ) : E (fun i j k ↦ f i j k+g i j k)=E f+E g := by
    dsimp only [E]; simp only [mul_add,sum_add_distrib]
  have scale c (f : I → I → I → ℝ) : E (fun i j k ↦ c*f i j k)=c*E f := by
    dsimp only [E]; simp only [mul_left_comm _ c,← mul_sum]
  have mean : m=2*(∑ i,p i^2) := by
    change E (fun i j k ↦ L i j k+R i j k)=_; rw [add,Lm,Rm]; ring
  have cell i j k : (S i j k-m)^2=S i j k+2*(L i j k*R i j k)+(-2*m)*S i j k+m^2*1 := by
    dsimp only [S,L,R]; split_ifs <;> ring
  change (_,_)=(m,_); apply Prod.ext
  · exact mean.symm
  · simp only [cell,add,scale,both,mass]
    change _=m+2*(∑ i,p i^3)+(-2*m)*m+m^2*1
    rw [mean]; ring

/-- **Two adjacent tests distinguish ternary address masses up to renaming.**
For two laws each normalized on three buckets, equality of the collision count mean and
variance holds exactly when the unordered masses agree, including ties and zero weights.
A pair of strictly positive four-bucket laws shows this identification need not extend to
larger alphabets. Bucket names cannot be recovered because only equality tests are used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.4, address collisions and second moments, pp. 64–69. Vadhan uses collisions of
addresses and second moments. The three-bucket inverse and explicit four-bucket obstruction are
proved here. -/
theorem identify (p q : Fin 3 → ℝ) (sp : (∑ i, p i) = 1) (sq : (∑ i, q i) = 1) :
    (summary p=summary q ↔ (List.ofFn p).Perm (List.ofFn q)) ∧
      ∃ u v : Fin 4 → ℝ,(∀ i,0 < u i ∧ 0 < v i) ∧ (∑ i,u i)=1 ∧ (∑ i,v i)=1 ∧
        summary u=summary v ∧ ¬(List.ofFn u).Perm (List.ofFn v) := by
  classical
  let poly := fun s : Fin 3 → ℝ ↦ ((List.ofFn s).map (fun x ↦ X-C x)).prod
  have polyEq (A B : Fin 3 → ℝ) (e : poly A=poly B) : (List.ofFn A).Perm (List.ofFn B) := by
    have roots (s : Fin 3 → ℝ) : (poly s).roots=((List.ofFn s : List ℝ) : Multiset ℝ) :=
      roots_multiset_prod_X_sub_C ((List.ofFn s : List ℝ) : Multiset ℝ)
    exact Quotient.exact (show ((List.ofFn A : List ℝ) : Multiset ℝ)=↑(List.ofFn B) by
      rw [← roots,e,roots])
  have list3 (r : Fin 3 → ℝ) : List.ofFn r=[r 0,r 1,r 2] := rfl
  have expand (s : Fin 3 → ℝ) : poly s=X^3-C (s 0+s 1+s 2)*X^2+
      C (s 0*s 1+s 0*s 2+s 1*s 2)*X-C (s 0*s 1*s 2) := by
    dsimp only [poly]; rw [list3]; simp [map_add,map_mul]; ring
  constructor
  · constructor
    · intro obs; have m := congrArg Prod.fst obs; have v := congrArg Prod.snd obs
      simp only [summary,Fin.sum_univ_three] at m v; rw [Fin.sum_univ_three] at sp sq
      let a := fun r : Fin 3 → ℝ ↦ r 0*r 1+r 0*r 2+r 1*r 2
      let b := fun r : Fin 3 → ℝ ↦ r 0*r 1*r 2
      have e1 : p 0+p 1+p 2=q 0+q 1+q 2 := sp.trans sq.symm
      have e2 : a p=a q := by dsimp [a]; linear_combination (p 0+p 1+p 2+q 0+q 1+q 2)*e1/2-m/4
      have cubes : p 0^3+p 1^3+p 2^3=q 0^3+q 1^3+q 2^3 := by rw [m] at v; linarith only [v]
      have third (r : Fin 3 → ℝ) (h : r 0+r 1+r 2=1) : 3*b r=r 0^3+r 1^3+r 2^3-1+3*a r := by
        dsimp [a,b]
        linear_combination -( (r 0+r 1+r 2)^2+(r 0+r 1+r 2)+1-3*(r 0*r 1+r 0*r 2+r 1*r 2))*h
      have e3 : b p=b q := by linarith only [third p sp,third q sq,cubes,e2]
      apply polyEq; dsimp only [a] at e2; dsimp only [b] at e3; rw [expand,expand,e1,e2,e3]
    · intro perm; have M (k : ℕ) : (∑ i,p i^k)=∑ i,q i^k := by
        have z := (perm.map (fun x ↦ x^k)).sum_eq
        simpa [list3,Fin.sum_univ_three,add_assoc] using z
      dsimp [summary]; rw [M,M]
  · let u : Fin 4 → ℝ := ![1/4+5/40,1/4-5/40,1/4,1/4]
    let v : Fin 4 → ℝ := ![1/4+3/40,1/4-3/40,1/4+4/40,1/4-4/40]
    refine ⟨u,v,?_,?_,?_,?_,?_⟩
    · intro i; fin_cases i <;> norm_num [u,v]
    · norm_num [u,Fin.sum_univ_four]
    · norm_num [v,Fin.sum_univ_four]
    · norm_num [u,v,summary,Fin.sum_univ_four]
    · intro perm; have h := perm.mem_iff.mp (List.mem_ofFn.mpr (show ∃ i,u i=u 0 from ⟨0,rfl⟩))
      obtain ⟨i,eq⟩ := List.mem_ofFn.mp h; fin_cases i <;> norm_num [u,v] at eq

end MathlibExt.Combinatorics.AdjacentCollisionTernarySpectrum
