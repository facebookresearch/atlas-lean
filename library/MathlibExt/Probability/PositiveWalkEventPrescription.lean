/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovMixing
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-!
# A fixed event trace inside strictly contracting mixing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, pp. 36–37; §6.1.1, Definition 6.2, p. 169. Vadhan describes random walks and statistical
distance. The finite symmetric kernel and the prescribed transient event deviations are
constructed here.
-/

@[expose] public section
namespace MathlibExt.Probability.PositiveWalkEventPrescription
open Finset Polynomial

/-- **Total variation of a finite law from a constant reference mass.**
Sum the absolute differences between individual masses and the supplied
constant, then divide by two. For $n\ge1$ the uniform mass per state on a roster of
$2n$ states is $c=1/(2n)$, equal to $1/2$ only when $n=1$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, pp. 36–37; §6.1.1, Definition 6.2, p. 169. Vadhan measures statistical difference between
laws. This specialization compares successive walk laws with uniform mass at each state. -/
noncomputable def dist {I : Type*} [Fintype I] (p : I → ℝ) (c : ℝ) :=
  MarkovMixing.tvDist p (fun _ => c)

/-- **One event realizes a prescribed signed trace even under strict mixing.**
For $n>0$ specify $n$ distinct nonnegative integer times and any real target at
each, with some target nonzero. On $n$ named pairs of states there is a
strictly positive symmetric stochastic kernel and a sequence of strictly
positive normalized laws following it. The uniform law is stationary. At
each chosen time the probability of the true-bit event has signed difference from one
half equal to one common positive scale times its target. The total variation from
uniform decreases strictly at every step, not just at the specified times.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, pp. 36–37; §6.1.1, Definition 6.2, p. 169. Vadhan treats walks and statistical distance.
The event, kernel and initial perturbation here realize arbitrary signed observations at finitely
many times. -/
theorem prescribe (n : ℕ) (hn : 0 < n) (time : Fin n → ℕ) (inj : Function.Injective time)
    (target : Fin n → ℝ) (active : ∃ i, target i ≠ 0) :
    let c := 1/(2*(n:ℝ)); let J := Fin n × Bool
    ∃ K : J → J → ℝ,(∀ i j,0<K i j ∧ K i j=K j i) ∧ (∀ i,(∑ j,K i j)=1) ∧
      (∀ j,(∑ i,c*K i j)=c) ∧ ∃ e>0,∃ P : ℕ → J → ℝ,
      (∀ k,(∀ i,0<P k i) ∧ (∑ i,P k i)=1 ∧ ∀ j,(∑ i,P k i*K i j)=P (k+1) j) ∧
      (∀ j,(∑ i : Fin n,P (time j) (i,true))=1/2+e*target j) ∧
      ∀ k,dist (P (k+1)) c<dist (P k) c := by
  classical
  intro c J; dsimp only [J]; have pn : (0:ℝ)<n := by exact_mod_cast hn
  have pc : 0<c := by dsimp [c]; positivity
  have unit : (n:ℝ)*(2*c)=1 := by dsimp [c]; field_simp [pn.ne']
  let b := 1/(2*((n:ℝ)+1)); have pb : 0<b := by dsimp [b]; positivity
  have lb : b<1 := by dsimp [b]; apply (div_lt_one (by positivity)).mpr; linarith
  have small : b<2*c := by dsimp [b,c]; field_simp [pn.ne']; exact_mod_cast (by omega : n<2*(n+1))
  let rate := fun i : Fin n ↦ b^(i.val+1)
  have pos i : 0<rate i := pow_pos pb _
  have le i : rate i≤b := by
    dsimp [rate]
    rw [pow_succ]
    exact mul_le_of_le_one_left pb.le (pow_le_one₀ pb.le lb.le)
  let v := fun i ↦ b^(time i); have pv i : 0<v i := pow_pos pb _
  have distinct : Function.Injective v := fun i j eq ↦ inj ((pow_right_injective₀ pb (ne_of_lt
      lb)) eq)
  let F := (Lagrange.interpolate univ v) (fun j ↦ target j/v j)
  have node j : F.eval (v j)=target j/v j := Lagrange.eval_interpolate_at_node _ distinct.injOn
      (mem_univ _)
  have live : F≠0 := by
    obtain ⟨j,j0⟩ := active
    intro z
    have w := node j
    rw [z,eval_zero] at w
    exact (div_ne_zero j0 (pv j).ne') w.symm
  have deg := Lagrange.degree_interpolate_lt (s:=univ) (fun j ↦ target j/v j) distinct.injOn
  have degree : F.natDegree<n := (natDegree_lt_iff_degree_lt live).mpr (by
    simpa only [F,Finset.card_univ,Fintype.card_fin] using deg)
  let a := fun i : Fin n ↦ F.coeff i.val
  have evaluate j : (∑ i, a i*(rate i)^(time j))=target j := by
    have z := node j; rw [eval_eq_sum_range' degree,←Fin.sum_univ_eq_sum_range] at z
    have r i : rate i^(time j)=v j*(v j)^i.val := by
      dsimp [rate,v]
      rw [←pow_mul,←pow_mul,show (i.val+1)*time j=time j+time j*i.val by ring,pow_add]
    simp only [r]
    calc
      _ = v j*(∑ i,a i*(v j)^i.val) := by rw [mul_sum]; apply sum_congr rfl; intro i _; ring
      _ = target j := by
        rw [show (∑ i,a i*(v j)^i.val)=target j/v j from z]; field_simp [(pv j).ne']
  have nonzero : ∃ i,a i≠0 := by
    by_contra! none
    obtain ⟨j,nz⟩ := active
    have e := evaluate j
    simp [none,nz.symm] at e
  let sig := fun u : Bool ↦ if u then (1:ℝ) else -1
  let K := fun (i j : Fin n × Bool) ↦ c+if i.1=j.1 then rate j.1*sig i.2*sig j.2/2 else 0
  have symm (i j) : K i j=K j i := by
    rcases i with ⟨i,s⟩; rcases j with ⟨j,t⟩; by_cases z : i=j
    · subst j; dsimp [K]; simp only [ite_true]; ring
    · simp [K,z,Ne.symm z]
  have row (i : Fin n × Bool) : (∑ j,K i j)=1 := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ _ : Fin n,2*c := by
        apply sum_congr rfl; intro j _; by_cases eq : i.1=j <;> simp [K,sig,eq]; ring
      _ = 1 := by simpa using unit
  let e := c/(1+∑ i,|a i|); have sn : 0≤∑ i,|a i| := sum_nonneg fun _ _ ↦ abs_nonneg _
  have pe : 0<e := div_pos pc (by linarith)
  let amp := fun k i ↦ e*a i*rate i^k
  let P := fun k (s : Fin n × Bool) ↦ c+amp k s.1*sig s.2
  have mass k : (∑ i,P k i)=1 := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ _ : Fin n,2*c := by apply sum_congr rfl; intro i _; simp [P,sig]; ring
      _ = 1 := by simpa using unit
  refine ⟨K,?_,row,?_,e,pe,P,?_,?_,?_⟩
  · intro i j; refine ⟨?_,symm i j⟩; have h := (le j.1).trans_lt small; have p := pos j.1
    rcases i with ⟨i,s⟩
    rcases j with ⟨j,t⟩
    by_cases eq : i=j <;> cases s <;> cases t <;> simp [K,sig,eq] at * <;> linarith
  · intro j; rw [←mul_sum]; simp only [fun i => symm i j,row,mul_one]
  · intro k; refine ⟨?_,mass k,?_⟩
    · intro i
      have h := single_le_sum (s:=(univ:Finset (Fin n))) (f:=fun j ↦ |a j|) (fun j _ ↦
          abs_nonneg _) (mem_univ i.1)
      have eq : e*(1+∑ j,|a j|)=c := div_mul_cancel₀ _ (by linarith)
      have up : |amp k i.1|<c := by
        dsimp [amp]; rw [abs_mul,abs_mul,abs_of_pos pe,abs_of_pos (pow_pos (pos _) _)]
        apply lt_of_le_of_lt (mul_le_of_le_one_right (mul_nonneg pe.le (abs_nonneg _))
            (pow_le_one₀ (pos _).le ((le _).trans lb.le)))
        nlinarith only [eq,pe,mul_le_mul_of_nonneg_left h pe.le]
      rcases i with ⟨i,s⟩
      cases s <;> simp [P,sig] at * <;> linarith only [le_abs_self (amp k i),neg_le_abs (amp k
          i),up]
    · rintro ⟨j,t⟩; change (∑ i,P k i*(c+if i.1=j then rate j*sig i.2*sig t/2 else 0))=_
      simp only [mul_add,sum_add_distrib,←sum_mul,mass,one_mul]; congr 1
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool,mul_ite,mul_zero,←ite_add_zero,sum_ite_eq',mem_univ,ite_true]
      dsimp [P,sig,amp]; rw [pow_succ]; cases t <;> norm_num <;> ring
  · intro j; simp only [P,sig,ite_true,mul_one,sum_add_distrib,amp,mul_assoc,←mul_sum,evaluate]
    simp; linarith only [unit]
  · intro k; have d (h : ℕ) : dist (P h) c=∑ i,e*|a i| * rate i^h := by
      unfold dist
      rw [MarkovMixing.tvDist_eq_sum_abs_sub_div_two, Fintype.sum_prod_type]
      have rwrow (i : Fin n) : (∑ b,|P h (i,b)-c|)=2*(e*|a i| * rate i^h) := by
        simp [P,amp,sig,abs_mul,abs_of_pos pe,abs_of_pos (pow_pos (pos i) h)]; ring
      simp only [rwrow,←mul_sum]; ring
    rw [d,d]; obtain ⟨i,ai⟩ := nonzero; apply sum_lt_sum
    · intro j _
      rw [pow_succ,←mul_assoc]
      apply mul_le_of_le_one_right (by positivity) ((le j).trans lb.le)
    · refine ⟨i,mem_univ _,?_⟩
      rw [pow_succ,←mul_assoc]
      exact mul_lt_of_lt_one_right (mul_pos (mul_pos pe (abs_pos.mpr ai)) (pow_pos (pos i) _))
          ((le i).trans_lt lb)

end MathlibExt.Probability.PositiveWalkEventPrescription
