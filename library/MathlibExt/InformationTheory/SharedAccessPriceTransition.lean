/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **A shared access lottery beats every fixed transmission rate below a load-price cutoff.**
A slot has either one or three active users. After one common random rate is drawn from a finite
lottery with nonnegative weights summing to one, users transmit independently at that rate; only
a single transmission succeeds. Value the light-load throughput at three times a positive price
$c$ and the heavy-load throughput at one, and divide both payoffs by three. Maximize the smaller
of the two expected payoffs over all shared lotteries on the closed unit interval. For $c<1/4$
the optimum needs both a half-rate and a full-rate slot and no other positive-weight rate; the
mean transmission rate must be $1/(1+4c)$. Both the heavy-load payoff and the priced light-load
payoff bind; the best value is $c/(1+4c)$. From $1/4$ to $4/9$ a fixed rate $1-\sqrt c$
suffices, with value $c(1-\sqrt c)$. Above $4/9$ a fixed rate of one third attains $4/27$. Both
transition values are included in the middle regime.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.24, p. 179, uses conditionally independent Bernoulli draws.
Proved here: the robust access guarantee and the forced randomization below its price threshold.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem shared_access_price_transition (c : ℝ) (cp : 0 < c) :
    let f:=fun x : ℝ => x*(1-x)^2
    let V:=if c<1/4 then c/(1+4*c) else if c≤4/9 then c*(1-Real.sqrt c) else 4/27
    let legal:=fun (n : ℕ) (p w : Fin n → ℝ) =>
      (∀ i,p i∈Icc (0:ℝ) 1 ∧ 0≤w i) ∧ ∑ i,w i=1
    let pay:=fun (n : ℕ) (p w : Fin n → ℝ) => min (c*∑ i,w i*p i) (∑ i,w i*f (p i))
    IsGreatest {v | ∃ n p w,legal n p w ∧ pay n p w=v} V ∧
      (c<1/4 → ∀ n p w,legal n p w → pay n p w=V →
        (∑ i,w i*p i)=1/(1+4*c) ∧ ∀ i,0<w i → p i=1/2 ∨ p i=1) := by
  intro f V legal pay
  have small x (hi : x≤1) : 4*f x≤1-x := by
    dsimp only [f]; nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (sq_nonneg (2*x-1))]
  have peak x (hi : x≤1) : f x≤4/27 := by
    dsimp only [f]
    nlinarith only [mul_nonneg (by linarith only [hi] : 0≤4-3*x) (sq_nonneg (3*x-1))]
  have avg {n} (p w : Fin n → ℝ) (h : legal n p w) (a b : ℝ)
      (cap : ∀ i,f (p i)≤a+b*p i) : (∑ i,w i*f (p i))≤a+b*∑ i,w i*p i := by
    calc _ ≤ ∑ i,w i*(a+b*p i) := Finset.sum_le_sum fun i _ =>
           mul_le_mul_of_nonneg_left (cap i) (h.1 i).2
         _ = _ := by simp_rw [mul_add,show ∀ u v : ℝ,u*(b*v)=b*(u*v) by intros; ring]
                     rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,h.2,one_mul]
  have mixbound {n} (p w : Fin n → ℝ) (h : legal n p w) := avg p w h (1/4) (-1/4)
    (fun i => by linarith only [small _ (h.1 i).1.2])
  have pos : 0<1+4*c := by positivity
  have deg x (hx : x∈Icc (0:ℝ) 1) : ∃ n p w,legal n p w ∧ pay n p w=min (c*x) (f x) := by
    refine ⟨1,fun _ => x,fun _ => 1,⟨fun _ => ⟨hx,by norm_num⟩,by simp⟩,?_⟩; simp [pay]
  by_cases cheap : c<1/4
  · have calcV : V*(1+4*c)=c := by
      dsimp only [V]; simp only [ite_true,cheap,div_mul_cancel₀ _ pos.ne']
    have cert {n} (p w : Fin n → ℝ) (h : legal n p w) (v : ℝ) (z : v≤pay n p w) :
        v≤V ∧ (v=V → (∑ i,w i*p i)=1/(1+4*c) ∧ ∀ i,0<w i → p i=1/2 ∨ p i=1) := by
      obtain ⟨l,r⟩:=le_min_iff.mp z; have m:=mixbound p w h
      have win : v≤V := by
        apply le_of_mul_le_mul_right _ pos
        nlinarith only [calcV,l,mul_le_mul_of_nonneg_left r cp.le,
          mul_le_mul_of_nonneg_left m cp.le]
      refine ⟨win,?_⟩; rintro rfl
      have binding : c*(∑ i,w i*p i)=V := by
        nlinarith only [calcV,l,mul_le_mul_of_nonneg_left r cp.le,mul_le_mul_of_nonneg_left m cp.le]
      have lin : (∑ i,w i*p i)*(1+4*c)=1 := by
        apply mul_left_cancel₀ cp.ne'; linear_combination (1+4*c)*binding+calcV
      refine ⟨(eq_div_iff pos.ne').mpr lin,?_⟩
      have exact' : ∑ i,w i*((1-p i)-4*f (p i))=0 := by
        simp_rw [mul_sub,mul_one,show ∀ a b : ℝ,a*(4*b)=4*(a*b) by intros; ring]
        rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,h.2]
        nlinarith only [m,lin,r,binding]
      intro i hp; have zero:= (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
          mul_nonneg (h.1 j).2 (sub_nonneg.mpr (small _ (h.1 j).1.2)))).mp exact' i
            (Finset.mem_univ i)
      have eq:= (mul_eq_zero.mp zero).resolve_left hp.ne'; have fac : (1-p i)*(2*p i-1)^2=0 := by
        dsimp only [f] at eq; linear_combination eq
      rcases mul_eq_zero.mp fac with a|a; · right; linarith
      left; have := sq_eq_zero_iff.mp a; linarith
    constructor
    · constructor
      · let u:=8*c/(1+4*c); have up : 0≤u := by dsimp [u]; positivity
        have um : u≤1 := by apply (div_le_one pos).mpr; linarith
        refine ⟨2,![1/2,1],![u,1-u],⟨fun i => by fin_cases i <;> norm_num <;> linarith,
          by simp [Fin.sum_univ_two]⟩,?_⟩
        change min _ _ = _; dsimp only [V]; simp only [cheap,ite_true]
        simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,f]
        rw [show c*(u*(1/2)+(1-u)*1)=c/(1+4*c) by dsimp only [u]; field_simp; ring,
          show u*((1/2)*(1-1/2)^2)+(1-u)*(1*(1-1)^2)=c/(1+4*c) by dsimp only [u]; ring,min_self]
      · rintro v ⟨n,p,w,h,rfl⟩; exact (cert p w h _ le_rfl).1
    · intro _ n p w h eq; exact (cert p w h _ le_rfl).2 eq
  · have s:=Real.sqrt_nonneg c; have sq:=Real.sq_sqrt cp.le
    have non : (1/4:ℝ)≤c := not_lt.mp cheap
    constructor
    · by_cases mid : c≤4/9
      · let t:=1-Real.sqrt c; have box : 1/3≤t ∧ t≤1/2 := by
          dsimp only [t]; constructor <;> by_contra! e <;> nlinarith [sq_nonneg (Real.sqrt c-1/2),
            mul_self_le_mul_self s (by linarith : Real.sqrt c≤Real.sqrt c)]
        have tc : f t=c*t := by
          dsimp only [t,f]; nlinarith only [sq,congrArg (fun z=>Real.sqrt c*z) sq]
        have val : V=c*t := by simp only [V,cheap,mid,ite_false,ite_true,t]
        constructor
        · have z:=deg t ⟨by linarith [box.1],by linarith [box.2]⟩; rwa [tc,min_self,←val] at z
        · rintro v ⟨n,p,w,h,rfl⟩; let d:=(1-t)*(1-3*t)
          have neg : d≤0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith [box.2]) (by linarith [box.1])
          have bound:=avg p w h (f t-d*t) d (fun i => by
            dsimp only [f,d]; nlinarith only [mul_nonneg (sq_nonneg (p i-t))
              (show 0≤2-2*t-p i by linarith only [box.2,(h.1 i).1.2])])
          dsimp only [pay]; rw [val]; by_cases l : (∑ i,w i*p i)≤t
          · exact (min_le_left ..).trans (mul_le_mul_of_nonneg_left l cp.le)
          · apply (min_le_right ..).trans; rw [←tc]
            have z:=mul_nonpos_of_nonpos_of_nonneg neg (sub_nonneg.mpr (not_le.mp l).le)
            linarith only [bound,show d*((∑ i,w i*p i)-t)=d*(∑ i,w i*p i)-d*t by ring,z]
      · have val : V=4/27 := by simp only [V,cheap,mid,ite_false]
        constructor
        · have de:=deg (1/3) (by constructor <;> norm_num); rw [val]
          have peak3 : f (1/3)=4/27 := by norm_num [f]
          rwa [peak3,min_eq_right (by linarith only [not_le.mp mid])] at de
        · rintro v ⟨n,p,w,h,rfl⟩; rw [val]; apply (min_le_right ..).trans
          simpa using avg p w h (4/27) 0 (fun i => by simpa using peak _ (h.1 i).1.2)
    · intro low; exact (cheap low).elim

end InformationTheory
