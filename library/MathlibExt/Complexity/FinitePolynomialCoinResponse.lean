/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private lemma countMoment (N r : ℕ) (hr : r ≤ N) (x : ℝ) :
    (∑ j∈range (N+1),x^j*(1-x)^(N-j)*(N.choose j:ℝ)*
      ((j.choose r:ℝ)/(N.choose r:ℝ)))=x^r := by
  let d := N-r
  have size : N+1=r+(d+1) := by dsimp [d]; omega
  rw [size,sum_range_add]; have low : (∑ j∈range r,x^j*(1-x)^(N-j)*(N.choose j:ℝ)*
      ((j.choose r:ℝ)/(N.choose r:ℝ)))=0 := by
    apply sum_eq_zero; intro j h; simp [Nat.choose_eq_zero_of_lt (mem_range.mp h)]
  rw [low,zero_add]; have den : (N.choose r:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos hr).ne'
  have each j : x^(r+j)*(1-x)^(N-(r+j))*(N.choose (r+j):ℝ)*(( (r+j).choose r:ℝ)/(N.choose r:ℝ))=
      x^r*(x^j*(1-x)^(d-j)*(d.choose j:ℝ)) := by
    have id : (N.choose (r+j):ℝ)*((r+j).choose r:ℝ)=(N.choose r:ℝ)*(d.choose j:ℝ) := by
      exact_mod_cast (by simpa [d] using (Nat.choose_mul (n := N) (Nat.le_add_right r j)))
    rw [pow_add,show N-(r+j)=d-j by dsimp [d]; omega]; field_simp [den]
    linear_combination x^r*x^j*(1-x)^(d-j)*id
  simp_rw [each,←mul_sum,←add_pow]; simp

private lemma sampleGrid (N j r : ℕ) (pN : 0 < N) (hj : j ≤ N) (hr : r ≤ N) :
    |(j.choose r:ℝ)/(N.choose r:ℝ)-((j:ℝ)/N)^r|≤2*(r:ℝ)^2/N := by
  let F := fun (k m : ℕ) => (k.descFactorial m:ℝ)/(N:ℝ)^m
  have pn : (0:ℝ)<N := by exact_mod_cast pN
  have approx (k : ℕ) (hk : k≤N) (m : ℕ) :
      0≤((k:ℝ)/N)^m-F k m ∧ ((k:ℝ)/N)^m-F k m≤(m:ℝ)^2/N := by
    let x := (k:ℝ)/N
    have nx : 0≤x := by dsimp [x]; positivity
    have ox : x≤1 := (div_le_one pn).mpr (by exact_mod_cast hk)
    induction m with
    | zero => simp [F]
    | succ m ih =>
      let u := ((k-m:ℕ):ℝ)/N; have nu : 0≤u := by dsimp [u]; positivity
      have ux : u≤x := div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le k m) pn.le
      have delta : x-u≤(m:ℝ)/N := by
        dsimp only [x,u]; rw [←sub_div]; apply div_le_div_of_nonneg_right _ pn.le
        exact_mod_cast (show (k:ℤ)-((k-m:ℕ):ℤ)≤(m:ℤ) by omega)
      have step : F k (m+1)=u*F k m := by
        simp only [F,u,Nat.descFactorial_succ,Nat.cast_mul,pow_succ]; ring
      have nn : 0≤F k m := by dsimp [F]; positivity
      have gap : x^(m+1)-F k (m+1)=x*(x^m-F k m)+(x-u)*F k m := by rw [step,pow_succ]; ring
      change 0≤x^(m+1)-F k (m+1) ∧ x^(m+1)-F k (m+1)≤_
      rw [gap,Nat.cast_succ]; constructor
      · exact add_nonneg (mul_nonneg nx ih.1) (mul_nonneg (sub_nonneg.mpr ux) nn)
      · have b := mul_le_mul ox ih.2 ih.1 zero_le_one
        change x*(x^m-F k m)≤1*((m:ℝ)^2/N) at b
        have e := mul_le_mul delta
          (show F k m≤1 from (sub_nonneg.mp ih.1).trans (pow_le_one₀ nx ox)) nn (by positivity)
        apply (add_le_add b e).trans; simp only [one_mul,mul_one,←add_div]
        apply div_le_div_of_nonneg_right _ pn.le; nlinarith only [Nat.cast_nonneg (α := ℝ) m]
  let C := (j.choose r:ℝ)/(N.choose r:ℝ)
  have cn : 0≤C := by dsimp only [C]; positivity
  have den : 0<(N.choose r:ℝ) := by exact_mod_cast Nat.choose_pos hr
  have co : C≤1 := (div_le_one den).mpr (by exact_mod_cast Nat.choose_le_choose r hj)
  have eq : C*F N r=F j r := by
    dsimp only [C,F]
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose]
    push_cast; field_simp [den.ne',pn.ne']
  have h := approx j hj r; have top := approx N le_rfl r
  rw [div_self pn.ne',one_pow] at top
  have corr : 0≤C-F j r ∧ C-F j r≤(r:ℝ)^2/N := by
    rw [←eq]; constructor
    · nlinarith only [mul_nonneg cn top.1]
    · nlinarith only [mul_le_mul co top.2 top.1 zero_le_one]
  change |C-((j:ℝ)/N)^r|≤_; rw [mul_div_assoc]
  exact abs_le.mpr ⟨by linarith only [corr.1,h.2,div_nonneg (sq_nonneg (r:ℝ)) pn.le],
    by linarith only [corr.2,h.1,div_nonneg (sq_nonneg (r:ℝ)) pn.le]⟩

/-- **Every strictly interior polynomial bias response is exactly attainable at finite horizons.**
Let $f(x)=\sum_{r=0}^d c_rx^r$ take values strictly between zero and one on $[0,1]$.
For all sufficiently large fixed toss counts $N$, choose an interior acceptance probability
for each head count $j$. The binomially averaged acceptance is exactly $f(x)$, including at
both endpoints. The count probabilities differ from $f(j/N)$ by at most
$2\sum_r |c_r|r^2/N$. No variable stopping time or bound on the signs of $c_r$ is required.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, uses the Hamming count layers. The finite
randomized realization of polynomial response curves is proved here. -/
theorem finite_polynomial_coin_response (d : ℕ) (c : ℕ → ℝ) :
    let f := fun x : ℝ => ∑ r∈range (d+1),c r*x^r
    (∀ x∈Set.Icc (0:ℝ) 1,f x∈Set.Ioo (0:ℝ) 1) →
    ∃ n₀,∀ N≥n₀,∃ a : ℕ → ℝ,(∀ j≤N,a j∈Set.Ioo (0:ℝ) 1 ∧
      |a j-f ((j:ℝ)/N)|≤(2*∑ r∈range (d+1),|c r| *(r:ℝ)^2)/N) ∧
      ∀ x : ℝ,(∑ j∈range (N+1),x^j*(1-x)^(N-j)*(N.choose j:ℝ)*a j)=f x := by
  intro f interior; let g := fun x => min (f x) (1-f x)
  have cg : Continuous g := by dsimp only [g,f]; fun_prop
  obtain ⟨m,mem,low⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (zero_le_one' ℝ)) cg.continuousOn
  have pm : 0<g m := lt_min (interior m mem).1 (sub_pos.mpr (interior m mem).2)
  let C := 2*∑ r∈range (d+1),|c r| *(r:ℝ)^2
  obtain ⟨k,hk⟩ := exists_nat_gt (C/g m); refine ⟨max (d+1) k,?_⟩; intro N hN
  have pN : 0<N := by omega
  have pn : (0:ℝ)<N := by exact_mod_cast pN
  have bound : C/(N:ℝ)<g m := (div_lt_iff₀ pn).mpr (by
    have le : (k:ℝ)≤N := by exact_mod_cast (show k≤N by omega)
    have eq := (div_lt_iff₀ pm).mp (hk.trans_le le); linarith only [eq])
  let a := fun j : ℕ => ∑ r∈range (d+1),c r*((j.choose r:ℝ)/(N.choose r:ℝ))
  refine ⟨a,?_,?_⟩
  · intro j hj; have err : |a j-f ((j:ℝ)/N)|≤C/N := by
      dsimp only [a,f]; rw [←sum_sub_distrib]; simp_rw [←mul_sub]
      apply (abs_sum_le_sum_abs ..).trans
      calc _ ≤ ∑ r∈range (d+1),|c r| *(2*(r:ℝ)^2/N) := sum_le_sum fun r hr => by
             rw [abs_mul]; exact mul_le_mul_of_nonneg_left
               (sampleGrid N j r pN hj (by have := mem_range.mp hr; omega)) (abs_nonneg _)
           _ = C/N := by dsimp only [C]; rw [mul_sum,sum_div]; apply sum_congr rfl; intro r _; ring
    have jj : (j:ℝ)/N∈Set.Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one pn).mpr (by exact_mod_cast hj)⟩
    have e := low jj; change g m≤min _ _ at e; obtain ⟨l,u⟩ := le_min_iff.mp e
    refine ⟨⟨by linarith only [l,(abs_le.mp err).1,bound],
      by linarith only [u,(abs_le.mp err).2,bound]⟩,err⟩
  · intro x; dsimp only [a,f]; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro r hr
    have h := countMoment N r (by have := mem_range.mp hr; omega) x
    calc _ = c r*(∑ j∈range (N+1),x^j*(1-x)^(N-j)*(N.choose j:ℝ)*
        ((j.choose r:ℝ)/(N.choose r:ℝ))) := by
           rw [mul_sum]; apply sum_congr rfl; intro j _; ring
         _ = _ := by rw [h]

end MathlibExt.Probability
