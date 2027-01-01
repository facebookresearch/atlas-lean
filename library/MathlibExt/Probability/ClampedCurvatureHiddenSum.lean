/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Oracle sum with a clamped curvature budget

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan asks for an oracle average. The discrete
curvature constraint and sharp extremal missing sum are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.ClampedCurvatureHiddenSum
open Finset

/-- **Integrated contribution of the slope jumps to the sum of hidden readings.**
A slope jump $v_j$ adds $v_j$ to each subsequent step, hence contributes the
triangular number for the remaining steps times $v_j$ to the sum through the far
endpoint $N$. Both initial level and entering slope are zero. Including a jump at
$N$ permits the leaving slope to be reset without changing any reading.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan poses an oracle averaging problem. The
curvature-coordinate sum used for a missing interval is defined here. -/
noncomputable def area (N : ℕ) (v : ℕ → ℝ) :=
  ∑ j∈range (N+1),(((N:ℝ)-j)*((N:ℝ)-j+1)/2)*v j

/-- **The largest missing sum with clamped slopes is a middle-site tent value.**
Let the two positive half lengths be $m,s$ with $m\le s\le m+1$. Index the gap from
zero to $N=m+s$. The sum of slope jumps and their first moment vanish: these are the
zero terminal slope and zero terminal height constraints. The total absolute curvature
has budget $B\ge0$. The sharp maximum integrated reading is $Bms/4$, attained by
the zero sequence for $B=0$ and, for $B>0$, with jumps of signs plus, minus, plus at
$0,m,N$. No sign restriction on the hidden
readings is necessary, and fractional curvatures are allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan studies mean estimation from oracle values. The
sharp discrete budget extremum under two endpoint clamps is proved here. -/
theorem maximumSum (m s : ℕ) (half : 0 < m ∧ m ≤ s ∧ s ≤ m + 1) (B : ℝ) (budget : 0 ≤ B) :
    let N := m+s; let I := range (N+1)
    let ok := fun (v : ℕ → ℝ) ↦ (∑ j∈I,v j)=0 ∧ (∑ j∈I,(j:ℝ)*v j)=0 ∧ (∑ j∈I,|v j|)≤B
    IsGreatest {a : ℝ | ∃ v,ok v ∧ area N v=a} (B*m*s/4) := by
  intro N I ok
  let K := (m:ℝ)*s; let q := fun (j : ℕ) ↦ (j:ℝ)*((N:ℝ)-j)
  have Npos : (0:ℝ)<N := by exact_mod_cast (show 0<N by dsimp [N]; omega)
  have cap j (hj : j∈I) : 0≤q j ∧ q j≤K := by
    have small : j≤N := by simpa [I,Nat.lt_succ_iff] using hj
    have le : (j:ℝ)≤N := by exact_mod_cast small
    have iden : K-q j=((j:ℝ)-m)*((j:ℝ)-s) := by dsimp [q,K,N]; push_cast; ring
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr le),sub_nonneg.mp ?_⟩; rw [iden]
    by_cases a : j≤m
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast a))
        (sub_nonpos.mpr (by exact_mod_cast a.trans half.2.1))
    · have h : s≤j := by omega
      exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_ge a)))
        (sub_nonneg.mpr (by exact_mod_cast h))
  have formula v (h : ok v) : 4*area N v=∑ j∈I,(K-2*q j)*v j := by
    obtain ⟨z,zz,_⟩ := h; dsimp only [area]; change 4*(∑ j∈I,_)=_
    have split : 4*(∑ j∈I,(((N:ℝ)-j)*((N:ℝ)-j+1)/2)*v j) -
        (∑ j∈I,(K-2*q j)*v j)=(2*((N:ℝ)^2+N)-K)*(∑ j∈I,v j)-
        (2*((N:ℝ)+1))*(∑ j∈I,(j:ℝ)*v j) := by
      simp only [mul_sum,←sum_sub_distrib]; apply sum_congr rfl; intro j _; dsimp [q]; ring
    rw [z,zz] at split; linarith only [split]
  constructor
  · let a := B*s/(2*N); let b := B*m/(2*N)
    let v := fun (j : ℕ) ↦ (if j=0 then a else 0)+(if j=m then -(B/2) else 0)+
      (if j=N then b else 0)
    have h0 : 0∈I := by simp [I]
    have hm : m∈I := by simp [I,N]
    have hn : N∈I := by simp [I]
    have ab : a+b=B/2 := by dsimp [a,b]; field_simp; dsimp [N]; push_cast; ring
    have slope : (N:ℝ)*b=(m:ℝ)*(B/2) := by dsimp [b]; field_simp
    have sumF (f : ℕ → ℝ) : (∑ j∈I,f j*v j)=f 0*a-f m*(B/2)+f N*b := by
      simp only [v,mul_add,sum_add_distrib,mul_ite,mul_zero]; simp [h0,hm,hn]; ring
    have av : 0≤a := by dsimp [a]; positivity
    have bv : 0≤b := by dsimp [b]; positivity
    have feas : ok v := by
      refine ⟨?_,?_,?_⟩
      · have e := sumF (fun _ ↦ 1); simp only [one_mul] at e; linarith
      · have e := sumF (fun j ↦ (j:ℝ)); simp only [Nat.cast_zero,zero_mul] at e; linarith
      · calc
          _ ≤ ∑ j∈I,((if j=0 then a else 0)+(if j=m then B/2 else 0)+(if j=N then b else 0)) := by
            apply sum_le_sum; intro j _; dsimp [v]
            split_ifs <;> rw [abs_le] <;> constructor <;> linarith
          _ = B := by simp [sum_add_distrib,h0,hm,hn]; linarith
    refine ⟨v,feas,?_⟩; have e := formula v feas; rw [sumF] at e
    have mid : q m=K := by dsimp [q,K,N]; push_cast; ring
    rw [show q 0=0 by simp [q],show q N=0 by simp [q],show q m=K by exact mid] at e
    dsimp only [K] at *; linear_combination (e+(m:ℝ)*s*ab)/4
  · rintro _ ⟨v,h,rfl⟩; have val := formula v h
    have ineq : (∑ j∈I,(K-2*q j)*v j)≤K*(∑ j∈I,|v j|) := by
      rw [mul_sum]; apply sum_le_sum; intro j hj; obtain ⟨c,d⟩ := cap j hj
      by_cases pos : 0≤v j
      · rw [abs_of_nonneg pos]; exact mul_le_mul_of_nonneg_right (by linarith) pos
      · rw [abs_of_neg (lt_of_not_ge pos)]
        nlinarith only [mul_nonneg (sub_nonneg.mpr d) (neg_nonneg.mpr (le_of_not_ge pos))]
    have z := mul_le_mul_of_nonneg_left h.2.2 (show 0≤K by dsimp [K]; positivity)
    dsimp only [K] at *; linarith

end MathlibExt.Probability.ClampedCurvatureHiddenSum
