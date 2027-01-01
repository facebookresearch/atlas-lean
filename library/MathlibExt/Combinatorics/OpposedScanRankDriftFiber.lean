/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Opposite first-hit comparisons under rank-dependent drift

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first satisfied clause, p. 30. Vadhan uses the earliest satisfied clause as a canonical
witness. These independent skips and the two-order logarithmic drift audit are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.OpposedScanRankDriftFiber
open Finset

/-- **Adjacent contrast of forward and backward first-hit log credits.** Let $x_i$
be the log skip probability of item $i$. Use independent trials per position, skip probabilities
strictly between zero and one, and positive per-item credit factors common to both directions. For
item $j$ along order $p$, the forward log survival prefix minus the reverse log survival suffix is
twice the preceding prefix plus that item's log skip minus the full sum. Per-item credit and
common item efficiency cancel in this ratio. A direction offset and the full sum cancel again on
taking the adjacent difference; a linear rank drift remains.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first satisfied clause, p. 30. Vadhan credits the first satisfied clause in a fixed
order. The opposed independent-skip scan with a rank drift is defined here. -/
def delta {I : Type*} (x : I → ℝ) (d : ℝ) (p : ℕ → I) (j : ℕ) :=
  let level := fun k : ℕ ↦ d*k+2*(∑ l∈range k,x (p l))+x (p k)
  level (j+1)-level j

private theorem localRead {I : Type*} (x : I → ℝ) (d : ℝ) (p : ℕ → I) (j : ℕ) :
    delta x d p j=d+x (p j)+x (p (j+1)) := by
  dsimp only [delta]; rw [sum_range_succ]; push_cast; ring

/-- **An order with two equal first-scan signs next to each other removes the last drift
ambiguity.** The first scan has $n+1$ positions with $n\ge1$, lists every key and gives its
alternating sign $s$. A second order measures adjacent differences with the same rank drift.
Anchor the total log miss along the first order. All remaining changes are multiples of $s$ minus
its mean, with a corresponding change of drift. A nonzero multiple works exactly when all adjacent
signs in the second order are opposite. Thus placing two equal signs next to each other breaks the
ambiguity. With alternating signs in both orders the formula describes a genuine line of different
fits in the real log parameters.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first satisfied clause, p. 30. Vadhan fixes an order for selecting a witness. This result
instead fits a drifting opposed-order credit instrument and characterizes all of its log-scale
rivals. -/
theorem fibers {I : Type*} (n : ℕ) (p q : ℕ → I) (s x X : I → ℝ) (d D : ℝ)
    (room : 0 < n) (covers : ∀ i, ∃ j ≤ n, p j = i) (sign : ∀ j ≤ n, s (p j) = (-1 : ℝ) ^ j) :
    let S := range (n+1); let mu := (∑ j∈S,s (p j))/((n:ℝ)+1)
    let alt := ∀ j<n,s (q j)+s (q (j+1))=0
    let fits := fun v e ↦ (∑ j∈S,v (p j))=(∑ j∈S,x (p j)) ∧
      ∀ j<n,delta v e p j=delta x d p j ∧ delta v e q j=delta x d q j
    (fits X D ↔ ∃ h : ℝ,(∀ i,X i=x i+h*(s i-mu)) ∧ D=d+2*h*mu ∧ (h=0 ∨ alt)) ∧
      (alt → ∃ v e,fits v e ∧ v≠x) := by
  intro S mu alt fits
  have count : (S.card:ℝ)=(n:ℝ)+1 := by simp [S]
  have nz : (n:ℝ)+1≠0 := by positivity
  have mean : mu*((n:ℝ)+1)=∑ j∈S,s (p j) := div_mul_cancel₀ _ nz
  have changeSum (t h : ℝ) : (∑ j∈S,(x (p j)+t+h*s (p j)))=
      (∑ j∈S,x (p j))+((n:ℝ)+1)*t+h*(∑ j∈S,s (p j)) := by
    rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,count]
  have step j (hj : j < n) : s (p (j+1))= -s (p j) := by
    rw [sign _ (by omega),sign _ (by omega),pow_succ]; ring
  have iffFit (v : I → ℝ) (e : ℝ) : fits v e ↔ ∃ h : ℝ,
      (∀ i,v i=x i+h*(s i-mu)) ∧ e=d+2*h*mu ∧ (h=0 ∨ alt) := by
    constructor
    · rintro ⟨tot,obs⟩; let t := (d-e)/2; let h := v (p 0)-x (p 0)-t
      have iterate j (hj : j ≤ n) : v (p j)=x (p j)+t+h*s (p j) := by
        induction j with
        | zero => rw [sign 0 (by omega),pow_zero]; dsimp only [h]; ring
        | succ j ih =>
          have z := (obs j (by omega)).1; rw [localRead,localRead,ih (by omega)] at z
          rw [step j (by omega)]; dsimp only [t] at *; linear_combination z
      have form i : v i=x i+t+h*s i := by obtain ⟨j,hj,rfl⟩ := covers i; exact iterate j hj
      simp only [form] at tot; rw [changeSum] at tot
      have off : t= -h*mu := by apply mul_right_cancel₀ nz; linear_combination tot+h*mean
      refine ⟨h,fun i ↦ by rw [form i,off]; ring,by dsimp only [t] at off; linarith only [off],?_⟩
      by_cases z : h=0
      · exact .inl z
      · right; intro j hj; have a := (obs j hj).2; rw [localRead,localRead,form,form] at a
        apply mul_left_cancel₀ z; dsimp only [t] at a; linear_combination a
    · rintro ⟨h,form,rfl,choice⟩; constructor
      · have rewrite i : v i=x i+(-h*mu)+h*s i := by rw [form]; ring
        simp only [rewrite]; rw [changeSum]; linear_combination -h*mean
      · intro j hj; constructor <;> rw [localRead,localRead,form,form]
        · rw [step _ hj]; ring
        · rcases choice with rfl|z
          · ring
          · linear_combination h*(z j hj)
  refine ⟨iffFit X D,?_⟩; intro h
  let v := fun i ↦ x i+(s i-mu)
  refine ⟨v,d+2*mu,(iffFit _ _).mpr ⟨1,by simp [v],by ring,.inr h⟩,?_⟩
  intro eq; have a := congrFun eq (p 0); have b := congrFun eq (p 1)
  dsimp only [v] at a b; rw [sign _ (by omega),pow_zero] at a
  rw [sign _ (by omega),pow_one] at b; linarith only [a,b]

end MathlibExt.Combinatorics.OpposedScanRankDriftFiber
