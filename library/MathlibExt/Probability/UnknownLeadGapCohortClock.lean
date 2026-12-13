/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic

/-!
# A hidden lead cutoff in geometric cohorts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repeated randomized decisions, pp. 22–23. Vadhan analyzes independent repetitions. The
three separately normalized lead cohorts and their unknown lag are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.UnknownLeadGapCohortClock
open Set

/-- **Three clock strata after losing their separate recording totals.** Use
synchronized independent geometric clocks starting together. At each label the
designated leader time is independent of the other clock, whose iid success trials
have probability $p_i\in(0,1)$ and odds $x_i=p_i/(1-p_i)$. Use the same exposure in
all strata. At label $i$ let $e_i$ be its strict-lead mass, including exposure, and
$x_i$ the losing clock's success odds as above. An exact tie has mass $e_ix_i$;
demanding $n$ additional failures from the loser leaves $e_i/(1+x_i)^n$. Each
histogram has its own unknown positive normalizer. Neither the exposures nor the
three event frequencies are supplied to the comparison.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repeated randomized decisions, pp. 22–23. Vadhan studies independent repetitions. These
geometric lead strata, their delayed cutoff, and their separate normalizations are defined here.
-/
def agrees {I : Type*} (n m : ℕ) (e E x X : I → ℝ) :=
  ∃ a b c : ℝ,0<a ∧ 0<b ∧ 0<c ∧ ∀ i,E i=a*e i ∧ E i*X i=b*(e i*x i) ∧
    E i/(1+X i)^m=c*(e i/(1+x i)^n)

/-- **Three distinct losing odds identify an unknown positive lead cutoff.**
With positive odds and strict-lead masses the full coincidence class consists of the
same cutoff and odds, and a common strict-lead mass multiplier. A constant
losing-odds bank has no cutoff information: arbitrary positive odds and positive
tick counts can give the same three relative histograms there.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repeated randomized decisions, pp. 22–23. Vadhan reduces error through repeated trials.
Identification here uses a hidden extra waiting length and label histograms rather than absolute
survival probabilities. -/
theorem cutoff {I : Type*} (n m : ℕ) (e E x X : I → ℝ) (i j k : I)
    (pos : ∀ i, 0 < e i ∧ 0 < x i) (steps : 0 < n ∧ 0 < m) (ord : x i < x j ∧ x j < x k) :
    (agrees n m e E x X ↔ m=n ∧ X=x ∧ ∃ a>0,∀ l,E l=a*e l) ∧
      (∀ u v : ℝ,0<u → 0<v → agrees n m e e (fun _ ↦ u) (fun _ ↦ v)) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨a,b,c,pa,pb,pc,data⟩; let s := b/a; have ps : 0<s := div_pos pb pa
    have sx l : X l=s*x l := by
      apply mul_left_cancel₀ (pos l).1.ne'; dsimp only [s]; field_simp [pa.ne']
      have h := (data l).2.1; rw [(data l).1] at h; linear_combination h
    let f := fun u : ℝ ↦ (m:ℝ)*Real.log (1+s*u)-(n:ℝ)*Real.log (1+u)
    have level l : f (x l)=Real.log (a/c) := by
      have d := (data l).2.2; rw [(data l).1,sx] at d
      have h : (1+s*x l)^m=(a/c)*(1+x l)^n := by
        have pl := (pos l).2; field_simp [pc.ne'] at d ⊢
        apply mul_right_cancel₀ (pos l).1.ne'; linear_combination -d
      have h' := congrArg Real.log h
      have pl := (pos l).2
      rw [Real.log_mul (div_pos pa pc).ne' (by positivity), Real.log_pow, Real.log_pow] at h'
      dsimp only [f]; linarith only [h']
    let df := fun z : ℝ ↦ (m:ℝ)*s/(1+s*z)-(n:ℝ)/(1+z)
    have deriv z (pz : 0<z) : HasDerivAt f (df z) z := by
      have A : HasDerivAt (fun t : ℝ ↦ 1+s*t) s z := by
        convert (hasDerivAt_id z).const_mul s |>.const_add 1 using 1 <;> simp
      have B : HasDerivAt (fun t : ℝ ↦ 1+t) 1 z := (hasDerivAt_id z).const_add 1
      convert ((A.log (by positivity)).const_mul (m:ℝ)).sub
        ((B.log (by positivity)).const_mul (n:ℝ))
        using 1; dsimp only [df]; ring
    have point l r (o : x l<x r) : ∃ z∈Ioo (x l) (x r),(m:ℝ)*s*(1+z)=(n:ℝ)*(1+s*z) := by
      obtain ⟨z,mem,h⟩ := exists_hasDerivAt_eq_zero o
        (fun z h ↦ (deriv z ((pos l).2.trans_le h.1)).continuousAt.continuousWithinAt)
        ((level l).trans (level r).symm) (fun z h ↦ deriv z ((pos l).2.trans h.1))
      have pz := (pos l).2.trans mem.1; dsimp only [df] at h; field_simp at h
      exact ⟨z,mem,by linear_combination h⟩
    obtain ⟨u,hu,h⟩ := point i j ord.1; obtain ⟨v,hv,g⟩ := point j k ord.2
    have eq : (m:ℝ)=n := by
      apply mul_right_cancel₀ (mul_ne_zero ps.ne' (sub_ne_zero.mpr (hu.2.trans hv.1).ne))
      linear_combination h-g
    rw [eq] at h; have pn : (0:ℝ)<n := by exact_mod_cast steps.1
    have one : s=1 := by apply mul_left_cancel₀ pn.ne'; linear_combination h
    exact ⟨by exact_mod_cast eq,funext fun l ↦ by simpa only [one,one_mul] using sx l,
      a,pa,fun l ↦ (data l).1⟩
  · rintro ⟨rfl,rfl,a,pa,h⟩; exact ⟨a,a,a,pa,pa,pa,fun l ↦ ⟨h l,by rw [h]; ring,by rw [h]; ring⟩⟩
  · intro u v pu pv; refine ⟨1,v/u,(1+u)^n/(1+v)^m,by norm_num,div_pos pv pu,by positivity,?_⟩
    intro l; refine ⟨by ring,?_,?_⟩ <;> field_simp

end MathlibExt.Probability.UnknownLeadGapCohortClock
