/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Parity reversals when purchasing extra votes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), Foundations and Trends in Theoretical Computer Science, vol. 7, published December 2012 version,
§2.2.3, pp. 22–23. Vadhan uses repeated trials for decision error reduction. These two alternative
purchases use unequal reliabilities and are compared after every pilot horizon.
-/

@[expose] public section
namespace MathlibExt.Probability.SpecialistDoubletPilotReversal
open Finset

/-- **Correct-decoding mass after buying a specialist or an ordinary doublet.**
With equal binary priors, first take $n$ independent symmetric votes with reliability
odds $t>1$. The last purchase is one independent vote of odds $u$ if `expert` is true,
or two independent ordinary votes otherwise. A decision takes the more likely hypothesis
for each completed transcript. The score omits only the common divisor $2(1+t)^n$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), Foundations and Trends in Theoretical Computer Science, vol. 7, published December 2012 version,
§2.2.3, pp. 22–23. Vadhan discusses independent repetitions for decision error reduction. The two
possible follow-up purchases here have different likelihood increments. -/
noncomputable def score (n : ℕ) (t u : ℝ) (expert : Bool) :=
  ∑ k ∈ range (n+1), let x := t^k; let y := t^(n-k)
    (n.choose k : ℝ) * (if expert then (max (u*x) y+max x (u*y))/(1+u)
      else (max (t^2*x) y+2*t*max x y+max x (t^2*y))/(1+t)^2)

/-- **Pilot parity reverses the better purchase up to an exact specialist-odds threshold.**
Fix ordinary odds $t>1$. For specialist odds strictly between $t$ and $t^2$, the
specialist always wins after an even number of pilots. After any odd number the sign
of its gain over two ordinary votes is the sign of $(3t+1)u-t^2(t+3)$. The threshold
$t^2(t+3)/(3t+1)$ lies strictly inside the specified interval. More precisely, after
clearing the two purchase denominators the even and odd gains are positive multiples
of the corresponding affine functions of $u$, with multipliers independent of $u$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), Foundations and Trends in Theoretical Computer Science, vol. 7, published December 2012 version,
§2.2.3, pp. 22–23. Vadhan explains repetition as a means of error reduction. The repeated strict
preference switches between unequal purchases are derived here. -/
theorem reversal (m : ℕ) (t : ℝ) (ht : 1 < t) :
    let cut := t^2*(t+3)/(3*t+1)
    t<cut ∧ cut<t^2 ∧ ∃ a b : ℝ,0<a ∧ 0<b ∧ ∀ u∈Set.Ioo t (t^2),
      let gain := fun n ↦ (1+u)*(1+t)^2*(score n t u true-score n t u false)
      gain (2*m)=a*(u-t) ∧ gain (2*m+1)=b*((3*t+1)*u-t^2*(t+3)) := by
  classical
  intro cut; have pt : 0<t := by linarith
  have divp : 0<3*t+1 := by linarith
  have nump (n : ℕ) (hk : m≤n) : 0<(n.choose m:ℝ)*t^m :=
    mul_pos (by exact_mod_cast Nat.choose_pos hk) (pow_pos pt _)
  let even := 2*m; let odd := 2*m+1
  let a := (even.choose m:ℝ)*t^m*(2*(1+t))
  let b := ((odd.choose m:ℝ)+(odd.choose (m+1):ℝ))*t^m
  refine ⟨(lt_div_iff₀ divp).mpr ?_,(div_lt_iff₀ divp).mpr ?_,a,b,?_,?_,?_⟩
  · have h₂ : 1<t^2 := by nlinarith only [mul_pos (sub_pos.mpr ht) (add_pos pt zero_lt_one)]
    nlinarith only [mul_pos pt (sub_pos.mpr h₂)]
  · nlinarith only [mul_pos (sq_pos_of_pos pt) (sub_pos.mpr ht)]
  · exact mul_pos (nump even (by dsimp [even]; omega)) (by positivity)
  · have mo : m≤odd := by dsimp [odd]; omega
    have cp : 0<(odd.choose m:ℝ) := by exact_mod_cast Nat.choose_pos mo
    exact mul_pos (add_pos_of_pos_of_nonneg cp (by positivity)) (pow_pos pt _)
  intro u hu gain
  let D := fun x y : ℝ ↦ (1+t)^2*(max (u*x) y+max x (u*y))-
    (1+u)*(max (t^2*x) y+2*t*max x y+max x (t^2*y))
  have ou : 1<u := ht.trans hu.1; have pu := pt.trans hu.1
  have tt : 1<t^2 := by nlinarith only [mul_pos (sub_pos.mpr ht) (add_pos pt zero_lt_one)]
  have sym x y : D x y=D y x := by
    dsimp only [D]
    rw [max_comm (u*y),max_comm y (u*x),max_comm (t^2*y),max_comm y (t^2*x),max_comm y x]
    ring
  have far x y (py : 0<y) (sep : t^2*y≤x) : D x y=0 := by
    have yx : y≤x := (le_mul_of_one_le_left py.le tt.le).trans sep
    have px := py.trans_le yx
    have ub := (mul_le_mul_of_nonneg_right hu.2.le py.le).trans sep
    dsimp only [D]; rw [max_eq_left (yx.trans (le_mul_of_one_le_left px.le ou.le)),max_eq_left ub,
      max_eq_left (yx.trans (le_mul_of_one_le_left px.le tt.le)),max_eq_left yx,max_eq_left sep]
    ring
  have tie x (px : 0<x) : D x x=x*(2*(1+t))*(u-t) := by
    have u1 := le_mul_of_one_le_left px.le ou.le; have t1 := le_mul_of_one_le_left px.le tt.le
    dsimp [D]; rw [max_eq_left u1,max_eq_right u1,max_eq_left t1,max_self,max_eq_right t1]; ring
  have near x (px : 0<x) : D (t*x) x=x*((3*t+1)*u-t^2*(t+3)) := by
    have tx := le_mul_of_one_le_left px.le ht.le; have ptx := mul_pos pt px
    have ux := mul_le_mul_of_nonneg_right hu.1.le px.le
    have mulT : t≤t^2 := by nlinarith only [mul_pos pt (sub_pos.mpr ht)]
    have sq : t*x≤t^2*x := mul_le_mul_of_nonneg_right mulT px.le
    dsimp [D]; rw [max_eq_left (tx.trans (le_mul_of_one_le_left ptx.le ou.le)),max_eq_right ux,
      max_eq_left (tx.trans (le_mul_of_one_le_left ptx.le tt.le)),max_eq_left tx,max_eq_right sq]
    ring
  have distant (i j : ℕ) (gap : j + 2 ≤ i) : D (t^i) (t^j)=0 := by
    apply far _ _ (pow_pos pt _); rw [←pow_add]; exact pow_le_pow_right₀ ht.le (by omega)
  have expand n : gain n=∑ k∈range (n+1),(n.choose k:ℝ)*D (t^k) (t^(n-k)) := by
    simp only [gain,score,Bool.false_eq_true,ite_false,ite_true,D]; rw [←sum_sub_distrib,mul_sum]
    apply sum_congr rfl; intro i _; field_simp [show 1+u≠0 by linarith,show 1+t≠0 by linarith]
  constructor
  · rw [expand,sum_eq_single m]
    · rw [show 2*m-m=m by omega,tie _ (pow_pos pt _)]; dsimp [a,even]; ring
    · intro k hk ne; have z := mem_range.mp hk
      rcases le_or_gt k m with le|gt
      · rw [sym,distant _ _ (by omega),mul_zero]
      · rw [distant _ _ (by omega),mul_zero]
    · intro out; exact (out (mem_range.mpr (by omega))).elim
  · rw [expand]; let n := 2*m+1
    let c := (3*t+1)*u-t^2*(t+3)
    have localValue k (hk : k∈range (n+1)) : (n.choose k:ℝ)*D (t^k) (t^(n-k))=
        (if k=m then (n.choose m:ℝ)*t^m*c else 0)+(if k=m+1 then (n.choose (m+1):ℝ)*t^m*c else
            0) := by
      have z := mem_range.mp hk
      by_cases e : k=m
      · subst k; simp only [ite_true,show m≠m+1 by omega,ite_false,add_zero]
        rw [show n-m=m+1 by dsimp [n]; omega,pow_succ',sym,near _ (pow_pos pt _)]; ring
      · by_cases f : k=m+1
        · subst k; simp only [e,ite_false,ite_true,zero_add]
          rw [show n-(m+1)=m by dsimp [n]; omega,pow_succ',near _ (pow_pos pt _)]; ring
        · simp only [e,f,ite_false,add_zero]; rcases le_or_gt k m with l|l
          · rw [sym,distant _ _ (by dsimp [n]; omega),mul_zero]
          · rw [distant _ _ (by dsimp [n]; omega),mul_zero]
    change (∑ k∈range (n+1),_) = _; rw [sum_congr rfl localValue,sum_add_distrib]
    simp [show m<n+1 by dsimp [n]; omega,show m+1<n+1 by dsimp [n]; omega,b,n,odd,c]; ring

end MathlibExt.Probability.SpecialistDoubletPilotReversal
