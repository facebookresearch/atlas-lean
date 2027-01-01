/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Two-direction passage inversion at a bridge

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and walk transitions, pp. 35–36. Vadhan defines hitting times for walks.
The cut balance and inverse formulas for a reversible bridge are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.BridgePassageMassRecovery
open Finset
variable {I : Type*} [Fintype I]

/-- **First-step passage equation at a state.** At a state other than the target,
the expected remaining time is one plus the transition-weighted continuation. This
local condition does not itself assert that the given table is a hitting-time law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and walk transitions, pp. 35–36. Vadhan defines hitting times and walk
transitions. This predicate records the local passage equation used for the bridge calculation.
-/
def passage (P : I → I → ℝ) (H : I → ℝ) (i : I) := H i=1+∑ j,P i j*H j

/-- **Bridge flow and side mass from opposite passage readings.** Take a finite
stochastic kernel reversible for a normalized positive weight. Across a cut the only
nonzero stationary flow from $S$ to its complement is the positive flow from $u$ to $v$; the reverse
flow is equal. Assume the
first-step equations throughout each starting side for passage to the opposite endpoint,
whose remaining time is zero. Then the two directed times are the side masses divided
by the common edge flow. Their sum recovers its reciprocal and their ratio to that sum
recovers the starting-side mass. No existence claim for a passage table is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and walk transitions, pp. 35–36. Vadhan studies hitting times of finite
walks. This cut identity and reconstruction from two local passage tables are proved here. -/
theorem invert (P : I → I → ℝ) (w : I → ℝ) (row : ∀ i, (∑ j, P i j) = 1)
    (rev : ∀ i j, w i * P i j = w j * P j i) (mass : (∑ i, w i) = 1)
    (S : Finset I) (u v : I) (hu : u ∈ S) (hv : v ∉ S) (pos : 0 < w u * P u v)
    (onlyEdge : ∀ i ∈ S, ∀ j ∉ S, i ≠ u ∨ j ≠ v → w i * P i j = 0)
    (H G : I → ℝ) (hH : ∀ i ∈ S, passage P H i) (hG : ∀ j ∉ S, passage P G j)
    (zH : H v = 0) (zG : G u = 0) :
    let f := w u*P u v; let a := ∑ i ∈ S,w i
    f*H u=a ∧ f*G v=1-a ∧ 0<H u+G v ∧ f=1/(H u+G v) ∧ a=H u/(H u+G v) := by
  classical
  intro f a
  have side (T : Finset I) (b e : I) (hb : b ∈ T) (he : e ∉ T) (h : I → ℝ)
      (valid : ∀ i ∈ T,passage P h i) (zero : h e=0)
      (onlyE : ∀ i ∈ T,∀ j ∉ T,i≠b ∨ j≠e → w i*P i j=0) :
      (∑ i ∈ T,w i)=w b*P b e*h b := by
    let K := fun i j ↦ w i*P i j*(h i-h j)
    have localRow i (hi : i ∈ T) : (∑ j,K i j)=w i := by
      have eq := valid i hi; dsimp only [passage] at eq
      have cell j : K i j=w i*(h i*P i j-P i j*h j) := by dsimp [K]; ring
      simp_rw [cell,← mul_sum,sum_sub_distrib,← mul_sum,row,mul_one]; rw [eq]; ring
    have skew i j : K j i= -K i j := by dsimp [K]; rw [rev j i]; ring
    have inner : (∑ i ∈ T,∑ j ∈ T,K i j)=0 := by
      have flip : (∑ i ∈ T,∑ j ∈ T,K j i)= -(∑ i ∈ T,∑ j ∈ T,K i j) := by
        simp only [← sum_neg_distrib]; apply sum_congr rfl; intro i _
        apply sum_congr rfl; intro j _; exact skew i j
      have eq := sum_comm (s := T) (t := T) (f := K); linarith
    have outer i (hi : i ∈ T) : (∑ j ∈ Tᶜ,K i j)=if i=b then K b e else 0 := by
      by_cases ib : i=b
      · subst i; rw [ite_eq_left rfl,sum_eq_single e]
        · intro j hj ne; simp [K,onlyE b hi j (mem_compl.mp hj) (Or.inr ne)]
        · simp [he]
      · rw [ite_eq_right ib]; exact sum_eq_zero fun j hj ↦ by
          simp [K,onlyE i hi j (mem_compl.mp hj) (Or.inl ib)]
    calc
      _ = ∑ i ∈ T,((∑ j ∈ T,K i j)+(∑ j ∈ Tᶜ,K i j)) := by
        apply sum_congr rfl; intro i hi; rw [sum_add_sum_compl,localRow i hi]
      _ = _ := by
        rw [sum_add_distrib,inner,zero_add]; simp_rw [sum_congr rfl outer]; simp [hb,K,zero]
  have left := side S u v hu hv H hH zH onlyEdge
  have right := side Sᶜ v u (mem_compl.mpr hv) (by simpa using hu) G
    (fun j hj ↦ hG j (mem_compl.mp hj)) zG (by
      intro j hj i hi ne; rw [rev]; apply onlyEdge i (by simpa using hi) j (mem_compl.mp hj); tauto)
  rw [← rev u v] at right; have halves := sum_add_sum_compl S w
  change (∑ i ∈ S,w i)=f*H u at left; change (∑ i ∈ Sᶜ,w i)=f*G v at right
  have one : f*(H u+G v)=1 := by rw [mul_add,← left,← right,halves,mass]
  have ne : H u+G v≠0 := by intro z; simp [z] at one
  refine ⟨left.symm,by dsimp [a]; linarith,?_,(eq_div_iff ne).mpr one,?_⟩
  · apply pos_of_mul_pos_right (a := f) _ pos.le; linarith
  · apply (eq_div_iff ne).mpr; change (∑ i ∈ S,w i)*_=H u; rw [left]; linear_combination H u*one

end MathlibExt.Probability.BridgePassageMassRecovery
