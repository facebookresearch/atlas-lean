/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Blind rows in a bank of pairwise alternating updates

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, stochastic walk transitions, p. 36. Vadhan uses a stochastic transition operator for walk
steps. This identifiability classification concerns a bank tested through period-two equilibria
only.
-/

@[expose] public section
namespace MathlibExt.Probability.BlindRowsOfAlternatingGates

/-- **Phase equations for alternating every pair of different gates.** The entry $z_{ij}$ is a
phase level just after gate $i$ in alternating operation with $j$, satisfying these equations; for
contracting gates it is the limiting level. Its input is $z_{ji}$. A gate has intercept $b_i$ and
slope $r_i$; diagonal entries of the table play no role.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, stochastic walk transitions, p. 36. Vadhan describes walk transitions using matrices. The
bank of pairwise period-two phase readings for binary affine updates is defined here. -/
def fits {I : Type*} (b r : I → ℝ) (z : I → I → ℝ) : Prop :=
  ∀ i j,i≠j → b i+r i*z j i=z i j

/-- **Two blind rows force a common fixed point and a constant phase table.**
Slopes lie strictly between zero and one. Given any two distinct rows there are
two further gates with different parameter pairs. A rival can change a row slope
only when all its partner inputs coincide; in that case its intercept compensates
at that input. If two distinct rows are blind, all gates fix the same level and
all off-diagonal readings equal it. Conversely a constant table makes every row
blind, with its slope unrestricted by these observations alone.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, stochastic walk transitions, p. 36. Vadhan studies evolution by walk kernels. The
many-gate identifiability dichotomy from pair phases without repeated-gate experiments is derived
here. -/
theorem identify {I : Type*} (b r : I → ℝ) (z : I → I → ℝ) (ref : I → I)
    (off : ∀ i, ref i ≠ i) (base : fits b r z) (rate : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1)
    (others : ∀ i j : I, i ≠ j → ∃ k l,k≠i ∧ k≠j ∧ l≠i ∧ l≠j ∧ (b k,r k)≠(b l,r l)) :
    let u := fun i ↦ z (ref i) i
    let blind := fun i ↦ ∀ j,j≠i → z j i=u i
    (∀ B R,fits B R z ↔ ∀ i,B i=b i+(r i-R i)*u i ∧ (r i=R i ∨ blind i)) ∧
      ((∃ i j,i≠j ∧ blind i ∧ blind j) → ∃ t,(∀ i,b i+r i*t=t) ∧ ∀ i j,i≠j → z i j=t) := by
  intro u blind; let v := fun i ↦ z i (ref i)
  have atRef i : b i+r i*u i=v i := base _ _ (Ne.symm (off i))
  constructor
  · intro B R; constructor
    · intro alt i; have a := alt i (ref i) (Ne.symm (off i)); change B i+R i*u i=v i at a
      refine ⟨by linear_combination a-atRef i,?_⟩; by_cases eq : r i=R i
      · exact .inl eq
      · right; intro j ne; apply mul_left_cancel₀ (sub_ne_zero.mpr eq)
        linear_combination base i j (Ne.symm ne)-alt i j (Ne.symm ne)+a-atRef i
    · intro h i j ne; rw [(h i).1]; rcases (h i).2 with e|bl
      · rw [←e]; linear_combination base i j ne
      · have a := base i j ne; rw [bl j (Ne.symm ne)] at a ⊢; linear_combination a
  · rintro ⟨i,j,ne,bi,bj⟩
    have remote k t (h : blind k) (neq : t ≠ k) : b t+r t*v k=u k := by
      have e := base k t (Ne.symm neq); rw [h t neq,atRef] at e
      have f := base t k neq; rwa [←e,h t neq] at f
    obtain ⟨k,l,ki,kj,li,lj,kl⟩ := others i j ne
    have vk := remote i k bi ki; have wk := remote j k bj kj
    have vl := remote i l bi li; have wl := remote j l bj lj
    have sameV : v i=v j := by
      by_contra h; have eq : r k=r l := by
        apply mul_right_cancel₀ (sub_ne_zero.mpr h); linear_combination vk-wk-vl+wl
      apply kl; rw [eq] at vk ⊢; have e : b k=b l := by linarith only [vk,vl]
      rw [e]
    have sameU : u i=u j := by rw [sameV] at vk; linarith only [vk,wk]
    have ei := remote j i bj ne; rw [←sameV,←sameU] at ei
    have fixed : u i=v i := by
      apply mul_left_cancel₀ (by linarith [(rate i).1] : 1+r i≠0)
      linear_combination atRef i-ei
    have all k : b k+r k*u i=u i := by
      by_cases e : k=i
      · rw [e,atRef,fixed]
      · simpa only [←fixed] using remote i k bi e
    refine ⟨u i,all,?_⟩; intro k l e
    have small : r k*r l<1 := by
      nlinarith only [mul_pos (rate k).1 (sub_pos.mpr (rate l).2),(rate k).2]
    apply mul_left_cancel₀ (sub_pos.mpr small).ne'
    linear_combination -(base k l e)-r k*(base l k (Ne.symm e))+all k+r k*(all l)

end MathlibExt.Probability.BlindRowsOfAlternatingGates
