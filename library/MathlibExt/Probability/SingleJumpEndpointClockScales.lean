/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Holding clocks from paths with exactly one change

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite random walks, pp. 35–37. Vadhan propagates finite walks through transition
matrices. The one-change censor and the resulting clock ambiguity are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.SingleJumpEndpointClockScales
open Finset
variable {I : Type*} [Fintype I]

/-- **Two-tick endpoint row after retaining paths with one change.** Write $J$ for
one-jump destinations and $h$ for holding probabilities. The hold can occur before or after
the jump. For a time-homogeneous Markov chain with a stochastic zero-diagonal conditional
jump kernel $J$, holding probabilities
in $[0,1)$ and positive one-change probability, the nonzero departure factor $1-h_i$ cancels;
otherwise this is an algebraic row only.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite random walks, pp. 35–37. Vadhan uses one-step transition probabilities for walks.
The conditional endpoint readout is defined here. -/
noncomputable def observed (J : I → I → ℝ) (h : I → ℝ) (i j : I) :=
  J i j*(h i+h j)/(∑ k,J i k*(h i+h k))

/-- **A complete jump support identifies all positive holding clocks up to one scale.**
Assume a known finite jump table with nonzero off-diagonal entries, three distinct anchor
sites, positive comparison clocks and positive normalizers in both models at each origin.
Then the conditional rows agree precisely for proportional clocks. The one-change formula
uses the one-tick jump table, which is unchanged by clock scaling. On a two-site alternating
jump table even two nonproportional interior clocks instead have identical conditional rows.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite random walks, pp. 35–37. Vadhan describes finite walk transitions. The comparison
across origins, the scale classification and the two-site failure are proved here. -/
theorem classify (J : I → I → ℝ) (h t : I → ℝ) (a b c : I) (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) (full : ∀ i j, i ≠ j → J i j ≠ 0) (tp : ∀ i, 0 < t i)
    (hs : ∀ i, 0 < ∑ j, J i j * (h i + h j)) (ts : ∀ i, 0 < ∑ j, J i j * (t i + t j)) :
    (observed J h=observed J t ↔ ∃ z : ℝ,0 < z ∧ ∀ i,h i=z*t i) ∧
      (let K := fun i j : Bool ↦ if i=j then (0:ℝ) else 1
       let u := fun _ : Bool ↦ (1/2:ℝ); let v := fun i : Bool ↦ if i then (1/3:ℝ) else 1/2
       observed K u=observed K v ∧ ¬∃ z : ℝ,∀ i,u i=z*v i) := by
  classical
  let H := fun i ↦ ∑ j,J i j*(h i+h j); let T := fun i ↦ ∑ j,J i j*(t i+t j)
  let r := fun i ↦ H i/T i
  constructor
  · constructor
    · intro eq
      have rel i j (ne : i≠j) : h i+h j=r i*(t i+t j) := by
        have v := congrFun (congrFun eq i) j
        change J i j*(h i+h j)/H i=J i j*(t i+t j)/T i at v
        have hn : H i≠0 := (hs i).ne'; have tn : T i≠0 := (ts i).ne'
        have k := (div_eq_div_iff hn tn).mp v
        have e : (h i+h j)*T i=(t i+t j)*H i := by
          apply mul_left_cancel₀ (full i j ne); linear_combination k
        dsimp only [r]; field_simp [tn]; linear_combination e
      have common i : r i=r a := by
        by_cases q : i=a; · simp [q]
        apply mul_right_cancel₀ (add_pos (tp i) (tp a)).ne'
        rw [← rel i a q,add_comm (t i),← rel a i (Ne.symm q),add_comm]
      have all i j (ne : i≠j) : h i+h j=r a*(t i+t j) := (rel i j ne).trans (by rw [common i])
      have anchor : h a=r a*t a := by
        linear_combination (all a b ab + all a c ac - all b c bc)/2
      refine ⟨r a,div_pos (hs a) (ts a),?_⟩; intro i; by_cases eq : i=a
      · simpa [eq] using anchor
      · linear_combination all i a eq - anchor
    · rintro ⟨z,pos,scale⟩; funext i j; dsimp only [observed]
      have factor k : J i k*(h i+h k)=z*(J i k*(t i+t k)) := by rw [scale i,scale k]; ring
      simp_rw [factor,← mul_sum]; exact mul_div_mul_left _ _ pos.ne'
  · intro K u v; constructor
    · funext i j; cases i <;> cases j <;> norm_num [observed,K,u,v,Fintype.sum_bool]
    · rintro ⟨z,eq⟩; have a := eq true; have b := eq false; norm_num [u,v] at a b; linarith

end MathlibExt.Probability.SingleJumpEndpointClockScales
