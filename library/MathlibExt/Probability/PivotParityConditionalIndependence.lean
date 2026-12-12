/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import MathlibExt.Probability.MarkovMixing

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Pairwise independence after disclosing a pivot parity

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5, pairwise independence, pp. 64–65; §3.6, signed moments, p. 76. Vadhan studies pairwise
independence and products of signs. The simultaneous independence criterion in the two conditional
laws is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PivotParityConditionalIndependence
open Finset

/- **Sign carried by a Boolean label.** A true label has value one and a false label
has value minus one. Multiplying two such readings records whether the labels agree.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5, pairwise independence, pp. 64–65; §3.6, signed moments, p. 76. Vadhan uses signed random
variables in moment calculations. The sign encoding is `MarkovMixing.sgn`.
-/
local notation "sign" => MathlibExt.Probability.MarkovMixing.sgn

/-- **Parity disclosure preserves independence of all residual pairs in both strata.**
Use a finite probability table and a balanced product of two pivot signs. The other signs
have zero means and zero pair products in expectation at different indices. Given either
pivot product, compare the joint probabilities of positive outcomes with the products
of their marginals; for two Boolean variables this is equivalent to independence. Both
strata pass for every distinct pair exactly when each mixed fourth moment vanishes and
no two different residual indices have nonzero mixed third moments. Independence of all
the signs together is not assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5, pairwise independence, pp. 64–65; §3.6, signed moments, p. 76. Vadhan analyzes pairwise
independence and sign moments. The criterion after disclosure of the pivot parity is proved here.
-/
theorem criterion {Ω I : Type*} [Fintype Ω] (w : Ω → ℝ) (a b : Ω → Bool) (x : I → Ω → Bool)
    (norm : ∑ o, w o = 1) :
    let E := fun (f : Ω → ℝ) ↦ ∑ o,w o*f o
    let d := fun o ↦ sign (a o)*sign (b o); let z := fun i o ↦ sign (x i o)
    let T := fun i ↦ E (fun o ↦ d o*z i o); let Q := fun i j ↦ E (fun o ↦ d o*z i o*z j o)
    let W := fun s o ↦ w o*(1+sign s*d o); let pos := fun i o ↦ (1+z i o)/2
    E d=0 → (∀ i,E (z i)=0) → (∀ i j,i≠j → E (fun o ↦ z i o*z j o)=0) →
      ((∀ s i j,i≠j → (∑ o,W s o*(pos i o*pos j o))=(∑ o,W s o*pos i o)*(∑ o,W s o*pos j o)) ↔
      ∀ i j,i≠j → Q i j=0 ∧ (T i=0 ∨ T j=0)) := by
  intro E d z T Q W pos bal means corr
  have first s i : (∑ o,W s o*pos i o)=(1+sign s*T i)/2 := by
    have linear : (∑ o,W s o*pos i o)=((∑ o,w o)+E (z i)+sign s*(E d+T i))/2 := by
      dsimp only [W,pos,T,E]; simp only [← sum_add_distrib,mul_sum,Finset.sum_div]
      apply sum_congr rfl; intro o _; ring
    rw [linear,norm,means,bal]; ring
  have second s i j (ne : i≠j) : (∑ o,W s o*(pos i o*pos j o))=
      (1+sign s*(T i+T j+Q i j))/4 := by
    have linear : (∑ o,W s o*(pos i o*pos j o))=
        ((∑ o,w o)+E (z i)+E (z j)+E (fun o ↦ z i o*z j o)+sign s*
          (E d+T i+T j+Q i j))/4 := by
      dsimp only [W,pos,T,Q,E]; simp only [← sum_add_distrib,mul_sum,Finset.sum_div]
      apply sum_congr rfl; intro o _; ring
    rw [linear,norm,means,means,corr i j ne,bal]; ring
  constructor
  · intro h i j ne; have plus := h true i j ne; have minus := h false i j ne
    rw [second _ _ _ ne,first,first] at plus minus
    dsimp [MathlibExt.Probability.MarkovMixing.sgn] at plus minus
    have eq : T i*T j=0 := by nlinarith only [plus,minus]
    exact ⟨by nlinarith only [plus,minus],mul_eq_zero.mp eq⟩
  · intro h s i j ne; rw [second _ _ _ ne,first,first]; obtain ⟨zero,other⟩ := h i j ne
    rcases other with e|e <;> cases s <;> rw [zero,e] <;>
      dsimp [MathlibExt.Probability.MarkovMixing.sgn] <;> ring

end MathlibExt.Probability.PivotParityConditionalIndependence
