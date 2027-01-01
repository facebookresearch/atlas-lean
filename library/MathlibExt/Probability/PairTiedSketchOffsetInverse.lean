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
# Uncalibrated squared counters with one tied pair

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, frequency-moment sign counters, pp. 75–76; §3.5.4, variance, pp. 68–69. Vadhan sketches the
second frequency moment with sign counters. The pair-tying intervention and inverse with a common
additive offset are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PairTiedSketchOffsetInverse
open Finset
variable {I : Type*} [Fintype I]

/-- **Expected squared counter with two sign groups fused, plus an offset.**
Choose one fair sign for the tied pair of distinct keys and one for each other key, with all
these group signs pairwise independent. The two original square contributions of the tied keys
become one square of a sum.
The measurement contains an unknown common additive offset, not a separate error per pair.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, frequency-moment sign counters, pp. 75–76; §3.5.4, variance, pp. 68–69. Vadhan accumulates
signed frequencies to estimate a second moment. The tied-sign intervention and offset are defined
here. -/
def tied (p : I → ℝ) (h : ℝ) (i j : I) := h+(∑ k,(p k)^2)-(p i)^2-(p j)^2+(p i+p j)^2

/-- **A crossed four-key contrast identifies the unobserved square-counter baseline.**
All key frequencies are positive. Use four distinct anchors with unequal first and last
weights and unequal middle weights. The pair-tied expectations, without an untied reading,
identify the common shifted baseline by a four-entry ratio. Removing it identifies the
positive frequencies and hence the additive offset, without knowing their total. Two
constant-frequency configurations on four keys instead have the same readings after an offset.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, frequency-moment sign counters, pp. 75–76; §3.5.4, variance, pp. 68–69. Vadhan studies the
squared sign sketch. The four-key offset calibration and subsequent positive-frequency inverse
are proved here. -/
theorem recover (p : I → ℝ) (h : ℝ) (pos : ∀ i, 0 < p i) (a b c d : I)
    (dis : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) (ad : p a ≠ p d) (bc : p b ≠ p c) :
    let M := tied p h; let s := h+∑ k,(p k)^2
    let L := M a b+M c d-M a c-M b d; let C := M a b*M c d-M a c*M b d
    L≠0 ∧ C/L=s ∧
      (∀ q z,(∀ i,0 < q i) → (∀ i j,i≠j → tied q z i j=M i j) → q=p ∧ z=h) ∧
      (∀ i j : Fin 4,i≠j → tied (fun _ : Fin 4 ↦ 2) 0 i j=tied (fun _ : Fin 4 ↦ 1) 18 i j) := by
  intro M s L C
  have form (p : I → ℝ) (h : ℝ) i j : tied p h i j=(h+∑ k,(p k)^2)+2*p i*p j := by
    dsimp [tied]; ring
  have det (q : I → ℝ) (z : ℝ) : let N := tied q z; let v := z+∑ k,(q k)^2
      N a b*N c d-N a c*N b d=v*(N a b+N c d-N a c-N b d) := by
    intro N v; dsimp only [N]; simp_rw [form]; dsimp only [v]; ring
  obtain ⟨ab,ac,_,bb,bd,cd⟩ := dis
  have l : L=2*(p a-p d)*(p b-p c) := by dsimp only [L,M]; simp_rw [form]; ring
  have ln : L≠0 := by
    rw [l]; exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr ad)) (sub_ne_zero.mpr bc)
  have e : C=s*L := det p h
  refine ⟨ln,(div_eq_iff ln).mpr e,?_,?_⟩
  · intro q z pq fit; have v := det q z
    dsimp only at v; rw [fit a b ab,fit c d cd,fit a c ac,fit b d bd] at v
    change C=(z+∑ k,(q k)^2)*L at v
    have same := mul_right_cancel₀ ln (v.symm.trans e)
    have prod i j (ne : i≠j) : q i*q j=p i*p j := by
      have x := fit i j ne; dsimp only [M] at x; rw [form,form,same] at x; dsimp [s] at x; linarith
    have qa : q a=p a := by
      have f : (q a)^2*(q b*q c)=(p a)^2*(q b*q c) := by
        calc _ = (q a*q b)*(q a*q c) := by ring
             _ = (p a*p b)*(p a*p c) := by rw [prod a b ab,prod a c ac]
             _ = _ := by rw [prod b c bb]; ring
      exact (pow_left_inj₀ (pq a).le (pos a).le (by decide : 2≠0)).mp
        (mul_right_cancel₀ (mul_pos (pq b) (pq c)).ne' f)
    have eq : q=p := by
      funext i; by_cases v : i=a
      · simpa [v] using qa
      · have u := prod i a v; rw [qa] at u; exact mul_right_cancel₀ (pos a).ne' u
    subst q; exact ⟨rfl,add_right_cancel same⟩
  · intro i j _; norm_num [tied]

end MathlibExt.Probability.PairTiedSketchOffsetInverse
