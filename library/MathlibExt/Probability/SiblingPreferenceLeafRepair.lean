/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import MathlibExt.GroupTheory.HigmanInfiniteSimple.Tree
import Mathlib.Tactic

/-!
# Projecting leaf rewards onto sibling preference constraints

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, conditional means at bit prefixes, pp. 59–60. Vadhan compares conditional values at the
children of a fair prefix. The least-squares inverse repair at fixed root mean is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.SiblingPreferenceLeafRepair

/-- **Shape of a finite fair-bit computation.** Edges are ordered so the right child
is the preferred continuation. The two subtrees may have different depths.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, conditional means at bit prefixes, pp. 59–60. Vadhan works with bit prefixes. The type is
the finite binary tree `ThompsonV.PrefixTree`. -/
abbrev Shape := ThompsonV.PrefixTree

/-- **One real reward per leaf.** The recursive product keeps the shape fixed while
rewards are repaired. No restriction to probabilities is imposed on the new rewards.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, conditional means at bit prefixes, pp. 59–60. Vadhan discusses conditional values for bit
choices. Real leaf reward tables are defined here. -/
abbrev Scores : Shape → Type
  | .leaf => ℝ
  | .node l r => Scores l × Scores r

/-- **Fair-path mean.** Average the two child means at each internal bit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, conditional means at bit prefixes, pp. 59–60. Vadhan uses conditional prefix values. The
real-valued recursive mean is defined here. -/
noncomputable def avg : (t : Shape) → Scores t → ℝ
  | .leaf,x => x
  | .node l r,x => (avg l x.1+avg r x.2)/2

/-- **Fair-path squared error.** Take the expected square of the leafwise change.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, conditional means at bit prefixes, pp. 59–60. Vadhan studies fair bit prefixes. This
squared repair cost is defined here. -/
noncomputable def loss : (t : Shape) → Scores t → Scores t → ℝ
  | .leaf,x,y => (x-y)^2
  | .node l r,x,y => (loss l x.1 y.1+loss r x.2 y.2)/2

/-- **Prescribed preferences.** At every fork the right continuation is at least as good.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, conditional means at bit prefixes, pp. 59–60. Vadhan compares conditional values at
siblings. The simultaneous constraint is defined here. -/
def ordered : (t : Shape) → Scores t → Prop
  | .leaf,_ => True
  | .node l r,y => ordered l y.1 ∧ ordered r y.2 ∧ avg l y.1≤avg r y.2

/-- **Penalty for violated contrasts.** Weight the squared negative part of each
sibling half-gap by the probability of reaching its fork.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, conditional means at bit prefixes, pp. 59–60. Vadhan compares sibling means. The squared
preference penalty is defined here. -/
noncomputable def penalty : (t : Shape) → Scores t → ℝ
  | .leaf,_ => 0
  | .node l r,x => (penalty l x.1+penalty r x.2)/2+(min ((avg r x.2-avg l x.1)/2) 0)^2

/-- **Closest repair at an assigned root mean.** Pass the prescribed mean to the two
children with opposite offsets. Their half-gap is the nonnegative part of the original
right-minus-left half-gap. Leaves take their assigned values.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, conditional means at bit prefixes, pp. 59–60. Vadhan compares conditional continuations.
This reward repair for prescribed preferences is defined here. -/
noncomputable def repair : (t : Shape) → Scores t → ℝ → Scores t
  | .leaf,_,c => c
  | .node l r,x,c =>
    let g := max ((avg r x.2-avg l x.1)/2) 0
    (repair l x.1 (c-g),repair r x.2 (c+g))

/-- **Exact cost and equality criterion for preference repair.** In a finite fair-bit
tree, allow arbitrary real leaf rewards and require the right continuation mean to dominate
the left at every fork. For any target root mean the displayed repair uniquely minimizes
fair-path mean squared error. Its cost is the square of the root shift plus the sum of
squared negative-part half-gap penalties weighted by fork reach probabilities; each penalty
squares the negative part, so contributes a nonnegative amount.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, conditional means at bit prefixes, pp. 59–60. Vadhan chooses a continuation according to
its conditional value. The optimization over modified leaf scores with a fixed root mean is
proved here. -/
theorem optimum (t : Shape) (x : Scores t) (c : ℝ) :
    let z := repair t x c; let cost := (c-avg t x)^2+penalty t x
    ordered t z ∧ avg t z=c ∧ loss t x z=cost ∧ ∀ y,ordered t y → avg t y=c →
      cost≤loss t x y ∧ (loss t x y=cost ↔ y=z) := by
  induction t generalizing c with
  | leaf => exact ⟨trivial,rfl,by dsimp [repair,loss,avg,penalty]; ring,fun y _ h ↦ by
                    change y=c at h; subst y; simp [repair,loss,avg,penalty,sub_sq_comm]⟩
  | node l r il ir =>
    let a := avg l x.1; let b := avg r x.2; let h := (b-a)/2; let g := max h 0
    have left := il x.1 (c-g); have right := ir x.2 (c+g)
    let cost := (c-(a+b)/2)^2+(penalty l x.1+penalty r x.2)/2+(min h 0)^2
    have decomp (v : ℝ) : (((c-v)-a)^2+penalty l x.1+(((c+v)-b)^2+penalty r x.2))/2=
        (c-(a+b)/2)^2+(penalty l x.1+penalty r x.2)/2+(v-h)^2 := by dsimp [h]; ring
    have proj : (g-h)^2=(min h 0)^2 := by dsimp [g]; rcases le_total h 0 with le|le <;> simp [le]
    have val : loss (.node l r) x (repair (.node l r) x c)=cost := by
      change (loss l x.1 (repair l x.1 (c-g))+loss r x.2 (repair r x.2 (c+g)))/2=_
      rw [left.2.2.1,right.2.2.1]; exact (decomp g).trans (by rw [proj])
    have gn : 0≤g := le_max_right ..
    refine ⟨⟨left.1,right.1,?_⟩,?_,?_,?_⟩
    · change avg l (repair l x.1 (c-g))≤avg r (repair r x.2 (c+g))
      rw [left.2.1,right.2.1]; linarith
    · change (avg l (repair l x.1 (c-g))+avg r (repair r x.2 (c+g)))/2=c
      rw [left.2.1,right.2.1]; ring
    · dsimp only [penalty,avg]; convert val using 1; dsimp [cost,h,a,b]; ring
    · intro y hy root; let v := (avg r y.2-avg l y.1)/2
      have vn : 0≤v := by dsimp [v]; linarith [hy.2.2]
      change (avg l y.1+avg r y.2)/2=c at root
      have yl : avg l y.1=c-v := by dsimp [v]; linarith
      have yr : avg r y.2=c+v := by dsimp [v]; linarith
      obtain ⟨bl,el⟩ := (il x.1 (c-v)).2.2.2 y.1 hy.1 yl
      obtain ⟨br,er⟩ := (ir x.2 (c+v)).2.2.2 y.2 hy.2.1 yr
      have gap : (g-h)^2≤(v-h)^2 ∧ ((g-h)^2=(v-h)^2 → v=g) := by
        by_cases sign : h≤0
        · rw [show g=0 from max_eq_right sign]; constructor
          · nlinarith [sq_nonneg v,mul_nonpos_of_nonneg_of_nonpos vn sign]
          · intro eq; nlinarith [sq_nonneg v,mul_nonpos_of_nonneg_of_nonpos vn sign]
        · rw [show g=h from max_eq_left (le_of_not_ge sign)]
          simp only [sub_self,zero_pow (by decide : 2≠0)]
          exact ⟨sq_nonneg _,fun e ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp e.symm)⟩
      dsimp only [loss,avg,penalty]
      have rep : (c-(avg l x.1+avg r x.2)/2)^2+
          ((penalty l x.1+penalty r x.2)/2+(min ((avg r x.2-avg l x.1)/2) 0)^2)=cost := by
        dsimp [cost,h,a,b]; ring
      rw [rep]
      change (c-v-a)^2+penalty l x.1≤_ at bl; change (c+v-b)^2+penalty r x.2≤_ at br
      have base := decomp v; dsimp only [cost] at val ⊢
      constructor
      · linarith only [base,bl,br,gap.1,proj]
      · constructor
        · intro eq; have vg : v=g := gap.2 (by linarith only [base,bl,br,eq,gap.1,proj])
          rw [vg] at el er bl br base
          apply Prod.ext
          · change y.1=repair l x.1 (c-g)
            apply el.mp; linarith only [bl,br,eq,base,proj]
          · change y.2=repair r x.2 (c+g)
            apply er.mp; linarith only [bl,br,eq,base,proj]
        · rintro rfl; exact val

end MathlibExt.Probability.SiblingPreferenceLeafRepair
