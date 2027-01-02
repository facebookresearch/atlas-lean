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
# Intermediate-state boosts from one starting site

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37; §4.3.2, walk squaring, pp. 105–106. Vadhan represents
walks by transition matrices. Recovery from two levels of selective intermediate reweighting is
derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.MidpointBoostWalkRecovery
open Finset

/-- **Endpoint reading after a selective midpoint boost.** Let $H$ be the unperturbed
endpoint probability and let the marked intermediate state have mass $w$ and conditional
endpoint probability $r$. For $t\ge 0$, multiply its path weights by $1+t$, keeping the others
fixed, and normalize the endpoint counts by the new total weight. Outside this range `boost`
denotes only the real formula, with division by zero giving zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37; §4.3.2, walk squaring, pp. 105–106. Vadhan describes
the composition of finite transition tables. This selective midpoint intervention is defined
here. -/
noncomputable def boost (H w r t : ℝ) := (H+t*w*r)/(1+t*w)

private theorem recover (H w r W R : ℝ) (p : 0 < w) (P : 0 < W)
    (l : boost H w r 1 = boost H W R 1) (h : boost H w r 2 = boost H W R 2) :
    r=R ∧ (r=H ∨ w=W) := by
  have unit (x : ℝ) (px : 0 < x) : 1+x≠0 ∧ 1+2*x≠0 := ⟨by positivity,by positivity⟩
  simp only [boost,one_mul] at l h
  have a := (div_eq_div_iff (unit w p).1 (unit W P).1).mp l
  have b := (div_eq_div_iff (unit w p).2 (unit W P).2).mp h
  have row : r=R := by apply mul_left_cancel₀ (mul_ne_zero p.ne' P.ne'); linear_combination b/2-a
  subst R; refine ⟨rfl,?_⟩; have z : (r-H)*(w-W)=0 := by linear_combination a
  exact (mul_eq_zero.mp z).imp sub_eq_zero.mp sub_eq_zero.mp

/-- **Two boosts at each midpoint recover a positive walk from a single starting site.**
On finitely many sites, given the unmodified endpoint law from the named start, compare the
readings from multiplying the weights through each named midpoint first by two and then by
three. For positive first-step probabilities these reports identify every transition row,
including rows identical to the unmodified endpoint distribution. Only the first row needs to be
strictly positive. The formula for the boosted law uses stochastic row sums; the algebraic
implication holds for arbitrary real entries away from that row.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37; §4.3.2, walk squaring, pp. 105–106. Vadhan uses a
matrix square for two-step walks. Identification using independently boosted midpoint classes and
no observed midpoint is proved here. -/
theorem identify {I : Type*} [Fintype I] (o : I) (P Q : I → I → ℝ)
    (hp : ∀ i, 0 < P o i) (hq : ∀ i, 0 < Q o i) :
    let endpt := fun (K : I → I → ℝ) j ↦ ∑ i,K o i*K i j
    let read := fun K i j ↦ boost (endpt K j) (K o i) (K i j)
    ((∀ j,endpt P j=endpt Q j) ∧ (∀ i j,read P i j 1=read Q i j 1) ∧
      (∀ i j,read P i j 2=read Q i j 2)) ↔ P=Q := by
  intro endpt read; constructor
  · rintro ⟨base,lo,hi⟩; funext i j
    apply (recover (endpt P j) (P o i) (P i j) (Q o i) (Q i j) (hp i) (hq i) ?_ ?_).1
    · dsimp only [read] at lo; simpa only [← base j] using lo i j
    · dsimp only [read] at hi; simpa only [← base j] using hi i j
  · rintro rfl; exact ⟨fun _ ↦ rfl,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩

end MathlibExt.Probability.MidpointBoostWalkRecovery
