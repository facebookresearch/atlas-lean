/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import MathlibExt.Probability.RowStochastic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Common components of stochastic kernels

The shared part formalised here is a subprobability vector lying below every row of a finite
stochastic table; it is not normalised into a common law with a stochastic residual. The
composition and iteration results are upper bounds on the unshared mass, not exact decay rates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37; §4.2, Lemma 4.19, pp. 95–96. Vadhan gives a
regular-graph spectral contraction and a matrix decomposition whose residual need not be
stochastic. The nonnegative common component and finite composition inequalities are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.CommonRefreshWalkRates
open Finset
variable {X Y Z : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype Z]

/-- **Stochastic table.** Each row is a nonnegative probability vector on its finite output
space. The starting law need not be stationary or uniform.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37; §4.2, Lemma 4.19, pp. 95–96. The source uses row
transition probabilities. This notation allows different finite input and output spaces. -/
abbrev Rows {A B : Type*} [Fintype B] (P : A → B → ℝ) :=
  Cslib.Algorithms.Lean.MarkovDecision.IsRowStochastic P

/-- **Common mass by destination.** For each destination take the least entry across the
nonempty finite source space: `floorRow P y` is the minimum of `P x y` over all sources `x`.
Their sum over destinations is the maximal shared subprobability mass of `maximum`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37; §4.2, Lemma 4.19, pp. 95–96. The spectral
decomposition in the book may have negative residual entries; the column minimum is a different
construction here. -/
noncomputable def floorRow (P : X → Y → ℝ) (y : Y) := univ.inf' univ_nonempty (P · y)

omit [Nonempty Y] in
/-- **Maximal shared subprobability.** For a finite stochastic table with a nonempty starting
space, the sum of the column minima is the largest total mass of a nonnegative vector that
fits under every row. That mass lies between zero and one and is attained by the minima.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37; §4.2, Lemma 4.19, pp. 95–96. The exact nonnegative
component shared by every row is derived here, not the spectral quantity in Lemma 2.51. -/
theorem maximum (P : X → Y → ℝ) (h : Rows P) :
    let a := ∑ y, floorRow P y
    0 ≤ a ∧ a ≤ 1 ∧ IsGreatest {t | ∃ v : Y → ℝ, (∀ y, 0 ≤ v y) ∧
      (∀ x y, v y ≤ P x y) ∧ t = ∑ y, v y} a := by
  have lo y : 0 ≤ floorRow P y := le_inf' _ _ fun x _ ↦ h.1 x y
  have hi x y : floorRow P y ≤ P x y := inf'_le _ (mem_univ _)
  intro a; refine ⟨sum_nonneg fun y _ ↦ lo y,?_,⟨floorRow P,lo,hi,rfl⟩,?_⟩
  · exact (sum_le_sum fun y _ ↦ hi (Classical.arbitrary X) y).trans_eq (h.2 _)
  · rintro _ ⟨v,_,hv,rfl⟩; exact sum_le_sum fun y _ ↦ le_inf' _ _ fun x _ ↦ hv x y

/-- **Unshared mass.** One minus the sum over destinations of the column minima `floorRow P`,
that is, one minus the maximal shared subprobability mass of `maximum`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37; §4.2, Lemma 4.19, pp. 95–96. The coefficient here
is a common-refresh failure mass, not the graph's spectral contraction factor. -/
noncomputable def failure (P : X → Y → ℝ) := 1 - ∑ y, floorRow P y

/-- **Compose two transition tables.** Sum over a finite intermediate space. The convention
is to use the left table first and the right table second.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37; §4.2, Lemma 4.19, pp. 95–96. The book describes
row-matrix evolution. This rectangular composition is used in the common-mass argument. -/
noncomputable abbrev step (P : X → Y → ℝ) (Q : Y → Z → ℝ) (x : X) (z : Z) :=
  (Matrix.of P * Matrix.of Q) x z

/-- **Unshared mass under composition.** For stochastic tables `P` and `Q` on finite spaces
with nonempty input and intermediate spaces, the composition `step P Q` is a stochastic table,
and its unshared mass is at most the product of the unshared masses of `P` and `Q`. This is an
upper bound only.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37; §4.2, Lemma 4.19, pp. 95–96. Lemma 2.51 iterates
an L² contraction for regular graphs. This nonnegative common-component composition bound is
proved here. -/
theorem compose (P : X → Y → ℝ) (Q : Y → Z → ℝ) (hp : Rows P) (hq : Rows Q) :
    Rows (step P Q) ∧ failure (step P Q) ≤ failure P * failure Q := by
  have row x : ∑ z, step P Q x z = 1 := by
    simp only [step, Matrix.mul_apply, Matrix.of_apply]; rw [sum_comm]; simp_rw [← mul_sum,hq.2,mul_one]; exact hp.2 x
  have pos x z : 0 ≤ step P Q x z := sum_nonneg fun y _ ↦ mul_nonneg (hp.1 ..) (hq.1 ..)
  refine ⟨⟨pos,row⟩,?_⟩
  let v := fun z ↦ (∑ y, floorRow P y * Q y z) + failure P * floorRow Q z
  have fit x z : v z ≤ step P Q x z := by
    have r : failure P = ∑ y, (P x y - floorRow P y) := by rw [sum_sub_distrib,hp.2,failure]
    simp only [v, step, Matrix.mul_apply, Matrix.of_apply]; rw [r,sum_mul,← sum_add_distrib]; apply sum_le_sum; intro y _
    have a : floorRow P y ≤ P x y := inf'_le _ (mem_univ x)
    have b : floorRow Q z ≤ Q y z := inf'_le _ (mem_univ y)
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
  have hv : ∑ z, v z ≤ ∑ z, floorRow (step P Q) z :=
    sum_le_sum fun z _ ↦ le_inf' _ _ fun x _ ↦ fit x z
  dsimp [v] at hv; rw [sum_add_distrib,sum_comm,← mul_sum] at hv
  simp_rw [← mul_sum,hq.2,mul_one] at hv; unfold failure at *; linarith

/-- **Unshared mass of an iterated kernel.** For a stochastic table `P` on a finite nonempty
state type and any `n`, the table obtained by applying `P` once and then `n` more times
(`n + 1` steps in all) is stochastic, and its unshared mass is at most the unshared mass of `P`
to the power $n+1$. This is an upper bound only.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37; §4.2, Lemma 4.19, pp. 95–96. The source gives
geometric decay in a spectral norm. The iterated shared-subprobability bound is proved here. -/
theorem iterate (P : X → X → ℝ) (hp : Rows P) (n : ℕ) :
    let W := (fun Q ↦ step Q P)^[n] P
    Rows W ∧ failure W ≤ (failure P)^(n+1) := by
  induction n with
  | zero => simpa using And.intro hp (le_refl (failure P))
  | succ n ih =>
    rw [Function.iterate_succ_apply']; obtain ⟨h,g⟩ := ih
    obtain ⟨r,b⟩ := compose _ _ h hp; refine ⟨r,?_⟩
    exact b.trans ((mul_le_mul_of_nonneg_right g (sub_nonneg.mpr (maximum P hp).2.1)).trans_eq
      (pow_succ ..).symm)

end MathlibExt.Probability.CommonRefreshWalkRates
