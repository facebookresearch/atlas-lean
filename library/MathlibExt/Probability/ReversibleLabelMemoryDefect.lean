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
# Three-time memory defect of reversible labels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition rows, pp. 35–36. Vadhan describes the transition matrix of a finite
graph walk. This three-time partition diagnostic is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.ReversibleLabelMemoryDefect
open Finset
variable {I B : Type*} [Fintype I] [Fintype B] [DecidableEq B]

/-- **One-step mass into an observed class.** From a hidden state sum the outgoing
transition weights over all states displaying the specified next label.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition rows, pp. 35–36. Vadhan describes finite walk transition rows.
Here several states may display the same label. -/
noncomputable def toLabel (P : I → I → ℝ) (label : I → B) (i : I) (b : B) :=
  ∑ j,if label j=b then P i j else 0

/-- **Three-time diagonal discrepancy at a coarse label.** Suppose a real matrix $P$
satisfies detailed balance with respect to nonnegative state masses $m$. Fix a central label
whose class $C$ has positive mass $Z$, and write $q_i(a)$ for the weight that row $i$ gives to
label $a$ and $u(a)$ for the $m$-weighted average of $q_i(a)$ over $C$. Let
$\mathrm{joint}(a)=\bigl(\sum_{i\in C}\sum_{j:\,\mathrm{label}(j)=a} m_jP_{ji}\,q_i(a)\bigr)/Z$.
Then the discrepancy $D=\sum_a \mathrm{joint}(a)-\sum_a u(a)^2$ equals
$\bigl(\sum_a\sum_{i\in C} m_i\,(q_i(a)-u(a))^2\bigr)/Z$, the sum over labels of the
$m$-weighted variance of $q_\cdot(a)$ over $C$; in particular $0\le D$. The excess is
zero exactly when every positive-mass state in the central class has the same outgoing
label weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition rows, pp. 35–36. Vadhan uses finite random-walk matrices. The
reversible three-time diagnostic for labeled states is proved here. -/
theorem diagonal (m : I → ℝ) (P : I → I → ℝ) (label : I → B) (b : B)
    (nn : ∀ i, 0 ≤ m i) (rev : ∀ i j, m i * P i j = m j * P j i) :
    let C := univ.filter (fun i ↦ label i=b); let Z := ∑ i ∈ C,m i
    0<Z → let q := toLabel P label; let u := fun a ↦ (∑ i ∈ C,m i*q i a)/Z
    let joint := fun a ↦ (∑ i ∈ C,(∑ j,if label j=a then m j*P j i else 0)*q i a)/Z
    let D := (∑ a,joint a)-(∑ a,(u a)^2)
    D=(∑ a,∑ i ∈ C,m i*(q i a-u a)^2)/Z ∧ 0 ≤ D ∧
      (D=0 ↔ ∀ i ∈ C,0<m i → ∀ a,q i a=u a) := by
  classical
  intro C Z pos q u joint D
  have back i a : (∑ j,if label j=a then m j*P j i else 0)=m i*q i a := by
    dsimp [q,toLabel]; rw [mul_sum]; apply sum_congr rfl; intro j _
    split_ifs <;> simp [rev j i]
  have mean a : (∑ i ∈ C,m i*q i a)=u a*Z := (div_mul_cancel₀ _ pos.ne').symm
  have row a : (∑ i ∈ C,m i*(q i a-u a)^2)/Z=joint a-(u a)^2 := by
    have pt i : m i*(q i a-u a)^2=m i*q i a*q i a-2*u a*(m i*q i a)+(u a)^2*m i := by ring
    dsimp only [joint]; simp_rw [back,pt,sum_add_distrib,sum_sub_distrib,← mul_sum,mean]
    change (_-2*u a*(u a*Z)+(u a)^2*Z)/Z=_; field_simp; ring
  have id : D=(∑ a,∑ i ∈ C,m i*(q i a-u a)^2)/Z := by
    rw [sum_div]; simp_rw [row,sum_sub_distrib]; rfl
  have ge a : 0 ≤ ∑ i ∈ C,m i*(q i a-u a)^2 := sum_nonneg fun i _ ↦ mul_nonneg (nn i) (sq_nonneg _)
  refine ⟨id,id ▸ div_nonneg (sum_nonneg fun a _ ↦ ge a) pos.le,⟨?_,?_⟩⟩
  · intro z i hi pi a; rw [z] at id
    have zero := (div_eq_zero_iff.mp id.symm).resolve_right pos.ne'
    have r := (sum_eq_zero_iff_of_nonneg (fun b _ ↦ ge b)).mp zero a (mem_univ _)
    have h := (sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_nonneg (nn j) (sq_nonneg (q j a-u a)))).mp r i hi
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left pi.ne'))
  · intro flat; rw [id]; apply div_eq_zero_iff.mpr; left; apply sum_eq_zero; intro a _
    apply sum_eq_zero; intro i hi; by_cases zero : m i=0; · simp [zero]
    rw [flat i hi (lt_of_le_of_ne (nn i) (Ne.symm zero)) a]; simp

end MathlibExt.Probability.ReversibleLabelMemoryDefect
