/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Panel span from translated interval captures

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite oracle samples, p. 24; §6.1.1, event probabilities, p. 169. Vadhan studies finite
oracle samples and event tests. The padded window protocol, inversion and identification of span
laws are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.ShiftedWindowSpanReadout
open Finset

/-- **Window capture test.** A width-$w$ window with right endpoint $b$ contains
both ends of a nonempty integer panel when its maximum is at most $b$ and its minimum
is strictly larger than $b-w$ in signed arithmetic. The comparison below avoids truncation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite oracle samples, p. 24; §6.1.1, event probabilities, p. 169. Vadhan considers tests
on finite samples. This translated interval capture rule is defined here. -/
def covers (w lo hi b : ℕ) : Bool := decide (hi≤b ∧ b<lo+w)

/-- **Second differences of translated captures recover the panel span.** Suppose a
finite weighted panel law has lower and upper endpoints between zero and $n$, inclusive.
Sum its capture masses over windows of each width, including translates crossing the ends
of the alphabet. This determines exactly the mass at every span, including span zero.
Two laws on the same panel space agree on all width readings precisely when their span
masses agree; only widths through $n+1$ are needed. Internal sites need not be independent.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite oracle samples, p. 24; §6.1.1, event probabilities, p. 169. Vadhan considers
finite sampling and event probabilities. The padded interval measurements, finite inversion and
complete observational equivalence are proved here. -/
theorem invert {I : Type*} [Fintype I] (n : ℕ) (lo hi : I → ℕ) (order : ∀ i, lo i ≤ hi i)
    (cap : ∀ i, hi i ≤ n) (p q : I → ℝ) :
    let C := fun (v : I → ℝ) w ↦ ∑ b ∈ range (n+w),∑ i,if covers w (lo i) (hi i) b then v i else 0
    let H := fun (v : I → ℝ) d ↦ ∑ i,if hi i-lo i=d then v i else 0
    let read := fun (v : I → ℝ) k ↦ C v (k+1)-C v k
    (∀ v w,C v w=∑ i,v i*((w-(hi i-lo i):ℕ):ℝ)) ∧
      (∀ v,H v 0=read v 0 ∧ ∀ k,H v (k+1)=read v (k+1)-read v k) ∧
      ((∀ w,w≤n+1 → C p w=C q w) ↔ ∀ d,H p d=H q d) := by
  classical
  intro C H read
  have formula v w : C v w=∑ i,v i*((w-(hi i-lo i):ℕ):ℝ) := by
    dsimp only [C]; rw [sum_comm]; apply sum_congr rfl; intro i _; rw [← sum_filter]
    have setEq : (range (n+w)).filter (fun b ↦ covers w (lo i) (hi i) b)=Ico (hi i) (lo i+w) := by
      ext b; have h := (order i).trans (cap i); simp [covers]; omega
    rw [setEq,sum_const,Nat.card_Ico,nsmul_eq_mul]; have h := order i
    rw [show lo i+w-hi i=w-(hi i-lo i) by omega,mul_comm]
  have slope v k : read v k=∑ i,if hi i-lo i≤k then v i else 0 := by
    dsimp only [read]; rw [formula,formula,← sum_sub_distrib]; apply sum_congr rfl; intro i _
    by_cases h : hi i-lo i≤k
    · rw [ite_eq_left h,show k+1-(hi i-lo i)=(k-(hi i-lo i))+1 by omega,
        Nat.cast_add,Nat.cast_one]; ring
    · simp [h,show k+1-(hi i-lo i)=0 by omega,show k-(hi i-lo i)=0 by omega]
  have inv v : H v 0=read v 0 ∧ ∀ k,H v (k+1)=read v (k+1)-read v k := by
    constructor; · simp [slope,H]
    intro k; rw [slope,slope,← sum_sub_distrib]; apply sum_congr rfl; intro i _
    split_ifs <;> first | omega | ring
  refine ⟨formula,inv,?_⟩; constructor
  · intro eq d; by_cases bound : d≤n
    · cases d with
      | zero => rw [(inv p).1,(inv q).1]; dsimp [read]; rw [eq 1 (by omega),eq 0 (by omega)]
      | succ k =>
        rw [(inv p).2,(inv q).2]; dsimp [read]
        rw [eq _ (by omega),eq _ (by omega),eq _ (by omega)]
    · have outside v : H v d=0 := by
        dsimp [H]; apply sum_eq_zero; intro i _; have h := cap i; exact ite_eq_right (by omega)
      rw [outside,outside]
  · intro eq; have diff k : read p k=read q k := by
      induction k with
      | zero => rw [← (inv p).1,← (inv q).1,eq]
      | succ k ih => have h := eq (k+1); rw [(inv p).2,(inv q).2] at h; linarith
    intro w _; induction w with
    | zero => simp [formula]
    | succ w ih => have h := diff w; dsimp only [read] at h; linarith [ih (by omega)]

end MathlibExt.Probability.ShiftedWindowSpanReadout
