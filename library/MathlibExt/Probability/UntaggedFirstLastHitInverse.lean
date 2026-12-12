/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# First and last success with hidden orientation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23; §2.3.1, sampling, p. 24. Vadhan describes independent
repetitions. The pooled endpoint observation and the full censoring exception are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.UntaggedFirstLastHitInverse
open Finset

/-- **Twice the raw cumulative mass of the pooled endpoint hit.** At boundary
$k$ let $A$ and $B$ be the probabilities that the prefix and suffix, respectively, have
no successes. A first hit is in the prefix with chance $1-A$; for a last hit in the prefix
the suffix must also fail. The trials are independent, and the choice of first or last
is fair, independent of the entire trial vector and unreported.
The no-hit event remains a distinct outcome, not a conditional normalization.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23; §2.3.1, sampling, p. 24. Vadhan uses independent
finite repetitions. The pooled first-or-last hit protocol is defined here. -/
noncomputable def readout (q : ℕ → ℝ) (n k : ℕ) :=
  (1-(∏ i ∈ range k,q i))*(1+(∏ i ∈ Ico k n,q i))

/-- **Exactly the rates between two guaranteed hits are hidden.** For independent
trials with failure chances in the closed unit interval, all cumulative first-or-last
reports agree precisely when the rates agree at sites with a positive prefix-failure
product before them or positive suffix-failure product after them. Both products are
recovered at every boundary even when the overall no-hit probability is zero. Interior
sites shielded on both sides can vary without changing any readout.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23; §2.3.1, sampling, p. 24. Vadhan uses independent
random trials. This recovery from an unlabeled endpoint and the two-sided masking exception are
proved here. -/
theorem classify (q r : ℕ → ℝ) (n : ℕ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) 1) :
    let A := fun (f : ℕ → ℝ) k ↦ ∏ i ∈ range k,f i
    let B := fun (f : ℕ → ℝ) k ↦ ∏ i ∈ Ico k n,f i
    let same := ∀ k,k ≤ n → readout q n k=readout r n k
    (same ↔ ∀ k,k ≤ n → A q k=A r k ∧ B q k=B r k) ∧
      (same ↔ ∀ i,i < n → (0 < A q i ∨ 0 < B q (i+1)) → q i=r i) := by
  classical
  intro A B same
  have a (f : ℕ → ℝ) i : A f (i+1)=A f i*f i := prod_range_succ ..
  have b (f : ℕ → ℝ) i (lt : i < n) : B f i=f i*B f (i+1) := by
    have h := prod_Ico_consecutive f (Nat.le_succ i) lt; simpa [B] using h.symm
  have pa (f : ℕ → ℝ) (nn : ∀ i,0 ≤ f i) k : 0 ≤ A f k := prod_nonneg (fun i _ ↦ nn i)
  have pb (f : ℕ → ℝ) (nn : ∀ i,0 ≤ f i) k : 0 ≤ B f k := prod_nonneg (fun i _ ↦ nn i)
  have split : same ↔ ∀ k,k ≤ n → A q k=A r k ∧ B q k=B r k := by
    constructor
    · intro eq k le; have endEq := eq n le_rfl; simp only [readout,Ico_self,prod_empty] at endEq
      have tot : A q n=A r n := by dsimp only [A]; linarith only [endEq]
      have prod (f : ℕ → ℝ) : A f k*B f k=A f n := prod_range_mul_prod_Ico f le
      have e := eq k le; change (1-A q k)*(1+B q k)=(1-A r k)*(1+B r k) at e
      have prodEq := (prod q).trans (tot.trans (prod r).symm)
      have diff : B q k-A q k=B r k-A r k := by linarith only [e,prodEq]
      have z : (A q k-A r k)*(B q k+A r k)=0 := by linear_combination prodEq-A r k*diff
      rcases mul_eq_zero.mp z with z|z
      · exact ⟨sub_eq_zero.mp z,by linarith only [z,diff]⟩
      · have p := pa q (fun i ↦ (hq i).1) k; have P := pa r (fun i ↦ (hr i).1) k
        have bq := pb q (fun i ↦ (hq i).1) k; have br := pb r (fun i ↦ (hr i).1) k
        constructor <;> linarith only [z,diff,p,P,bq,br]
    · intro eq k le; change (1-A q k)*(1+B q k)=(1-A r k)*(1+B r k); rw [(eq k le).1,(eq k le).2]
  refine ⟨split,?_⟩; rw [split]; constructor
  · intro eq i lt vis; have e := (eq (i+1) lt).1; rw [a,a,(eq i lt.le).1] at e
    rcases vis with l|l
    · exact mul_left_cancel₀ ((eq i lt.le).1 ▸ l.ne') e
    · have h := (eq i lt.le).2; rw [b q i lt,b r i lt,← (eq _ lt).2] at h
      exact mul_right_cancel₀ l.ne' h
  · intro vis; have front k (le : k ≤ n) : A q k=A r k := by
      induction k with
      | zero => simp [A]
      | succ k ih => rw [a,a,← ih (by omega)]; rcases (pa q (fun i ↦ (hq i).1) k).eq_or_lt with z|p
                     · rw [← z,zero_mul,zero_mul]
                     · rw [vis k le (Or.inl p)]
    have back k (le : k ≤ n) : B q (n-k)=B r (n-k) := by
      induction k with
      | zero => simp [B]
      | succ k ih =>
        let i := n-(k+1); have lt : i < n := by dsimp [i]; omega
        have e : i+1=n-k := by dsimp [i]; omega
        change B q i=B r i; rw [b q _ lt,b r _ lt,e,← ih (by omega)]
        rcases (pb q (fun i ↦ (hq i).1) (n-k)).eq_or_lt with z|p
        · rw [← z,mul_zero,mul_zero]
        · rw [vis i lt (Or.inr (e ▸ p))]
    intro k le; exact ⟨front k le,by simpa [Nat.sub_sub_self le] using back (n-k) (Nat.sub_le ..)⟩

end MathlibExt.Probability.UntaggedFirstLastHitInverse
