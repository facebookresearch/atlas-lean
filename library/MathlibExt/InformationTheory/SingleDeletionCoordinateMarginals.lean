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
# Coordinate marginals of a one-deletion channel

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, finite words and corruption, pp. 132–134. Vadhan measures the fraction of coordinates where
words disagree. The random deletion model and its marginal-only inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.SingleDeletionCoordinateMarginals

/-- **One-bit marginal in a deletion trace.** At observed slot $i$ the original bit
at $i+1$ is read when deletion was at or before $i$, and otherwise the original bit at
$i$ is read. The mixing weight is the cumulative probability of deletion through that slot.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, finite words and corruption, pp. 132–134. Vadhan measures the fraction of coordinates where
words disagree. This marginal readout of a deletion is defined here. -/
def marginal (x : ℕ → Bool) (s : ℕ → ℝ) (i : ℕ) :=
  (1-s i)*(if x i then 1 else 0)+s i*(if x (i+1) then 1 else 0)

/-- **The marginal trace determines all source bits but sees deletion weights only at changes.**
For two words of $n+2$ bits with at least three bits, observe all $n+1$ surviving slot
marginals after a single deletion. Both cumulative deletion sequences are strictly
increasing and interior on these slots. The readings match exactly when the words agree
through the final bit and the cumulative weights match wherever adjacent bits differ.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, finite words and corruption, pp. 132–134. Vadhan studies corruption of finite words. This
identifiability from separate deletion-trace marginals is proved here. -/
theorem fibers (n : ℕ) (many : 0 < n) (x y : ℕ → Bool) (s t : ℕ → ℝ)
    (hs : ∀ i ≤ n, 0 < s i ∧ s i < 1) (ht : ∀ i ≤ n, 0 < t i ∧ t i < 1)
    (si : ∀ i < n, s i < s (i + 1)) (ti : ∀ i < n, t i < t (i + 1)) :
    (∀ i ≤ n,marginal x s i=marginal y t i) ↔ (∀ i ≤ n+1,x i=y i) ∧
      ∀ i ≤ n,x i≠x (i+1) → s i=t i := by
  have localLaw (a b c d : Bool) (u v : ℝ) (pu : 0 < u ∧ u < 1) (pv : 0 < v ∧ v < 1) :
      (1-u)*(if a then 1 else 0)+u*(if b then 1 else 0)=
        (1-v)*(if c then 1 else 0)+v*(if d then 1 else 0) →
      ((a=c ↔ b=d) ∧ (a≠c → a≠b ∧ u+v=1) ∧ (a=c → a≠b → u=v)) := by
    cases a <;> cases b <;> cases c <;> cases d <;>
      (first | solve | simp | (simp only [Bool.false_eq_true,↓reduceIte,mul_zero,mul_one,add_zero,
        zero_add,Bool.true_eq_false,not_true_eq_false,iff_self,false_iff,
        true_iff,true_implies,false_implies,true_and,and_true,sub_add_cancel]; grind))
  constructor
  · intro all; have each i (le : i ≤ n) := localLaw _ _ _ _ _ _ (hs i le) (ht i le) (all i le)
    have start : x 0=y 0 := by
      by_contra ne; have one := mt (each 0 (by omega)).1.mpr ne
      have eq := ((each 0 (by omega)).2.1 ne).2; have e := ((each 1 (by omega)).2.1 one).2
      have h := si 0 many; have k := ti 0 many; linarith
    have bits i (le : i ≤ n+1) : x i=y i := by
      induction i with
      | zero => exact start
      | succ i ih => exact (each i (by omega)).1.mp (ih (by omega))
    exact ⟨bits,fun i le h ↦ (each i le).2.2 (bits i (by omega)) h⟩
  · rintro ⟨bits,rates⟩ i le; unfold marginal; rw [← bits i (by omega),← bits (i+1) (by omega)]
    by_cases h : x i=x (i+1)
    · rw [h]; ring
    · rw [rates i le h]

end MathlibExt.InformationTheory.SingleDeletionCoordinateMarginals
