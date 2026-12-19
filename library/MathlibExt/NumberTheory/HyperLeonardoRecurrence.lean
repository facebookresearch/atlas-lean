/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.NumberTheory.HyperLeonardo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import all MathlibExt.NumberTheory.HyperLeonardoSmallOrderRecurrences

/-!
# Recurrence for the hyper-Leonardo numbers of every order

For every natural number `r`, the hyper-Leonardo numbers of order `r` satisfy
`Le^{(r)}_0 = 1`, `Le^{(r)}_1 = r + 1` and
`Le^{(r)}_{n+2} = r + Le^{(r)}_{n+1} + Le^{(r)}_n + C(n+r, r) + ∑_{j=1}^{r-1} j C(n+r-j, r-j)`
(`hyperLeonardo_recurrence`).

## Implementation notes

The proof is by induction on `r`. Write `c_r(n) = r + C(n+r, r) + ∑_{j=1}^{r-1} j C(n+r-j, r-j)`
for the correction term. At order zero `c_0(n) = 1`, and the recurrence is the Leonardo
recurrence. Pascal's rule gives `c_{r+1}(n+1) = c_{r+1}(n) + c_r(n+1)`, the term `j = r` of the
sum of order `r + 1` supplying the summand `r`. Also `c_{r+1}(0) = c_r(0) + r + 1`, which with
`Le^{(r)}_0 = 1` and `Le^{(r)}_1 = r + 1` gives `Le^{(r)}_2 = Le^{(r+1)}_0 + c_{r+1}(0)`. The
partial-summation step `hyperLeonardo_recurrence_step` of
`MathlibExt.NumberTheory.HyperLeonardoSmallOrderRecurrences` then carries the recurrence from
order `r` to order `r + 1`.
-/

namespace MetaMathlibExt

-- The correction term `r + C(n+r, r) + ∑_{j=1}^{r-1} j C(n+r-j, r-j)` of the recurrence of
-- order `r`, written as in `hyperLeonardo_recurrence`.
private def hyperLeonardoCorrection (r n : ℕ) : ℤ :=
  r + ((n + r).choose r : ℕ) + ∑ j ∈ Finset.Ico 1 r, (j * (n + r - j).choose (r - j) : ℕ)

-- Pascal's rule for the correction terms; the term `j = r` of the sum of order `r + 1`
-- supplies the summand `r` of the correction term of order `r`.
private theorem hyperLeonardoCorrection_succ_succ (r n : ℕ) :
    hyperLeonardoCorrection (r + 1) (n + 1) =
      hyperLeonardoCorrection (r + 1) n + hyperLeonardoCorrection r (n + 1) := by
  have hsum : ∑ j ∈ Finset.Ico 1 (r + 1), j * (n + 1 + (r + 1) - j).choose (r + 1 - j) =
      ∑ j ∈ Finset.Ico 1 (r + 1), j * (n + (r + 1) - j).choose (r - j) +
        ∑ j ∈ Finset.Ico 1 (r + 1), j * (n + (r + 1) - j).choose (r + 1 - j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_Ico.mp hj
    rw [← mul_add, show n + 1 + (r + 1) - j = n + (r + 1) - j + 1 by omega,
      show r + 1 - j = r - j + 1 by omega, Nat.choose_succ_succ']
  have htop : ∑ j ∈ Finset.Ico 1 (r + 1), j * (n + (r + 1) - j).choose (r - j) =
      r + ∑ j ∈ Finset.Ico 1 r, j * (n + 1 + r - j).choose (r - j) := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · have hshift : ∑ j ∈ Finset.Ico 1 r, j * (n + (r + 1) - j).choose (r - j) =
          ∑ j ∈ Finset.Ico 1 r, j * (n + 1 + r - j).choose (r - j) :=
        Finset.sum_congr rfl fun j _ => by rw [show n + (r + 1) - j = n + 1 + r - j by omega]
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ r), hshift, Nat.sub_self,
        Nat.choose_zero_right, mul_one]
      ring
  have key : (n + 1 + (r + 1)).choose (r + 1) +
        ∑ j ∈ Finset.Ico 1 (r + 1), j * (n + 1 + (r + 1) - j).choose (r + 1 - j) =
      (n + (r + 1)).choose (r + 1) +
        ∑ j ∈ Finset.Ico 1 (r + 1), j * (n + (r + 1) - j).choose (r + 1 - j) +
        (r + (n + 1 + r).choose r + ∑ j ∈ Finset.Ico 1 r, j * (n + 1 + r - j).choose (r - j)) := by
    rw [hsum, htop, show n + 1 + (r + 1) = n + (r + 1) + 1 by omega, Nat.choose_succ_succ',
      show n + 1 + r = n + (r + 1) by omega]
    ring
  have hkey := congrArg (Nat.cast : ℕ → ℤ) key
  simp only [hyperLeonardoCorrection]
  push_cast at hkey ⊢
  linarith

-- The correction terms at `n = 0`: `c_{r+1}(0) = c_r(0) + r + 1`.
private theorem hyperLeonardoCorrection_succ_zero (r : ℕ) :
    hyperLeonardoCorrection (r + 1) 0 = hyperLeonardoCorrection r 0 + r + 1 := by
  have htop : ∑ j ∈ Finset.Ico 1 (r + 1), j = ∑ j ∈ Finset.Ico 1 r, j + r := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · exact Finset.sum_Ico_succ_top (by omega : 1 ≤ r) _
  simp only [hyperLeonardoCorrection, zero_add, Nat.choose_self, mul_one, htop]
  push_cast
  ring

/-- **Recurrence for the hyper-Leonardo numbers.** For every natural number $r$, the
hyper-Leonardo numbers $Le^{(r)}_n$ of order $r$ satisfy $Le^{(r)}_0 = 1$, $Le^{(r)}_1 = r + 1$
and, for every natural number $n \ge 2$,
$Le^{(r)}_n = r + Le^{(r)}_{n-1} + Le^{(r)}_{n-2} + \binom{n+r-2}{r} +
\sum_{j=1}^{r-1} j \binom{n+r-2-j}{r-j}$.

Source: Elen Viviani Pereira Spreafico and Paula Maria Machado Cruz Catarino, *A Note on
Hyper-Leonardo Numbers*, INTEGERS 26 (2026), Article A48, Proposition 2
(`integers-2026-A48-prop-2`). -/
public theorem hyperLeonardo_recurrence (r : ℕ) :
    (∀ n, hyperLeonardo r (n + 2) = r + hyperLeonardo r (n + 1) + hyperLeonardo r n +
      ((n + r).choose r : ℕ) +
        ∑ j ∈ Finset.Ico 1 r, (j * (n + r - j).choose (r - j) : ℕ)) ∧
    hyperLeonardo r 0 = 1 ∧ hyperLeonardo r 1 = r + 1 := by
  induction r with
  | zero =>
    refine ⟨fun n => ?_, rfl, rfl⟩
    simp [hyperLeonardo_zero, genLeonardo]
  | succ r ih =>
    obtain ⟨hrec, h0, h1⟩ := ih
    have ha : ∀ n, hyperLeonardo r (n + 2) =
        hyperLeonardo r (n + 1) + hyperLeonardo r n + hyperLeonardoCorrection r n := by
      intro n
      rw [hrec n, hyperLeonardoCorrection]
      ring
    have hzero : hyperLeonardo (r + 1) 0 = 1 := by
      simp [hyperLeonardo_succ, h0]
    have hinit :
        hyperLeonardo r 2 = hyperLeonardo (r + 1) 0 + hyperLeonardoCorrection (r + 1) 0 := by
      have h2 : hyperLeonardo r 2 =
          hyperLeonardo r 1 + hyperLeonardo r 0 + hyperLeonardoCorrection r 0 := ha 0
      rw [h2, h0, h1, hzero, hyperLeonardoCorrection_succ_zero]
      ring
    have hstep := hyperLeonardo_recurrence_step r (hyperLeonardoCorrection r)
      (hyperLeonardoCorrection (r + 1)) ha hinit (hyperLeonardoCorrection_succ_succ r)
    refine ⟨fun n => ?_, hzero, ?_⟩
    · rw [hstep n, hyperLeonardoCorrection]
      ring
    · have h : hyperLeonardo (r + 1) 1 = hyperLeonardo (r + 1) 0 + hyperLeonardo r 1 :=
        hyperLeonardo_succ_succ r 0
      rw [h, hzero, h1]
      push_cast
      ring

end MetaMathlibExt
