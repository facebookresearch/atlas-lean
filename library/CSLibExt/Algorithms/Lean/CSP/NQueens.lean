/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.NQueensCompletionMemNP
import Mathlib.Tactic

/-!
# Placing n queens that do not attack each other on an n × n board

$n$ queens can be placed on an $n \times n$ board, no two attacking each other along a column, a row
or a diagonal, exactly when $n \ne 2$ and $n \ne 3$; for $n = 0$ the board is empty. For every
$n \ge 4$ an explicit placement does it, with one queen in each row, in three cases: $n$ even with
$n \bmod 6 \ne 2$, $n$ even with $n \bmod 6 = 2$, and $n$ odd, which adds a corner queen to the
placement for $n - 1$.

* `column`: the explicit placement, row by row.
* `column_spec`: for $n \ge 4$, its queens stay on the board and no two of them attack each other.
* `exists_iff`: $n$ queens, no two attacking each other, exist exactly for $n \ne 2, 3$.

**Reading.** For $n = 6$ the placement puts the queens of the rows $0$ to $5$ in the columns
$1, 3, 5, 0, 2, 4$, and for $n = 8$ the queens of the rows $0$ to $7$ in the columns
$3, 5, 7, 1, 6, 0, 2, 4$ (tests).

Two queens attack each other in the sense of `Attacks` of the N-QUEENS COMPLETION problem.

## References

* E. Pauls, *Das Maximalproblem der Damen auf dem Schachbrete*, Deutsche Schachzeitung 29 (1874),
  129–134 and 257–267.
* E. J. Hoffman, J. C. Loessi and R. C. Moore, *Constructions for the solution of the m queens
  problem*, Mathematics Magazine 42 (1969), 66–72.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.NQueens

open MetaMathlibExt.Complexity.NPComplete.NQueensCompletion

/-- **The placement of queens for an even board size $n \ge 4$.** For natural numbers $n$ and $r$, with
$m = \lfloor n/2 \rfloor$, the column of the queen of row $r$, the rows and columns of the board being
numbered from $0$ to $n - 1$:

* if $n \bmod 6 \ne 2$: $2r + 1$ if $r < m$, and $2(r - m)$ otherwise;
* if $n \bmod 6 = 2$: $v_r$ if $r < m$, and $n - 1 - v_{n-1-r}$ otherwise, where $v_s$ is
  $2s + m - 1$ reduced by $n$ when it is at least $n$.

Subtraction is that of the natural numbers.

Source: in substance, the placements of E. J. Hoffman, J. C. Loessi and R. C. Moore, *Constructions
for the solution of the m queens problem*, Mathematics Magazine 42 (1969), 66–72. -/
def evenColumn (n r : ℕ) : ℕ :=
  if n % 6 = 2 then
    if r < n / 2 then
      (if 2 * r + n / 2 - 1 < n then 2 * r + n / 2 - 1 else 2 * r + n / 2 - 1 - n)
    else
      n - 1 - (if 2 * (n - 1 - r) + n / 2 - 1 < n then 2 * (n - 1 - r) + n / 2 - 1
        else 2 * (n - 1 - r) + n / 2 - 1 - n)
  else
    if r < n / 2 then 2 * r + 1 else 2 * (r - n / 2)

-- The placement for an even size stays on the board.
private lemma evenColumn_lt {n r : ℕ} (he : n % 2 = 0) (hn : 4 ≤ n) (hr : r < n) :
    evenColumn n r < n := by
  unfold evenColumn; split_ifs <;> omega

-- The placement for an even size has no queen on the diagonal `c = r`.
private lemma evenColumn_ne_self {n r : ℕ} (he : n % 2 = 0) (hn : 4 ≤ n) (hr : r < n) :
    evenColumn n r ≠ r := by
  unfold evenColumn; split_ifs <;> omega

-- Two queens of the placement for an even size share no column and no diagonal.
private lemma evenColumn_spec {n r r' : ℕ} (he : n % 2 = 0) (hn : 4 ≤ n) (hr : r < n) (hr' : r' < n)
    (h : r ≠ r') :
    evenColumn n r ≠ evenColumn n r' ∧ evenColumn n r + r ≠ evenColumn n r' + r' ∧
      evenColumn n r + r' ≠ evenColumn n r' + r := by
  unfold evenColumn; split_ifs <;> omega

/-- **An explicit placement of $n \ge 4$ queens.** For natural numbers $n$ and $r$, with
$m = \lfloor n/2 \rfloor$, the column of the queen of row $r$, the rows and columns of the board being
numbered from $0$ to $n - 1$:

* for $n$ even with $n \bmod 6 \ne 2$: $2r + 1$ if $r < m$, and $2(r - m)$ otherwise;
* for $n$ even with $n \bmod 6 = 2$: $v_r$ if $r < m$, and $n - 1 - v_{n-1-r}$ otherwise, where
  $v_s$ is $2s + m - 1$ reduced by $n$ when it is at least $n$;
* for $n$ odd: the placement for $n - 1$ on the rows $r < n - 1$, and $n - 1$ on the row $n - 1$.

Subtraction is that of the natural numbers.

Source: in substance, the placements of E. J. Hoffman, J. C. Loessi and R. C. Moore, *Constructions
for the solution of the m queens problem*, Mathematics Magazine 42 (1969), 66–72. -/
def column (n r : ℕ) : ℕ :=
  if n % 2 = 0 then evenColumn n r else if r = n - 1 then n - 1 else evenColumn (n - 1) r

-- The queen of row `r` and the queen of row `r'` of the placement attack each other only if
-- they share a column, a sum or a difference.
private lemma not_attacks_iff {c c' r r' : ℕ} (h : r ≠ r') :
    ¬ Attacks (c, r) (c', r') ↔ c ≠ c' ∧ c + r ≠ c' + r' ∧ c + r' ≠ c' + r := by
  unfold Attacks
  constructor
  · intro ha
    refine ⟨fun e => ha ⟨by simp [h], Or.inl e⟩, fun e => ha ⟨by simp [h], Or.inr (Or.inr
      (Or.inl e))⟩, fun e => ha ⟨by simp [h], Or.inr (Or.inr (Or.inr (by push_cast; omega)))⟩⟩
  · rintro ⟨h1, h2, h3⟩ ⟨-, h4 | h4 | h4 | h4⟩
    · exact h1 h4
    · exact h h4
    · exact h2 h4
    · exact h3 (by omega)

/-- **For $n \ge 4$, the explicit placement puts $n$ queens on the $n \times n$ board, no two
attacking each other.** For every natural number $n \ge 4$, the queens at column $c(r)$ of the
explicit placement and row $r$, for the rows $r < n$, have columns below $n$, and no two of them on
different rows share a column or a diagonal.

Source: in substance, E. J. Hoffman, J. C. Loessi and R. C. Moore, *Constructions for the solution
of the m queens problem*, Mathematics Magazine 42 (1969), 66–72. -/
theorem column_spec {n : ℕ} (hn : 4 ≤ n) :
    (∀ r < n, column n r < n) ∧
      (∀ r < n, ∀ r' < n, r ≠ r' → ¬ Attacks (column n r, r) (column n r', r')) := by
  refine ⟨fun r hr => ?_, fun r hr r' hr' h => (not_attacks_iff h).2 ?_⟩
  · unfold column
    split_ifs with he h1
    · exact evenColumn_lt he hn hr
    · omega
    · have := evenColumn_lt (n := n - 1) (r := r) (by omega) (by omega) (by omega)
      omega
  · unfold column
    split_ifs with he h1 h2 h2
    · exact evenColumn_spec he hn hr hr' h
    · omega
    · have := evenColumn_lt (n := n - 1) (r := r') (by omega) (by omega) (by omega)
      have := evenColumn_ne_self (n := n - 1) (r := r') (by omega) (by omega) (by omega)
      omega
    · have := evenColumn_lt (n := n - 1) (r := r) (by omega) (by omega) (by omega)
      have := evenColumn_ne_self (n := n - 1) (r := r) (by omega) (by omega) (by omega)
      omega
    · exact evenColumn_spec (by omega) (by omega) (by omega) (by omega) h

/-- **$n$ queens on an $n \times n$ board, no two attacking each other, exist exactly for
$n \ne 2, 3$.** For every natural number $n$, there is a set of $n$ squares $(c, r)$ with $c < n$
and $r < n$, no two of which share a column, a row or a diagonal, if and only if $n \ne 2$ and
$n \ne 3$. For $n = 0$ the set is empty.

Source: in substance, E. Pauls, *Das Maximalproblem der Damen auf dem Schachbrete*, Deutsche
Schachzeitung 29 (1874), 129–134 and 257–267, and E. J. Hoffman, J. C. Loessi and R. C. Moore,
*Constructions for the solution of the m queens problem*, Mathematics Magazine 42 (1969), 66–72. -/
theorem exists_iff (n : ℕ) :
    (∃ S : Finset (ℕ × ℕ), S.card = n ∧ (∀ q ∈ S, q.1 < n ∧ q.2 < n) ∧
      ∀ q ∈ S, ∀ q' ∈ S, ¬ Attacks q q') ↔ n ≠ 2 ∧ n ≠ 3 := by
  constructor
  · rintro ⟨S, hcard, hfit, hS⟩
    have hsub : S ⊆ (Finset.range n) ×ˢ (Finset.range n) := fun q hq => by
      simpa using hfit q hq
    -- on the boards of sizes 2 and 3, every set of `n` queens has two that attack each other
    have h2 : ∀ S ∈ ((Finset.range 2) ×ˢ (Finset.range 2)).powerset, S.card = 2 →
        ∃ q ∈ S, ∃ q' ∈ S, Attacks q q' := by
      unfold Attacks; decide +kernel
    have h3 : ∀ S ∈ ((Finset.range 3) ×ˢ (Finset.range 3)).powerset, S.card = 3 →
        ∃ q ∈ S, ∃ q' ∈ S, Attacks q q' := by
      unfold Attacks; decide +kernel
    constructor <;> rintro rfl
    · obtain ⟨q, hq, q', hq', ha⟩ := h2 S (Finset.mem_powerset.2 hsub) hcard
      exact hS q hq q' hq' ha
    · obtain ⟨q, hq, q', hq', ha⟩ := h3 S (Finset.mem_powerset.2 hsub) hcard
      exact hS q hq q' hq' ha
  · rintro ⟨h2, h3⟩
    rcases Nat.lt_or_ge n 4 with h | h
    · interval_cases n
      · exact ⟨∅, by simp⟩
      · refine ⟨{(0, 0)}, by simp, by simp, ?_⟩
        simp [Attacks]
      · omega
      · omega
    · refine ⟨(Finset.range n).image fun r => (column n r, r), ?_, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ fun r r' e => (Prod.ext_iff.1 e).2, Finset.card_range]
      · simp only [Finset.mem_image, Finset.mem_range]
        rintro _ ⟨r, hr, rfl⟩
        exact ⟨(column_spec h).1 r hr, hr⟩
      · simp only [Finset.mem_image, Finset.mem_range]
        rintro _ ⟨r, hr, rfl⟩ _ ⟨r', hr', rfl⟩
        rcases eq_or_ne r r' with rfl | hne
        · exact fun ha => ha.1 rfl
        · exact (column_spec h).2 r hr r' hr' hne

end Cslib.Algorithms.Lean.NQueens
