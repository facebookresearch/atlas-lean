/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.ChargeAssembly
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! An unconditional union bound for a sandwich required only on a surviving-root event.
The proof never divides by the probability of that event. -/

@[expose] public section

namespace FourFiveColouring

namespace SurvivalAccounting

open Finset HistoryUnion

private theorem cover {Ω ι : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (S : Finset ι) (A : Ω → Prop) (B : ι → Ω → Prop) (p : ι → ℝ)
    (hit : ∀ ω, A ω → ∃ i ∈ S, B i ω) (probs : ∀ i ∈ S, mass w (B i) ≤ p i) :
    mass w A ≤ ∑ i ∈ S, p i := by
  classical
  calc
    _ ≤ ∑ ω, ∑ i ∈ S, if B i ω then w ω else 0 := by
      unfold mass
      apply sum_le_sum
      intro ω _
      have nn (i : ι) : 0 ≤ (if B i ω then w ω else 0) := by split <;> first | exact hw ω | rfl
      split
      · rename_i ha
        obtain ⟨i,hi,hb⟩ := hit ω ha
        exact (ite_eq_left (t := w ω) (e := 0) hb).symm.le.trans
          (single_le_sum (fun j _ => nn j) hi)
      · exact sum_nonneg fun i _ => nn i
    _ = ∑ i ∈ S, mass w (B i) := sum_comm
    _ ≤ _ := sum_le_sum probs

/-- **Combining one linear fluctuation and six corrections.** On a guard event suppose $u\leq
Y+X+Z+H_3+H_4$ and $Y+X\leq u+Q+R_2+R_3+R_4$. For nonnegative finite sample weights, bound the
deviation of $X$ from $\mu$ at radius $t$ by mass $p$, and each of the six upper tails of
$Q,R_k,H_k$ at their respective cutoffs by $\varepsilon$. Except on guard-event mass at most
$p+6\varepsilon$, $Y+Z$ is at least $u-\mu-t$ less the two higher cutoffs and $Y$ is at most
$u-\mu+t$ plus the double-hit and three rejection cutoffs.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem combine {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (keep : Ω → Prop) (Y X Z Q : Ω → ℝ) (R H : ℕ → Ω → ℝ) (u μ t δ prob eps : ℝ)
    (rc hc : ℕ → ℝ)
    (lo : ∀ ω, keep ω → u ≤ Y ω + X ω + Z ω + ∑ k ∈ ({3,4} : Finset ℕ), H k ω)
    (up : ∀ ω, keep ω → Y ω + X ω ≤ u + Q ω + ∑ k ∈ ({2,3,4} : Finset ℕ), R k ω)
    (lin : mass w (fun ω => t ≤ |X ω - μ|) ≤ prob)
    (dbl : mass w (fun ω => δ ≤ Q ω) ≤ eps)
    (rej : ∀ k ∈ ({2,3,4} : Finset ℕ), mass w (fun ω => rc k ≤ R k ω) ≤ eps)
    (extra : ∀ k ∈ ({3,4} : Finset ℕ), mass w (fun ω => hc k ≤ H k ω) ≤ eps) :
    mass w (fun ω => keep ω ∧ (Y ω + Z ω < u - μ - t - ∑ k ∈ ({3,4} : Finset ℕ), hc k ∨
      u - μ + t + δ + (∑ k ∈ ({2,3,4} : Finset ℕ), rc k) < Y ω)) ≤ prob + 6 * eps := by
  classical
  let S : Finset ℕ := {0,1,2,3,4,5,6}
  let bad (i : ℕ) (ω : Ω) := if i = 0 then t ≤ |X ω - μ| else if i = 1 then δ ≤ Q ω
    else if i ≤ 4 then rc i ≤ R i ω else hc (i - 2) ≤ H (i - 2) ω
  let p (i : ℕ) := if i = 0 then prob else eps
  have bounds (i : ℕ) (hi : i ∈ S) : mass w (bad i) ≤ p i := by
    simp only [S,mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [bad,p] using lin
    · simpa [bad,p] using dbl
    · simpa [bad,p] using rej 2 (by decide)
    · simpa [bad,p] using rej 3 (by decide)
    · simpa [bad,p] using rej 4 (by decide)
    · simpa [bad,p] using extra 3 (by decide)
    · simpa [bad,p] using extra 4 (by decide)
  refine (cover w hw S _ bad p ?_ bounds).trans_eq (by norm_num [S,p,sum_insert]; ring)
  rintro ω ⟨hh,hbad⟩
  by_contra! h
  have hl : |X ω - μ| < t := lt_of_not_ge (h 0 (by decide))
  have hq : Q ω < δ := lt_of_not_ge (h 1 (by decide))
  have rr (k : ℕ) (hk : k ∈ ({2,3,4} : Finset ℕ)) : R k ω ≤ rc k := by
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact (lt_of_not_ge (h 2 (by decide))).le
    · exact (lt_of_not_ge (h 3 (by decide))).le
    · exact (lt_of_not_ge (h 4 (by decide))).le
  have gg (k : ℕ) (hk : k ∈ ({3,4} : Finset ℕ)) : H k ω ≤ hc k := by
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact (lt_of_not_ge (h 5 (by decide))).le
    · exact (lt_of_not_ge (h 6 (by decide))).le
  obtain ⟨hxl,hxu⟩ := abs_lt.mp hl
  rcases hbad with hb | hb
  · linarith only [lo ω hh,sum_le_sum gg,hb,hxu]
  · linarith only [up ω hh,sum_le_sum rr,hq,hb,hxl]

end SurvivalAccounting

end FourFiveColouring
