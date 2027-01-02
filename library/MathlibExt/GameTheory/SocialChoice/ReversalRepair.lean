/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-! # Minimum uniform change to reversal-balanced positional weights -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ReversalRepair
open Finset

/-- **Reversal-balanced rank weights.** On $n+1$ ordered ranks write $i^*=n-i$. A score
vector is balanced at $K$ if $x_i+x_{i^*}=K$ for every rank. A scoring ballot plus its
reversal then contributes the same score to every candidate. Here the object to repair is
the rank-weight vector itself, not a particular election or its winner.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 13.9, p. 231, asks which methods have
reversal symmetry. The constant pair-sum repair constraint is defined here. -/
def Balanced {n : ℕ} (x : Fin (n + 1) → ℝ) (K : ℝ) := ∀ i, x i + x i.rev=K

private theorem adjust {n : ℕ} (a : Fin (n + 1) → ℝ) (mono : Antitone a) (K : ℝ) :
    let x := fun i => (a i + K - a i.rev) / 2; Antitone x ∧ Balanced x K ∧
      ∀ i, |x i - a i| = |(a i + a i.rev) - K|/2 := by
  intro x; refine ⟨?_, ?_, ?_⟩
  · intro i j le; dsimp [x]; linarith [mono le, mono (Fin.rev_le_rev.mpr le)]
  · intro i; dsimp [x]; rw [Fin.rev_rev]; ring
  · intro i; dsimp [x]; rw [show (a i + K - a i.rev) / 2 - a i = -((a i + a i.rev) - K) / 2 by ring,
      abs_div, abs_neg]; norm_num

private theorem box {n : ℕ} (a x : Fin (n + 1) → ℝ) (K e : ℝ) (bal : Balanced x K)
    (fit : ∀ i, |x i - a i| ≤ e) (i : Fin (n + 1)) : |(a i + a i.rev) - K| ≤ 2 * e := by
  have u := abs_le.mp (fit i); have v := abs_le.mp (fit i.rev); rw [abs_le]
  constructor <;> linarith [bal i]

/-- **Optimal uniform repair with free normalization.** For a nonincreasing finite score
vector let $L,H$ be the smallest and largest reversed-pair sums $a_i+a_{i^*}$. The least
possible maximum coordinate change to a nonincreasing balanced vector is $(H-L)/4$.
It is attained with common pair sum $(H+L)/2$. In particular no asymmetry between distinct
pairs can be removed at smaller uniform cost by adjusting the endpoints or the score origin.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 13.9, p. 231, concerns reversal symmetry.
The free-normalization uniform distance and attaining scores are proved here. -/
theorem free {n : ℕ} (a : Fin (n + 1) → ℝ) (mono : Antitone a) :
    let S := fun i => a i + a i.rev; let H := univ.sup' univ_nonempty S
    let L := univ.inf' univ_nonempty S
    IsLeast {e : ℝ | ∃ x K, Antitone x ∧ Balanced x K ∧ ∀ i, |x i - a i| ≤ e} ((H - L) / 4) := by
  intro S H L; let K := (H + L) / 2; let x := fun i => (a i + K - a i.rev) / 2
  obtain ⟨m, b, err⟩ := adjust a mono K
  obtain ⟨h, _, high⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty S
  obtain ⟨l, _, low⟩ := exists_mem_eq_inf' (s := univ) univ_nonempty S
  change H=S h at high; change L=S l at low
  constructor
  · refine ⟨x, K, m, b, fun i => ?_⟩; rw [err i]; change |S i - K|/2 ≤ _
    have u : S i ≤ H := le_sup' S (mem_univ _); have v : L ≤ S i := inf'_le S (mem_univ _)
    dsimp [K]; rw [div_le_iff₀ (by norm_num), abs_le]; constructor <;> linarith
  · rintro e ⟨y, k, _, bal, fit⟩; have u := abs_le.mp (box a y k e bal fit h)
    have v := abs_le.mp (box a y k e bal fit l); dsimp [S] at high low; linarith

/-- **Repair when the top and bottom scores are fixed.** Preserve $a_0$ and $a_n$ exactly,
so that the common sum must be $K=a_0+a_n$. The least uniform error is half the largest
$|a_i+a_{i^*}-K|$. The repaired sequence remains nonincreasing, including at ties, and each
opposite pair can share its discrepancy equally. The statement includes a single rank.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 13.9, p. 231, asks about voting rules.
The endpoint-constrained repair radius is proved here. -/
theorem fixed {n : ℕ} (a : Fin (n + 1) → ℝ) (mono : Antitone a) : let K := a 0 + a (Fin.last n)
    let err := fun i => |a i + a i.rev - K|; let E := univ.sup' univ_nonempty err
    IsLeast {e : ℝ | ∃ (x : Fin (n + 1) → ℝ) (s : ℝ), Antitone x ∧ Balanced x s ∧
      x 0=a 0 ∧ x (Fin.last n)=a (Fin.last n) ∧ ∀ i, |x i - a i| ≤ e} (E / 2) := by
  intro K err E; let x := fun i => (a i + K - a i.rev) / 2
  obtain ⟨m, b, d⟩ := adjust a mono K
  constructor
  · refine ⟨x, K, m, b, ?_, ?_, ?_⟩
    · dsimp [x, K]; rw [Fin.rev_zero]; ring
    · dsimp [x, K]; rw [Fin.rev_last]; ring
    · intro i; rw [d i]; apply div_le_div_of_nonneg_right _ (by norm_num)
      exact le_sup' err (mem_univ i)
  · rintro e ⟨y, s, _, bal, z, h, fit⟩; have k := bal 0; rw [Fin.rev_zero, z, h] at k
    have hi : E ≤ 2 * e := by
      apply sup'_le; intro i _; change |a i + a i.rev - K| ≤ _
      rw [show K=s from k]; exact box a y s e bal fit i
    linarith

end MathlibExt.GameTheory.ReversalRepair
