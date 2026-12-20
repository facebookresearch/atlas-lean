/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Hastad.Game
public import CSLibExt.Complexity.Hastad.ParallelRepetition.IGame
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Parallel repetition of projection games

The value of the `k`-fold parallel repetition of a projection game whose value is at most
`1 - γ` tends to `0` as `k` grows, uniformly over games.

The proof follows the analytic approach of Dinur and Steurer with weaker constants: a game of
value at most `v ∈ [0, 1]` multiplies the collision value of any game it is paired with by at most
`1 - (1 - v)² / 16` (see `ParallelRepetition.ProjGame.coll_prod_le`), so the collision value of
`G.pow k` is at most `(1 - (1 - v)² / 16)^k`, and the value is at most its square root.

Source: I. Dinur and D. Steurer, "Analytical approach to parallel repetition", arXiv:1305.1979v3
(2014; STOC 2014), Theorem 1.1 (for projection games, `val(G^k) ≤ (2 √v / (1 + v))^(k/2)` when
`val(G) ≤ v`) and Corollary 1.2; R. Raz, "A parallel repetition theorem", SIAM Journal on
Computing 27 (1998), 763-803.
-/

@[expose] public section

namespace Cslib.Complexity.Hastad

open ParallelRepetition

namespace IGame

/-- **Parallel repetition drives the value of projection games to zero.** For all `γ > 0` and
`η > 0` there is `k` such that every well-formed projection game of value at most `1 - γ` has a
`k`-fold parallel repetition of value at most `η`.

Source: I. Dinur and D. Steurer, "Analytical approach to parallel repetition", arXiv:1305.1979v3
(2014; STOC 2014), Theorem 1.1 and Corollary 1.2. -/
theorem exists_pow_valueAtMost (γ η : ℝ) (hγ : 0 < γ) (hη : 0 < η) :
    ∃ k : ℕ, ∀ G : IGame, G.WellFormed → G.ValueAtMost (1 - γ) → (G.pow k).ValueAtMost η := by
  set g := min γ 1 with hg
  have hg0 : 0 < g := lt_min hγ one_pos
  have hg1 : g ≤ 1 := min_le_right _ _
  set F := 1 - (1 - (1 - g)) ^ 2 / 16 with hFdef
  have hF0 : 0 < F := by rw [hFdef]; nlinarith
  have hF1 : F < 1 := by rw [hFdef]; nlinarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (pow_pos hη 2) hF1
  refine ⟨k, fun G hG hval => ?_⟩
  have hval' : G.ValueAtMost (1 - g) := fun σ τ =>
    (hval σ τ).trans (mul_le_mul_of_nonneg_right (by linarith [min_le_left γ 1])
      (Nat.cast_nonneg _))
  have hpow : ∀ n, (G.pow n).CollLe (F ^ n) := by
    intro n
    induction n with
    | zero => simpa using collLe_one (G.pow 0)
    | succ n ih =>
      rw [pow_succ, mul_comm]
      exact collLe_prod G (G.pow n) (pow_wellFormed G hG n) (by linarith) (by linarith) hval'
        (pow_pos hF0 n) ih
  intro σ τ
  rw [passCount_eq]
  have h1 := (G.pow k).toPG.sq_pass_le σ τ
  have h2 := hpow k (fun u a => if a = σ u then 1 else 0)
    (fun u a => by split_ifs <;> norm_num) (fun u => by simp)
  have hm : (0 : ℝ) ≤ (Fintype.card (Fin (G.pow k).edges.length) : ℝ) := Nat.cast_nonneg _
  rw [Fintype.card_fin] at h1 hm
  have h3 : (G.pow k).toPG.pass σ τ ^ 2 ≤ (η * (G.pow k).edges.length) ^ 2 := by
    calc _ ≤ ((G.pow k).edges.length : ℝ) ^ 2 * F ^ k :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ ≤ ((G.pow k).edges.length : ℝ) ^ 2 * η ^ 2 :=
          mul_le_mul_of_nonneg_left hk.le (by positivity)
      _ = _ := by ring
  have hp0 : 0 ≤ (G.pow k).toPG.pass σ τ :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  exact (pow_le_pow_iff_left₀ hp0 (by positivity) two_ne_zero).1 h3

end IGame

end Cslib.Complexity.Hastad
