/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Motifs.GoodWord
import Mathlib.Tactic.Linarith

/-! # Exact score probabilities from downward rounding -/

@[expose] public section

namespace Cslib.Bioinformatics.Motifs.PWM

open Finset GoodWord MathlibExt.Probability.FiniteDist

variable {α : Type*} {m : ℕ} [Fintype α]

private theorem pass_of_plateau {p : α → ℝ} (hp : ∀ a, 0 < p a)
    {N : Fin m → α → ℝ} {s t : ℝ} (hst : s ≤ t) (heq : tail p N s = tail p N t)
    (x : Fin m → α) (hx : s ≤ score N x) : t ≤ score N x := by
  classical
  by_contra h
  let A := univ.filter fun u => t ≤ score N u
  let B := univ.filter fun u => s ≤ score N u
  have hsub : insert x A ⊆ B := insert_subset (mem_filter.mpr ⟨mem_univ _, hx⟩)
    fun u hu => mem_filter.mpr ⟨mem_univ _, hst.trans (mem_filter.mp hu).2⟩
  have hpos (u : Fin m → α) : 0 < bgLik p u := prod_pos fun i _ => hp (u i)
  have le := sum_le_sum_of_subset_of_nonneg (f := bgLik p) hsub fun u _ _ => (hpos u).le
  have hnot : x ∉ A := fun h' => h (mem_filter.mp h').2
  change ∑ u ∈ B, bgLik p u = ∑ u ∈ A, bgLik p u at heq
  rw [sum_insert hnot, heq] at le
  exact (lt_add_of_pos_left _ (hpos x)).not_ge le

/-- Integer entries obtained by flooring each real entry in units of the grid step `ε`. -/
noncomputable def floorEntries (M : Fin m → α → ℝ) (ε : ℝ) : Fin m → α → ℤ :=
  fun i a => ⌊M i a / ε⌋

/-- The grid matrix with each floored entry rescaled by `ε`. For `ε > 0` it rounds down. -/
noncomputable def floorGrid (M : Fin m → α → ℝ) (ε : ℝ) : Fin m → α → ℝ :=
  fun i a => ε * floorEntries M ε i a

variable [Nonempty α]

/-- Sum of the largest losses in each column on replacing `M` by its floor grid. -/
noncomputable def gridError (M : Fin m → α → ℝ) (ε : ℝ) : ℝ :=
  best (fun i a => M i a - floorGrid M ε i a) univ

private theorem score_loss (M : Fin m → α → ℝ) {ε : ℝ} (hε : 0 < ε) (x : Fin m → α) :
    0 ≤ score M x - score (floorGrid M ε) x ∧
    score M x - score (floorGrid M ε) x ≤ gridError M ε := by
  rw [score, score, ← sum_sub_distrib]
  constructor
  · refine sum_nonneg fun i _ => sub_nonneg.mpr ?_
    rw [floorGrid, mul_comm]
    exact (le_div_iff₀ hε).mp (Int.floor_le _)
  · exact sum_le_sum fun i _ => le_sup' (fun a => M i a - floorGrid M ε i a) (mem_univ _)

omit [Nonempty α] in
private theorem tail_le_of_pass {p : α → ℝ} (hp : IsDist p) {M N : Fin m → α → ℝ}
    {s t : ℝ} (h : ∀ u, s ≤ score M u → t ≤ score N u) : tail p M s ≤ tail p N t := by
  apply sum_le_sum_of_subset_of_nonneg
  · exact fun u hu => mem_filter.mpr ⟨mem_univ _, h u (mem_filter.mp hu).2⟩
  · exact fun u _ _ => prod_nonneg fun i _ => hp.1 (u i)

/-- **Plateau criterion for exact p-values from rounded matrices.** Let `p` be a probability
law on the finite nonempty alphabet and draw the letters independently. For any real matrix
`M` of width `m`, including width zero, the following hold.

* At every positive step the score loss of every word lies between zero and `gridError`.
* Suppose each letter has positive probability. Let `N' ≤ N ≤ M` in word scores, with losses
  from `M` bounded by `E'` and `E` respectively. If the tails of `N` at `a-E` and `a` agree,
  and those of `N'` at `b-E'` and `b` agree, then `N` and `M` agree on membership in `[a,b)`
  and its mass for `a ≤ b`.
* At a lower plateau of the floor grid, the true tail equals the grid tail and the integer
  p-value at the ceiling of the rescaled threshold, even with zero-probability letters.
* Adding successive certified tail differences at adjoining cuts preserves the exact tail.
  This does not assert that refinement always finds a plateau.

Source: H. Touzet and J.-S. Varré, *Efficient and accurate P-value computation for Position
Weight Matrices*, Algorithms for Molecular Biology 2 (2007), 15, Definition 3 and Lemmas 8–11
(not read; unverified). -/
theorem plateauCriterion (M : Fin m → α → ℝ) {p : α → ℝ} (hp : IsDist p) :
    (∀ ε : ℝ, 0 < ε → 0 ≤ gridError M ε ∧ ∀ x,
      0 ≤ score M x - score (floorGrid M ε) x ∧
      score M x - score (floorGrid M ε) x ≤ gridError M ε) ∧
    ((∀ a, 0 < p a) → ∀ (N N' : Fin m → α → ℝ) (E E' a b : ℝ),
      0 ≤ E → 0 ≤ E' → a ≤ b →
      (∀ u, score N u ≤ score M u ∧ score M u ≤ score N u + E) →
      (∀ u, score N' u ≤ score N u ∧ score M u ≤ score N' u + E') →
      tail p N (a - E) = tail p N a → tail p N' (b - E') = tail p N' b →
      (∀ u, (a ≤ score N u ∧ score N u < b) ↔ (a ≤ score M u ∧ score M u < b)) ∧
      tail p M a - tail p M b = tail p N a - tail p N b) ∧
    (∀ ε a : ℝ, 0 < ε →
      tail p (floorGrid M ε) (a - gridError M ε) = tail p (floorGrid M ε) a →
      tail p M a = tail p (floorGrid M ε) a ∧
      tail p M a = pValue p (floorEntries M ε) ⌈a / ε⌉) ∧
    (∀ (k : ℕ) (a b w : Fin (k + 1) → ℝ), (∀ j : Fin k, a j.succ = b j.castSucc) →
      (∀ j, w j = tail p M (b j) - tail p M (a j)) →
      tail p M (a 0) + ∑ j, w j = tail p M (b (Fin.last k))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε hε
    have h := score_loss M hε (fun _ => Classical.arbitrary α)
    exact ⟨h.1.trans h.2, score_loss M hε⟩
  · intro hpos N N' E E' a b hE hE' _ hN hN' ha hb
    have lower (u) : a ≤ score M u → a ≤ score N u := fun hu =>
      pass_of_plateau hpos (sub_le_self a hE) ha u (sub_le_iff_le_add.mpr (hu.trans (hN u).2))
    have upper (u) : b ≤ score M u → b ≤ score N u := fun hu =>
      (pass_of_plateau hpos (sub_le_self b hE') hb u
        (sub_le_iff_le_add.mpr (hu.trans (hN' u).2))).trans (hN' u).1
    have raise (t : ℝ) (u) : t ≤ score N u → t ≤ score M u := fun hu => hu.trans (hN u).1
    refine ⟨fun u => ⟨fun h => ⟨raise a u h.1, lt_of_not_ge (h.2.not_ge ∘ upper u)⟩,
      fun h => ⟨lower u h.1, (hN u).1.trans_lt h.2⟩⟩, ?_⟩
    exact congrArg₂ (· - ·) (le_antisymm (tail_le_of_pass hp lower) (tail_le_of_pass hp (raise a)))
      (le_antisymm (tail_le_of_pass hp upper) (tail_le_of_pass hp (raise b)))
  · intro ε a hε heq
    have h : tail p M a = tail p (floorGrid M ε) a := by
      refine le_antisymm (le_trans ?_ heq.le) (tail_le_of_pass hp fun u hu =>
        hu.trans (sub_nonneg.mp (score_loss M hε u).1))
      refine tail_le_of_pass hp fun u hu => ?_
      linarith [(score_loss M hε u).2]
    refine ⟨h, h.trans ?_⟩
    rw [tail, pValue_eq]
    congr 1
    ext u
    simp only [mem_filter, mem_univ, true_and, score, floorGrid, ← sum_mul, Int.ceil_le,
      Int.cast_sum, div_le_iff₀ hε, mul_comm ε]
  · intro k a b w hadj hw
    rw [sum_congr rfl (fun j _ => hw j), sum_sub_distrib,
      Fin.sum_univ_castSucc (fun j => tail p M (b j)), Fin.sum_univ_succ (fun j => tail p M (a j))]
    simp only [hadj]
    abel

end Cslib.Bioinformatics.Motifs.PWM
