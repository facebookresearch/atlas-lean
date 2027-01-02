/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Stock
public import MathlibExt.GraphTheory.HamiltonCyclePacking.HitSupply

import MathlibExt.GraphTheory.HamiltonCyclePacking.DenseRange
import MathlibExt.GraphTheory.HamiltonCyclePacking.BalancedSubset
import MathlibExt.GraphTheory.HamiltonCyclePacking.SparseUpper
import MathlibExt.GraphTheory.HamiltonCyclePacking.Thinning
import Mathlib.Tactic

/-!
# Finding stocks of all required sizes in a random host
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

variable {n : ℕ} {p D δ ε : ℝ}

private theorem stock_cuts {P : Finset (Sym2 (Fin n))} (hp : P ⊆ completeBoard n)
    (hn : 0 < n) (hd : 0 < D) (hε : 2 ≤ ε * n)
    (hc : ∀ A C : Finset (Fin n), |(#(P ∩ incPairs A C) : ℝ) -
      D / n * #(completeBoard n ∩ incPairs A C)| < ε * D * n / 4) (A C : Finset (Fin n)) :
    |(pairCount (fun x y => s(x, y) ∈ P) A C : ℝ) - D / n * #A * #C| ≤ ε * D * n := by
  let G := completeBoard n
  have hne : (0 : ℝ) < n := by exact_mod_cast hn
  have hu : (pairCount (fun x y => s(x, y) ∈ G) A C : ℝ) ≤ (#A : ℝ) * #C := by
    exact_mod_cast pairCount_le_card _ A C
  have hl : (#A : ℝ) * #C ≤ (pairCount (fun x y => s(x, y) ∈ G) A C : ℝ) + n := by
    exact_mod_cast card_le_pairCount_add (Q := fun x y => s(x, y) ∈ G)
      (fun _ _ h => mem_completeBoard.mpr h) A C
  have h1 := mul_le_mul_of_nonneg_left hu (show 0 ≤ D / n by positivity)
  have h2 := mul_le_mul_of_nonneg_left hl (show 0 ≤ D / n by positivity)
  rw [mul_add, div_mul_cancel₀ D hne.ne'] at h2
  have hnd : ∀ e ∈ G, ¬ e.IsDiag := fun _ he => not_isDiag_of_mem_completeBoard he
  rw [pairCount_eq_inc hnd] at h1 h2
  rw [pairCount_eq_inc (fun _ he => hnd _ (hp he))]
  unfold G at h1 h2
  push_cast at h1 h2 ⊢
  have h3 := abs_lt.mp (hc A C)
  have h4 := abs_lt.mp (hc C A)
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left hε hd.le]

/-- For `n ≥ 100` and `0 < D ≤ n`, under the stated size and concentration bounds on `ε`, `D` and
`δ`, a random board subset at rate `D / n` fails `Stock` with probability at most
`1 / n³ + 1 / n⁴ + exp (-n)`. -/
theorem pr_not_stock (hn : 100 ≤ n) (hd : 0 < D) (hdn : D ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hεn : 2 ≤ ε * n) (hεd : 512 ≤ ε ^ 2 * D) (hL : 16 * Real.log n ≤ D)
    (hD : 8 * √(D * Real.log n) + 2 ≤ D / 1000) (hlog : 1 ≤ Real.log D)
    (hδ : 100 * Real.log D ≤ δ * D) :
    pr (completeBoard n) (D / n) (fun P => ¬ Stock P D δ ε) ≤
      1 / (n : ℝ) ^ 3 + (1 / (n : ℝ) ^ 4 + Real.exp (-(n : ℝ))) := by
  classical
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hne : (0 : ℝ) < n := by linarith
  have h0 : 0 < D / n := by positivity
  have h1 := (div_le_one hne).mpr hdn
  have he : D / n * n = D := div_mul_cancel₀ _ hne.ne'
  have h2 := pr_degree_general hn h0.le h1 (.inl rfl) (by rwa [he])
  rw [he] at h2
  have h3 := pr_not_upper_sparse_le (n := n) (by omega) h0.le h1 hlog
    (by rw [he, Real.exp_log hd]) hδ
  have h4 := pr_inc_pairs_le (n := n) (E := completeBoard n) 1 h0.le h1
    (show 0 < D * n by positivity) (by
      calc D / n * #(completeBoard n) ≤ D / n * (n : ℝ) ^ 2 := by
            gcongr; exact card_completeBoard_le n
        _ = _ := by field_simp) (show 0 < ε * D * n / 4 by positivity)
    (by linarith [mul_le_mul_of_nonneg_right hε1 (mul_pos hd hne).le, mul_pos hd hne]) (by
      have he' : (ε * D * n / 4) ^ 2 / (4 * (D * n)) = ε ^ 2 * D * n / 64 := by field_simp; ring
      rw [he']; push_cast; linarith [mul_le_mul_of_nonneg_right hεd hne.le])
  rw [Nat.cast_one, one_mul] at h4
  refine le_trans (pr_mono h0.le h1 ?_) (pr_or_le_add h0.le h1 h2 (pr_or_le_add h0.le h1 h3 h4))
  intro P hp hno
  by_contra! hf
  apply hno
  refine ⟨fun v => ?_, ?_, stock_cuts hp (by omega) hd hεn ?_⟩
  · have h := hf.1 v
    linarith
  · rw [show 8 * D / n = 8 * (D / n) by ring]; exact hf.2.1
  · exact hf.2.2

/-- Given the scale and probability bounds, the probability that a random host lacks a stock at
some scale indexed by `I` is at most `#I * b`. -/
theorem pr_no_stocks {ι : Type*} (I : Finset ι) (D : ι → ℝ) (h0 : 0 < p) (h1 : p ≤ 1)
    (hn : 0 < n) (hD : ∀ i ∈ I, 0 < D i ∧ D i ≤ p * n) {b : ℝ}
    (hp : ∀ i ∈ I, pr (completeBoard n) (D i / n) (fun P => ¬ Stock P (D i) δ ε) ≤ b) :
    pr (completeBoard n) p (fun J => ¬ ∀ i ∈ I, ∃ P ⊆ J, Stock P (D i) δ ε) ≤ #I * b := by
  classical
  refine le_trans (pr_mono h0.le h1 (B := fun J => ∃ i ∈ I, ¬ ∃ P ⊆ J, Stock P (D i) δ ε)
    (fun J _ h => by push Not at h ⊢; exact h)) (pr_exists_card_le h0.le h1 I _ ?_)
  intro i hi
  obtain ⟨hd, hd'⟩ := hD i hi
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : D i / (p * n) ≤ 1 := (div_le_one (by positivity)).mpr hd'
  have h2 := pr_no_split_le h0.le h1 (by positivity) hq (completeBoard n)
    (fun S => ¬ Stock S (D i) δ ε) (fun _ => False)
  have e : p * (D i / (p * n)) = D i / n := by field_simp
  rw [e] at h2
  refine le_trans (pr_mono h0.le h1
    (by rintro J _ h ⟨P, hP, hst, -⟩; exact h ⟨P, hP, not_not.mp hst⟩))
    (h2.trans ?_)
  simpa [pr] using hp i hi

end MathlibExt.GraphTheory.HamiltonCyclePacking
