/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.KingFlatPOPSymmetry
public import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Fin.Basic

/-!
# Finite evaluation of king permutation pattern coefficients

Each coefficient of a flat-pattern avoidance series can be evaluated at four integer weights
by enumerating permutations and testing the king and avoidance conditions. The avoidance test
uses increasing tuples of four positions, so the formulas need no enumeration of order embeddings.

## References

* Dan Li and Sergey Kitaev, *King Permutations and Partially Ordered Patterns*,
  INTEGERS 26 (2026), Article A59, pp. 1–18, Sections 1.1 and 1.4.
-/

namespace MetaMathlibExt

private theorem exists_witness_iff {n : ℕ} (P : (Fin 4 → Fin n) → Prop) :
    (∃ f : Fin 4 ↪o Fin n, P f) ↔ ∃ f : Fin 4 → Fin n,
      (∀ i : Fin 3, f i.castSucc < f i.succ) ∧ P f := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, Fin.strictMono_iff_lt_succ.mp f.strictMono, hf⟩
  · rintro ⟨f, hmono, hf⟩
    exact ⟨OrderEmbedding.ofStrictMono f (Fin.strictMono_iff_lt_succ.mpr hmono), hf⟩

/-- **Evaluation of a bottom-pattern coefficient.** At length `n`, evaluating the coefficient
for avoidance of the flat pattern with bottom label `j` at integer weights `w` is a finite sum
using increasing four-tuples to test avoidance and counts of positions for the four exponents. -/
public theorem eval_coeff_kingFlatPOPBelowGF (j : Fin 4) (n : ℕ) (w : Fin 4 → ℤ) :
    MvPolynomial.eval w (PowerSeries.coeff n (kingFlatPOPBelowGF j)) =
      ∑ σ : Equiv.Perm (Fin n),
        if (∀ i k : Fin n, (k : ℕ) = i + 1 → (σ i : ℕ) + 1 ≠ σ k ∧ (σ k : ℕ) + 1 ≠ σ i) ∧
            (¬ ∃ f : Fin 4 → Fin n, (∀ i : Fin 3, f i.castSucc < f i.succ) ∧
              ∀ m, m ≠ j → σ (f j) < σ (f m)) then
          w 0 ^ (Finset.univ.filter fun i : Fin n =>
            ∃ k : Fin n, (k : ℕ) = i + 1 ∧ σ i < σ k).card *
            w 1 ^ (Finset.univ.filter fun i : Fin n =>
              ∃ k : Fin n, (k : ℕ) = i + 1 ∧ σ k < σ i).card *
            w 2 ^ (Finset.univ.filter fun i => ∀ k : Fin n, k < i → σ k < σ i).card *
            w 3 ^ (Finset.univ.filter fun i => ∀ k : Fin n, i < k → σ k < σ i).card
        else 0 := by
  classical
  rw [coeff_kingFlatPOPBelowGF, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h := exists_witness_iff (fun f => ∀ m, m ≠ j → σ (f j) < σ (f m))
  simp only [isKingPerm_iff, containsFlatPOPBelow_iff, h, map_mul, map_pow, MvPolynomial.eval_X,
    permAscentCount, permDescentCount, permLeftToRightMaxCount, permRightToLeftMaxCount]

/-- **Evaluation of a top-pattern coefficient.** At length `n`, evaluating the coefficient
for avoidance of the flat pattern with top label `j` at integer weights `w` is a finite sum
using increasing four-tuples to test avoidance and counts of positions for the four exponents. -/
public theorem eval_coeff_kingFlatPOPAboveGF (j : Fin 4) (n : ℕ) (w : Fin 4 → ℤ) :
    MvPolynomial.eval w (PowerSeries.coeff n (kingFlatPOPAboveGF j)) =
      ∑ σ : Equiv.Perm (Fin n),
        if (∀ i k : Fin n, (k : ℕ) = i + 1 → (σ i : ℕ) + 1 ≠ σ k ∧ (σ k : ℕ) + 1 ≠ σ i) ∧
            (¬ ∃ f : Fin 4 → Fin n, (∀ i : Fin 3, f i.castSucc < f i.succ) ∧
              ∀ m, m ≠ j → σ (f m) < σ (f j)) then
          w 0 ^ (Finset.univ.filter fun i : Fin n =>
            ∃ k : Fin n, (k : ℕ) = i + 1 ∧ σ i < σ k).card *
            w 1 ^ (Finset.univ.filter fun i : Fin n =>
              ∃ k : Fin n, (k : ℕ) = i + 1 ∧ σ k < σ i).card *
            w 2 ^ (Finset.univ.filter fun i => ∀ k : Fin n, k < i → σ i < σ k).card *
            w 3 ^ (Finset.univ.filter fun i => ∀ k : Fin n, i < k → σ i < σ k).card
        else 0 := by
  classical
  rw [kingFlatPOPAboveGF, PowerSeries.coeff_mk, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h := exists_witness_iff (fun f => ∀ m, m ≠ j → σ (f m) < σ (f j))
  simp only [isKingPerm_iff, ContainsFlatPOPAbove, h, map_mul, map_pow, MvPolynomial.eval_X,
    permAscentCount, permDescentCount, permLeftToRightMinCount, permRightToLeftMinCount]

end MetaMathlibExt
