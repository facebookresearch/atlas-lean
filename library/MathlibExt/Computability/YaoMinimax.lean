/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ZeroSumMinimax
import MathlibExt.GameTheory.ZeroSumBestResponse

/-!
# Yao's minimax principle

Let a computational problem have finitely many inputs and finitely many deterministic
algorithms, with `C a x` the cost of algorithm `a` on input `x`. A randomized algorithm is a
probability distribution `R` on algorithms, and its cost on input `x` is the expected cost
`∑ a, R a * C a x`. For a distribution `D` on inputs, the cost of a deterministic algorithm `a`
is `∑ x, D x * C a x`.

Yao's minimax principle (A. C. Yao, "Probabilistic computations: toward a unified measure of
complexity", FOCS 1977; in the form of S. Arora and B. Barak, *Computational Complexity: A
Modern Approach*, web draft of 2007-01-08, Section 11.6, "Yao's MinMax Lemma") says that the
randomized complexity `min_R max_x cost(R, x)` equals the distributional complexity
`max_D min_a cost(a, D)`.

* `exists_le_expectedCost`: the elementary half, used for lower bounds: if every deterministic
  algorithm has expected cost at least `c` on inputs drawn from `D`, then every randomized
  algorithm has expected cost at least `c` on some input;
* `yao_minimax`: the equality, from von Neumann's minimax theorem for matrix games
  (`MathlibExt.GameTheory.ZeroSumMinimax`'s `matrixGame_minimax`).

## Relation to `MathlibExt.GameTheory.Yao`

That module proves the two averaging steps of the easy direction, over `ℚ`
(`MathlibExt.GameTheory.Yao.yao_exists_det`, `MathlibExt.GameTheory.Yao.yao_exists_input`; the
latter is the averaging step behind `exists_le_expectedCost`). It has no counterpart of
`yao_minimax`.
-/

@[expose] public section

open Matrix Convexity MathlibExt.GameTheory.ZeroSumBestResponse

namespace MathlibExt.Computability.YaoMinimax

private theorem exists_dotProduct_le {I : Type*} [inst : Fintype I] (q : StdSimplex ℝ I)
    (v : I → ℝ) : ∃ i, q.weights ⬝ᵥ v ≤ v i := by
  by_contra! h
  -- If every entry were below the average, convexity would put the average below itself.
  apply lt_irrefl (q.weights ⬝ᵥ v)
  exact (convex_Iio (𝕜 := ℝ) (q.weights ⬝ᵥ v)).sum_mem (z := v)
    (fun i _ => q.weights_nonneg i) q.total_of_fintype (fun i _ => h i)

private theorem exists_le_dotProduct {I : Type*} [inst : Fintype I] (q : StdSimplex ℝ I)
    (v : I → ℝ) : ∃ i, v i ≤ q.weights ⬝ᵥ v := by
  simpa only [dotProduct_neg, Pi.neg_apply, neg_le_neg_iff] using exists_dotProduct_le q (-v)

/-- **Yao's principle, lower-bound form.** Let `C a x` be the cost of deterministic algorithm
`a` on input `x`, over finitely many algorithms and inputs. If a distribution `D` on inputs makes
every deterministic algorithm cost at least `c` in expectation, then every randomized algorithm
`R` (a distribution on algorithms) has expected cost at least `c` on some input (S. Arora and
B. Barak, *Computational Complexity*, web draft of 2007-01-08, Section 11.6: "one proves that
every deterministic algorithm incurs high cost, say `C`, on this distribution. By Yao's Lemma, it
follows that the randomized complexity then is at least `C`"). -/
theorem exists_le_expectedCost {A I : Type*} [Fintype A] [Fintype I] (C : A → I → ℝ)
    (D : StdSimplex ℝ I) (R : StdSimplex ℝ A) {c : ℝ}
    (hD : ∀ a, c ≤ ∑ x, D.weights x * C a x) :
    ∃ x, c ≤ ∑ a, R.weights a * C a x := by
  obtain ⟨a, ha⟩ := exists_le_dotProduct R (Matrix.of C *ᵥ D.weights)
  obtain ⟨x, hx⟩ := exists_dotProduct_le D (R.weights ᵥ* Matrix.of C)
  refine ⟨x, ?_⟩
  calc
    c ≤ (Matrix.of C *ᵥ D.weights) a := by
      rw [mulVec, dotProduct_comm]
      exact hD a
    _ ≤ R.weights ⬝ᵥ (Matrix.of C *ᵥ D.weights) := ha
    _ = D.weights ⬝ᵥ (R.weights ᵥ* Matrix.of C) := by rw [dotProduct_mulVec, dotProduct_comm]
    _ ≤ _ := hx

/-- Minimizing a linear function over the standard simplex is minimizing over its vertices. -/
private theorem iInf_stdSimplex_dotProduct {k : ℕ} (v : Fin k → ℝ) :
    ⨅ q : StdSimplex ℝ (Fin k), (q.weights : Fin k → ℝ) ⬝ᵥ v = ⨅ j, v j := by
  apply csInf_eq_csInf_of_forall_exists_le <;>
    simp only [Set.forall_mem_range, Set.exists_range_iff]
  · exact fun q => exists_le_dotProduct q v
  · exact fun j => ⟨StdSimplex.single j, (single_weights_dotProduct j v).le⟩

/-- Maximizing a linear function over the standard simplex is maximizing over its vertices. -/
private theorem iSup_stdSimplex_dotProduct {k : ℕ} (v : Fin k → ℝ) :
    ⨆ q : StdSimplex ℝ (Fin k), (q.weights : Fin k → ℝ) ⬝ᵥ v = ⨆ j, v j := by
  apply csSup_eq_csSup_of_forall_exists_le <;>
    simp only [Set.forall_mem_range, Set.exists_range_iff]
  · exact fun q => exists_dotProduct_le q v
  · exact fun j => ⟨StdSimplex.single j, (single_weights_dotProduct j v).ge⟩

/-- **Yao's minimax principle.** Let `C : Matrix (Fin m) (Fin n) ℝ` give the cost `C a x` of
each of `m ≥ 1` deterministic algorithms on each of `n ≥ 1` inputs. The randomized complexity,
the least over distributions `R` on algorithms of the worst-case expected cost
`max_x (R ᵥ* C) x = max_x ∑ a, R a * C a x`, equals the distributional complexity, the
greatest over distributions `D` on inputs of the cost `min_a (C *ᵥ D) a = min_a ∑ x, C a x * D x`
of the best deterministic algorithm against `D` (S. Arora and B. Barak, *Computational
Complexity*, web draft of 2007-01-08, Section 11.6, equations (10) and (11); A. Rao and
A. Yehudayoff, *Communication Complexity*, early draft, Theorem 3.3 for the communication
version). The proof is von Neumann's minimax theorem for the matrix game in which the input
player maximizes and the algorithm player minimizes. -/
theorem yao_minimax {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (C : Matrix (Fin m) (Fin n) ℝ) :
    (⨅ R : StdSimplex ℝ (Fin m), ⨆ x : Fin n, ((R.weights : Fin m → ℝ) ᵥ* C) x) =
      ⨆ D : StdSimplex ℝ (Fin n), ⨅ a : Fin m, (C *ᵥ (D.weights : Fin n → ℝ)) a := by
  have h := (matrixGame_minimax hn hm Cᵀ).symm
  simp_rw [mulVec_transpose, iSup_stdSimplex_dotProduct] at h
  refine h.trans (iSup_congr fun D => ?_)
  rw [← iInf_stdSimplex_dotProduct]
  refine iInf_congr fun R => ?_
  rw [dotProduct_comm, ← dotProduct_mulVec]

end MathlibExt.Computability.YaoMinimax
