/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import CSLibExt.MachineLearning.IndividualFairnessBias
public import CSLibExt.MachineLearning.IndividualFairnessLP
import Mathlib.Algebra.BigOperators.Fin

/-!
# Individual fairness: attainment of maximal binary bias

For a finite set of individuals `V`, a probability distribution `S`, arbitrary real weights
`T` and a nonnegative task cost `d`, a fair binary classifier attains `maximalBias d S T`.
This extends the two-distribution setting of Dwork et al. (2012), Definition 3.2, equation (8).
The cost need not be a metric.
-/

open scoped BigOperators Matrix

namespace Cslib.MachineLearning.IndividualFairness

@[expose] public section

noncomputable section

open MathlibExt.Probability.FiniteTransport

/-- **Maximal bias is attained.** On a finite set $V$, let $S$ be a probability distribution,
$T:V\to\mathbb R$ arbitrary real weights and $d:V\times V\to\mathbb R$ nonnegative.
A fair binary classifier assigns each $x\in V$ a probability distribution $M_x$ on $\{0,1\}$
such that the total variation distance between $M_x$ and $M_y$ is at most $d(x,y)$ for all
$x,y\in V$. Some such classifier attains the supremum of the signed gap
$\sum_{x\in V} S(x)M_x(0)-\sum_{x\in V} T(x)M_x(0)$ over all fair binary classifiers.

Source: Dwork, Hardt, Pitassi, Reingold and Zemel, *Fairness Through Awareness* (ITCS 2012),
[arXiv:1104.3913v2](https://arxiv.org/abs/1104.3913v2), Definition 3.2, equation (8).
The authors take both $S$ and $T$ to be probability distributions. Attainment for arbitrary
$T$ and nonnegative costs without a diameter bound is proved here. -/
public theorem exists_isLipschitzFair_gap_eq_maximalBias {V : Type*} [Fintype V]
    {d : V → V → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    {S T : V → ℝ} (hS : IsDist S) :
    ∃ M : V → Fin 2 → ℝ, IsLipschitzFair d M ∧
      (S ᵥ* Matrix.of M) 0 - (T ᵥ* Matrix.of M) 0 = maximalBias d S T := by
  classical
  have hneV : Nonempty V := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    have hsum := hS.2
    rw [Finset.univ_eq_empty_iff.mpr hcon] at hsum
    simp at hsum
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hneV)
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ)⁻¹ := inv_pos.mpr hcard
  let L : V → Fin 2 → ℝ := fun x o => if o = 0 then (T x - S x) else 0
  obtain ⟨Mstar, hfair, hopt⟩ := exists_isLipschitzFair_expectedLoss_eq_fairnessOpt hd L
  obtain ⟨_, hbeat⟩ := isSlackFeasible_abs_and_le_of_expectedLoss_eq_fairnessOpt hfair hopt
  have hgap : ∀ N : V → Fin 2 → ℝ,
      (S ᵥ* Matrix.of N) 0 - (T ᵥ* Matrix.of N) 0 =
        ∑ x, S x * N x 0 - ∑ x, T x * N x 0 := by
    intro N
    simp only [Matrix.vecMul_apply_eq_sum, Matrix.of_apply]
  have hloss : ∀ N : V → Fin 2 → ℝ, expectedLoss L N =
      (Fintype.card V : ℝ)⁻¹ * (∑ x, N x 0 * (T x - S x)) := by
    intro N
    unfold expectedLoss
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [Fin.sum_univ_two]
    simp [L, show (1 : Fin 2) ≠ 0 by decide]
  have hsum_eq : ∀ N : V → Fin 2 → ℝ,
      (∑ x, N x 0 * (T x - S x)) =
        (∑ x, T x * N x 0) - (∑ x, S x * N x 0) := by
    intro N
    have hpt : ∀ x : V, N x 0 * (T x - S x) =
        (T x * N x 0) - (S x * N x 0) := fun x => by ring
    rw [Finset.sum_congr rfl (fun x _ => hpt x)]
    rw [Finset.sum_sub_distrib]
  have hmax : ∀ N : V → Fin 2 → ℝ, IsLipschitzFair d N →
      (S ᵥ* Matrix.of N) 0 - (T ᵥ* Matrix.of N) 0 ≤
        (S ᵥ* Matrix.of Mstar) 0 - (T ᵥ* Matrix.of Mstar) 0 := by
    intro N hN
    have hle : expectedLoss L Mstar ≤ expectedLoss L N :=
      hbeat N _ (isSlackFeasible_abs hN)
    rw [hloss Mstar, hloss N, hsum_eq Mstar, hsum_eq N] at hle
    have hsub : (∑ x, T x * Mstar x 0) - (∑ x, S x * Mstar x 0) ≤
        (∑ x, T x * N x 0) - (∑ x, S x * N x 0) :=
      le_of_mul_le_mul_left hle hpos
    rw [hgap N, hgap Mstar]
    linarith
  have hbdd : BddAbove (Set.range (fun M : {M : V → Fin 2 → ℝ // IsLipschitzFair d M} =>
      (S ᵥ* Matrix.of M.1) 0 - (T ᵥ* Matrix.of M.1) 0)) := by
    refine ⟨(S ᵥ* Matrix.of Mstar) 0 - (T ᵥ* Matrix.of Mstar) 0, ?_⟩
    intro b hb
    obtain ⟨N, rfl⟩ := hb
    exact hmax N.1 N.2
  have hneF : Nonempty {M : V → Fin 2 → ℝ // IsLipschitzFair d M} :=
    ⟨⟨Mstar, hfair⟩⟩
  refine ⟨Mstar, hfair, le_antisymm ?_ ?_⟩
  · unfold maximalBias
    exact le_ciSup hbdd ⟨Mstar, hfair⟩
  · unfold maximalBias
    exact @ciSup_le _ _ _ hneF _ _ (fun M => hmax M.1 M.2)

end

end

end Cslib.MachineLearning.IndividualFairness
