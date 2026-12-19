/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.ProximitySubstitution

/-!
# Tests for the proximity substitution model

Fixtures: the weight matrix `wex` of width `2` over `Fin 4` (order `A, C, G, T`) with columns
`(1/2, 1/4, 3/20, 1/10)` and `(1/10, 1/5, 3/10, 2/5)`, no two weights of a column equal; the
background frequencies `fex = (3/10, 1/5, 3/20, 7/20)`; proximities `1/3`, `3/5` and `1/4`; and
branch lengths `log 2` and `log 4` at rate `1`, of proximities `1/2` and `1/4`.

The value tests evaluate the definitions with base lemmas only (`stickyKernel_apply`,
`ctmcTransition_equalInputRate`, `likelihood_eq_sum_prune`), never with a theorem of the tested
module: the proximity at rates other than `1` and durations other than `1`, the entries of the
generator and of `T_i` in both directions and on the diagonal, a column of three sequences, a
window of two sequences, a window of one sequence, a background window, the star phylogeny as a
tree, a pruning step, and Felsenstein's likelihood on the star phylogeny of two leaves. A window
of three sequences and its background probability pin which proximity belongs to which sequence,
which windows of one or two sequences cannot: under a probability vector, a column of two
sequences depends on their proximities only through their product. The composition and
stationarity identities are checked at the fixtures by evaluation too. The last section applies
the module's theorems to the fixtures: `wex` and `fex` are probability vectors, and
`mutationRate wex 0 3` is a rate matrix.
-/

@[expose] public section

open Finset Filter Topology ProbabilityTheory Cslib.Bioinformatics.Phylogenetics

namespace DomainsTest.Biology.Phylogenetics.ProximitySubstitution

open Domains.Biology.Phylogenetics.ProximitySubstitution

/-- The weight matrix of the tests, with columns `(1/2, 1/4, 3/20, 1/10)` and
`(1/10, 1/5, 3/10, 2/5)`. -/
noncomputable def wex : Fin 2 → Fin 4 → ℝ :=
  ![![1 / 2, 1 / 4, 3 / 20, 1 / 10], ![1 / 10, 1 / 5, 3 / 10, 2 / 5]]

/-- The background base frequencies of the tests, `(3/10, 1/5, 3/20, 7/20)`. -/
noncomputable def fex : Fin 4 → ℝ :=
  ![3 / 10, 1 / 5, 3 / 20, 7 / 20]

/-- Every column of `wex` sums to `1`. -/
theorem wex_sum (i : Fin 2) : ∑ a, wex i a = 1 := by
  fin_cases i <;> norm_num [wex, Fin.sum_univ_four]

/-- Every weight of `wex` is nonnegative. -/
theorem wex_nonneg (i : Fin 2) (a : Fin 4) : 0 ≤ wex i a := by
  fin_cases i <;> fin_cases a <;> norm_num [wex]

/-- The background frequencies sum to `1`. -/
theorem fex_sum : ∑ a, fex a = 1 := by
  norm_num [fex, Fin.sum_univ_four]

/-- A branch of length `log x` at rate `1` has proximity `1 / x` (from the definition). -/
theorem proximity_one_log {x : ℝ} (hx : 0 < x) : proximity 1 (Real.log x) = x⁻¹ := by
  simp [proximity, Real.exp_neg, Real.exp_log hx]

/-! ### Proximity and the mutation process -/

-- Rate `log 2`: proximity `1/2` after time `1` and `1/8` after time `3`; rate `0`: proximity `1`.
example : proximity (Real.log 2) 1 = 1 / 2 := by
  simp [proximity, Real.exp_neg, Real.exp_log]

example : proximity (Real.log 2) 3 = 1 / 8 := by
  have h : Real.log 8 = Real.log 2 * 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  rw [proximity, ← h, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

example : proximity 0 5 = 1 := by
  simp [proximity]

-- The generator at rate `3`: from `A` to `C` at rate `3 · 1/4`, from `G` to `A` (column `1`) at
-- rate `3 · 1/10`, and `3 · (3/20 - 1)` on the diagonal at `G`.
example : mutationRate wex 0 3 0 1 = 3 / 4 := by
  norm_num [mutationRate, equalInputRate, Matrix.sub_apply, Matrix.one_apply, wex]

example : mutationRate wex 1 3 2 0 = 3 / 10 := by
  norm_num [mutationRate, equalInputRate, Matrix.sub_apply, Matrix.one_apply, wex]

example : mutationRate wex 0 3 2 2 = -51 / 20 := by
  norm_num [mutationRate, equalInputRate, Matrix.sub_apply, Matrix.one_apply, wex]

-- `T_0(C | G; 1/3) = (2/3) · 1/4` and `T_0(G | C; 1/3) = (2/3) · 3/20`: the end base carries the
-- weight. On the diagonal, `T_1(T | T; 3/5) = 3/5 + (2/5) · (2/5)`.
example : transition wex 0 (1 / 3) 1 2 = 1 / 6 := by
  norm_num [transition, stickyKernel_apply, wex]

example : transition wex 0 (1 / 3) 2 1 = 1 / 10 := by
  norm_num [transition, stickyKernel_apply, wex]

example : transition wex 1 (3 / 5) 3 3 = 19 / 25 := by
  norm_num [transition, stickyKernel_apply, wex]

-- The mutation process over the time `log 2` at rate `1` moves from `G` to `C` with probability
-- `T_0(C | G; 1/2) = (1/2) · 1/4`.
example : ctmcTransition (mutationRate wex 0 1) (Real.log 2) 2 1 = 1 / 8 := by
  rw [mutationRate, ctmcTransition_equalInputRate (wex_sum 0), stickyKernel_apply]
  norm_num [Real.exp_neg, Real.exp_log, wex]

-- Composition at the fixtures: proximities `1/3` then `3/5` compose to `1/5`.
example : ∑ c, transition wex 0 (3 / 5) 1 c * transition wex 0 (1 / 3) c 2 =
    transition wex 0 (1 / 5) 1 2 := by
  norm_num [transition, stickyKernel_apply, Fin.sum_univ_four, wex]

-- Stationarity at the fixtures: the column `1` is invariant at proximity `3/5`.
example : ∑ b, transition wex 1 (3 / 5) 2 b * wex 1 b = wex 1 2 := by
  norm_num [transition, stickyKernel_apply, Fin.sum_univ_four, wex]

/-! ### Windows -/

-- Three sequences with proximities `1/3, 3/5, 1/4` and bases `A, G, A`, at each position.
example : columnProb wex 0 ![1 / 3, 3 / 5, 1 / 4] ![0, 2, 0] = 11 / 400 := by
  norm_num [columnProb, transition, stickyKernel_apply, Fin.sum_univ_four, Fin.prod_univ_three,
    wex]

example : columnProb wex 1 ![1 / 3, 3 / 5, 1 / 4] ![0, 2, 0] = 3 / 1000 := by
  norm_num [columnProb, transition, stickyKernel_apply, Fin.sum_univ_four, Fin.prod_univ_three,
    wex]

-- A window of two sequences with proximities `1/3, 3/5`: columns `(A, G)` and `(T, T)`.
example : windowProb wex ![1 / 3, 3 / 5] ![![0, 2], ![3, 3]] = 39 / 3125 := by
  norm_num [windowProb, columnProb, transition, stickyKernel_apply, Fin.sum_univ_four,
    Fin.prod_univ_two, wex]

-- A window of one sequence `G T`: `wex 0 G · wex 1 T = 3/20 · 2/5`.
example : windowProb wex ![1 / 3] ![![2], ![3]] = 3 / 50 := by
  norm_num [windowProb, columnProb, transition, stickyKernel_apply, Fin.sum_univ_four,
    Fin.prod_univ_two, wex]

-- The same two-sequence window under the background frequencies `fex`.
example : backgroundProb fex ![1 / 3, 3 / 5] ![![0, 2], ![3, 3]] = 189 / 31250 := by
  norm_num [backgroundProb, windowProb, columnProb, transition, stickyKernel_apply,
    Fin.sum_univ_four, Fin.prod_univ_two, fex]

-- Three sequences with proximities `1/3, 3/5, 1/4`: columns `(A, G, G)` and `(T, C, T)`. Pairing
-- the proximities with the sequences in any other order changes both values.
example : windowProb wex ![1 / 3, 3 / 5, 1 / 4] ![![0, 2, 2], ![3, 1, 3]] = 9 / 25000 := by
  norm_num [windowProb, columnProb, transition, stickyKernel_apply, Fin.sum_univ_four,
    Fin.prod_univ_two, Fin.prod_univ_three, wex]

example : backgroundProb fex ![1 / 3, 3 / 5, 1 / 4] ![![0, 2, 2], ![3, 1, 3]] = 21 / 125000 := by
  norm_num [backgroundProb, windowProb, columnProb, transition, stickyKernel_apply,
    Fin.sum_univ_four, Fin.prod_univ_two, Fin.prod_univ_three, fex]

/-! ### Trees -/

-- The star phylogeny of three leaves: a comb with an internal branch of length `0`.
example : starTree 1 ![(10 : ℕ), 20, 30] ![1, 2, 3] =
    .node 1 (.leaf 10) 0 (.node 2 (.leaf 20) 3 (.leaf 30)) :=
  rfl

example : starTree 0 ![(10 : ℕ), 20] ![1, 2] = .node 1 (.leaf 10) 2 (.leaf 20) :=
  rfl

-- One pruning step at root base `T`, leaves `C` and `G` on branches of proximities `1/2` and
-- `1/4`: `T_0(C | T; 1/2) · T_0(G | T; 1/4) = (1/2 · 1/4) · (3/4 · 3/20)`.
example : FelsensteinPruning.prune (fun l : Fin 2 => Pi.single (![1, 2] l) (1 : ℝ))
    (pruningTree wex 0 1 (.node (Real.log 2) (.leaf 0) (Real.log 4) (.leaf 1))) 3 = 9 / 640 := by
  norm_num [pruningTree, FelsensteinPruning.prune, transition, stickyKernel_apply,
    proximity_one_log, Pi.single_apply, Fin.sum_univ_four, wex]

-- The same step at root base `C`, which the leaf `C` keeps with probability `1/2 + 1/2 · 1/4`:
-- `T_0(C | C; 1/2) · T_0(G | C; 1/4) = (5/8) · (3/4 · 3/20)`.
example : FelsensteinPruning.prune (fun l : Fin 2 => Pi.single (![1, 2] l) (1 : ℝ))
    (pruningTree wex 0 1 (.node (Real.log 2) (.leaf 0) (Real.log 4) (.leaf 1))) 1 = 9 / 128 := by
  norm_num [pruningTree, FelsensteinPruning.prune, transition, stickyKernel_apply,
    proximity_one_log, Pi.single_apply, Fin.sum_univ_four, wex]

-- Felsenstein's likelihood of the leaves `C, G` on the star phylogeny with branch lengths
-- `log 2, log 4` at rate `1`: `∑ a, wex 0 a · T_0(C | a; 1/2) · T_0(G | a; 1/4)`.
example : (starTree 0 id ![Real.log 2, Real.log 4]).columnLik (mutationRate wex 0 1) (wex 0)
    ![1, 2] = 21 / 640 := by
  rw [BranchLengthTree.columnLik, FelsensteinPruning.likelihood_eq_sum_prune]
  simp only [starTree, BranchLengthTree.toTree, FelsensteinPruning.prune, mutationRate,
    ctmcTransition_equalInputRate (wex_sum 0), stickyKernel_apply]
  norm_num [Real.exp_neg, Real.exp_log, Pi.single_apply, Fin.sum_univ_four, wex]

/-! ### The theorems at the fixtures -/

example : IsRateMatrix (mutationRate wex 0 3) :=
  isRateMatrix_mutationRate (wex_nonneg 0) (wex_sum 0) (by norm_num)

example : proximity (Real.log 2) 1 ∈ Set.Ioc 0 1 :=
  proximity_mem_Ioc (Real.log_nonneg (by norm_num)) zero_le_one

example (q : ℝ) (b : Fin 4) : ∑ a, transition wex 1 q a b = 1 :=
  sum_transition (wex_sum 1) q b

example : ∑ s : Fin 3 → Fin 4, columnProb wex 0 ![1 / 3, 3 / 5, 1 / 4] s = 1 :=
  sum_columnProb (wex_sum 0) _

example : ∑ W : Fin 2 → Fin 2 → Fin 4, windowProb wex ![1 / 3, 3 / 5] W = 1 :=
  sum_windowProb wex_sum _

example : ∑ W : Fin 2 → Fin 2 → Fin 4, backgroundProb fex ![1 / 3, 3 / 5] W = 1 :=
  sum_backgroundProb fex_sum _

example : Tendsto (fun q => transition wex 0 q 1 2) (𝓝 0) (𝓝 (1 / 4)) := by
  simpa [wex] using tendsto_transition_zero wex 0 1 2

example (n : ℕ) (t : Fin (n + 2) → ℝ) (s : Fin (n + 2) → Fin 4) :
    (starTree n id t).columnLik (mutationRate wex 1 2) (wex 1) s =
      columnProb wex 1 (fun j => proximity 2 (t j)) s :=
  columnLik_starTree (wex_sum 1) 2 n id t s

end DomainsTest.Biology.Phylogenetics.ProximitySubstitution
