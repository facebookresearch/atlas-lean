/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.TwoGraphMoran
import MathlibExt.Probability.MarkovChain.BirthDeathAbsorption
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixation bounds for extreme pairs in the two-graph Moran process

Bounds on the fixation probability of the Moran process with type-specific connection graphs
(`TwoGraphMoran`) for pairs made of the star `S_n`, the clique `K_n` and undirected graphs, and a
bound on its expected absorption time.

## Main definitions

- `starWeights n` and `cliqueWeights n`: the weight matrices of the star with center `0` and of the
  clique on `Fin n`.
- `absorptionTime WR WM r S`: the expected absorption time from the set of mutants `S`.

## Main results

- `fixationProb_star_clique_ge`: with residents on the star and mutants on the clique,
  `f ≥ 1 - 1/n - 1/(r (n - 2)) - 1/(r² (n - 3))` when `r > ((n - 4)!)^{-1/(n-2)}`.
- `fixationProb_clique_star_le`: with residents on the clique and mutants on the star,
  `f ≤ r^{n-1} / (n - 2)!`.
- `fixationProb_extreme_pairs`: for constant `r`, `a^n f(K_n, S_n) → 0` for every `a > 1`, and
  `f(S_n, K_n) ≥ 1 - C/n` for large `n`.
- `fixationProb_le_tight`: for constant `r`, `1 - 1/(r + n) - f(S_n, K_n)` tends to `0`.
- `fixationProb_undirected_clique_ge`: undirected residents whose weights have ratio at most `c`
  against mutants on the clique give `f ≥ 1 - c/r - ε` for large `n`, when `r > 2c`.
- `absorptionTime_le`: for `n ≥ 3`, residents whose weights satisfy `w^R_{xy} ≤ c w^R_{yx}` and
  mutants on the clique, the expected absorption time is at most `r n² / (r - c)` when
  `r ≥ 2c (1 + 1/(n - 2))`.

## Implementation notes

- Each fixation bound compares the process with a birth-death chain on `{0, …, n}` (main's
  `BirthDeathChain.rho` and `scale`): a function of the state that is sub- or superharmonic for the
  process and takes the chain's absorption probabilities gives the bound.
- The limits use `FloorSemiring.tendsto_pow_div_factorial_atTop` and Tannery's theorem
  (`tendsto_tsum_of_dominated_convergence`).
- The absorption time is bounded with the potential `(n - |S|) n r / (r - c)`, set to `0` at `∅`,
  which drops by at least `1` in expectation at every state that is not absorbing.
- `absorptionTime` is the tail sum of main's `StochasticMatrix.meanAbsorptionTime`, written for
  the mutant sets, a different state type from the states `{0, …, M}` of that definition.
- The source's fully polynomial randomized approximation scheme (its Theorem 23) is not stated
  here, as it needs a model of randomized algorithms.

## References

- T. Melissourgos, S. E. Nikoletseas, C. L. Raptopoulos and P. G. Spirakis, "An extension of the
  Moran process using type-specific connection graphs", J. Comput. System Sci. 124 (2022) 77–96,
  arXiv:1710.07365.

The theorem numbers are those of arXiv:1710.07365v3, the version read.
-/

@[expose] public section

open Finset Filter Topology

namespace Domains.Biology.Ecology.TwoGraphMoranBounds

open Domains.Biology.Ecology.TwoGraphMoran
open Domains.Biology.Ecology.DeathBirthMoran (fitness)
open MathlibExt.Probability.BirthDeathChain (rho scale rho_zero rho_succ scale_zero scale_one
  scale_succ)

/-- **The star.** The matrix on `Fin n`, for $n \ge 1$, whose entry at $(i, j)$ is $0$ for
$i = j$, $1 / (n - 1)$ for $i = 0$ and $j \ne 0$, $1$ for $i \ne 0$ and $j = 0$, and $0$
otherwise. For $n = 1$ it is the zero matrix. For $n \ge 2$ it is the row-stochastic weight matrix
of the undirected, unweighted star with center $0$: each vertex places an offspring on each of its
neighbours with weight $1 / \deg$, so the center places one on each of the $n - 1$ leaves with
weight $1 / (n - 1)$, and a leaf places one on the center.

Source: introduced here, for the star $S_n$ of T. Melissourgos, S. E. Nikoletseas,
C. L. Raptopoulos and P. G. Spirakis, "An extension of the Moran process using type-specific
connection graphs", J. Comput. System Sci. 124 (2022) 77–96, numbering of arXiv:1710.07365v3 (the
version read), Section 6, with the weights $w_{ij} = 1 / \deg i$ of an unweighted graph
(Section 2), which is stated there for $n \ge 2$ vertices. -/
noncomputable def starWeights (n : ℕ) [NeZero n] : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then 0 else if i = 0 then 1 / ((n : ℝ) - 1)
    else if j = 0 then 1 else 0

/-- **The clique.** The matrix on `Fin n` whose entry at $(i, j)$ is $0$ for $i = j$ and
$1 / (n - 1)$ otherwise. For $n = 1$ it is the zero matrix. For $n \ge 2$ it is the row-stochastic
weight matrix of the complete graph $K_n$, unweighted: each vertex places an offspring on each of
the other $n - 1$ vertices with weight $1 / (n - 1)$.

Source: introduced here, for the clique $K_n$ of T. Melissourgos, S. E. Nikoletseas,
C. L. Raptopoulos and P. G. Spirakis, "An extension of the Moran process using type-specific
connection graphs", J. Comput. System Sci. 124 (2022) 77–96, numbering of arXiv:1710.07365v3 (the
version read), Section 6, with the weights $w_{ij} = 1 / \deg i$ of an unweighted graph
(Section 2), which is stated there for $n \ge 2$ vertices. -/
noncomputable def cliqueWeights (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then 0 else 1 / ((n : ℝ) - 1)

/-! ### The two graphs -/

section Graphs

variable {n : ℕ}

private theorem sum_ite_eq_zero_else (i : Fin n) (c : ℝ) :
    ∑ j, (if i = j then (0 : ℝ) else c) = ((n : ℝ) - 1) * c := by
  have h : ∀ j, (if i = j then (0 : ℝ) else c) = c - (if i = j then c else 0) := fun j => by
    split_ifs <;> ring
  simp only [h, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_eq, mem_univ, ↓reduceIte]
  ring

theorem cliqueWeights_apply (i j : Fin n) :
    cliqueWeights n i j = if i = j then 0 else 1 / ((n : ℝ) - 1) := rfl

theorem cliqueWeights_mem_rowStochastic (hn : 2 ≤ n) :
    cliqueWeights n ∈ Matrix.rowStochastic ℝ (Fin n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun i j => ?_, fun i => ?_⟩
  · rw [cliqueWeights_apply]
    split_ifs
    · exact le_rfl
    · exact div_nonneg zero_le_one (by linarith)
  · simp only [cliqueWeights_apply, sum_ite_eq_zero_else]
    field_simp
    exact div_self (by linarith)

theorem cliqueWeights_irreducible (hn : 2 ≤ n) :
    ∀ i j : Fin n, ∃ k : ℕ, 0 < (cliqueWeights n ^ k) i j := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  intro i j
  by_cases hij : i = j
  · exact ⟨0, by simp [hij]⟩
  · refine ⟨1, ?_⟩
    rw [pow_one, cliqueWeights_apply, ite_eq_right_iff.mpr fun h => absurd h hij]
    exact div_pos one_pos (by linarith)

theorem cliqueWeights_diag (i : Fin n) : cliqueWeights n i i = 0 := by
  simp [cliqueWeights_apply]

variable [NeZero n]

theorem starWeights_apply (i j : Fin n) :
    starWeights n i j = if i = j then 0 else if i = 0 then 1 / ((n : ℝ) - 1)
      else if j = 0 then 1 else 0 := rfl

theorem starWeights_leaf {i : Fin n} (hi : i ≠ 0) (j : Fin n) :
    starWeights n i j = if j = 0 then 1 else 0 := by
  rw [starWeights_apply]
  by_cases hj : j = 0
  · subst hj
    simp [hi]
  · by_cases hij : i = j
    · simp [hij, hj]
    · simp [hij, hi, hj]

theorem starWeights_center (j : Fin n) :
    starWeights n 0 j = if j = 0 then 0 else 1 / ((n : ℝ) - 1) := by
  rw [starWeights_apply]
  by_cases hj : j = 0
  · simp [hj]
  · simp [hj, Ne.symm hj]

theorem starWeights_mem_rowStochastic (hn : 2 ≤ n) :
    starWeights n ∈ Matrix.rowStochastic ℝ (Fin n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun i j => ?_, fun i => ?_⟩
  · rw [starWeights_apply]
    split_ifs
    · exact le_rfl
    · exact div_nonneg zero_le_one (by linarith)
    · exact zero_le_one
    · exact le_rfl
  · by_cases hi : i = 0
    · subst hi
      have h : ∀ j : Fin n, (if j = 0 then (0 : ℝ) else 1 / ((n : ℝ) - 1)) =
          if (0 : Fin n) = j then 0 else 1 / ((n : ℝ) - 1) := fun j => by
        by_cases hj : j = 0 <;> simp [hj, eq_comm]
      simp only [starWeights_center, h, sum_ite_eq_zero_else]
      field_simp
      exact div_self (by linarith)
    · simp [starWeights_leaf hi]

theorem starWeights_diag (i : Fin n) : starWeights n i i = 0 := by
  simp [starWeights_apply]

theorem starWeights_irreducible (hn : 2 ≤ n) :
    ∀ i j : Fin n, ∃ k : ℕ, 0 < (starWeights n ^ k) i j := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnn : ∀ i j, 0 ≤ starWeights n i j := fun i j =>
    Matrix.nonneg_of_mem_rowStochastic (starWeights_mem_rowStochastic hn)
  have hc : ∀ j : Fin n, j ≠ 0 → 0 < starWeights n 0 j := fun j hj => by
    rw [starWeights_center]
    simp only [hj, ↓reduceIte]
    exact div_pos one_pos (by linarith)
  have hl : ∀ i : Fin n, i ≠ 0 → 0 < starWeights n i 0 := fun i hi => by
    rw [starWeights_leaf hi]
    simp
  intro i j
  by_cases hij : i = j
  · exact ⟨0, by simp [hij]⟩
  by_cases hi : i = 0
  · subst hi
    exact ⟨1, by rw [pow_one]; exact hc j (Ne.symm hij)⟩
  by_cases hj : j = 0
  · subst hj
    exact ⟨1, by rw [pow_one]; exact hl i hi⟩
  · refine ⟨2, ?_⟩
    rw [pow_two, Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos (hl i hi) (hc j hj))
      (single_le_sum (f := fun k => starWeights n i k * starWeights n k j)
        (fun k _ => mul_nonneg (hnn i k) (hnn k j)) (mem_univ 0))

end Graphs

/-! ### Absorption probabilities of birth-death chains -/

section BirthDeath

-- The probability of absorption at `n` from `k` of the birth-death chain on `{0, …, n}` whose
-- backward bias at `m` is `γ m`: `S k / S n`, with the scale function `S`.
private noncomputable def hfun (γ : ℕ → ℝ) (n k : ℕ) : ℝ :=
  scale (fun _ => 1) γ k / scale (fun _ => 1) γ n

private theorem rho_one_succ (γ : ℕ → ℝ) (k : ℕ) :
    rho (fun _ => 1) γ (k + 1) = rho (fun _ => 1) γ k * γ (k + 1) := by
  rw [rho_succ, div_one]

private theorem rho_one_pos {γ : ℕ → ℝ} {n : ℕ} (hγ : ∀ m, 1 ≤ m → m < n → 0 < γ m) {k : ℕ}
    (hk : k < n) : 0 < rho (fun _ => 1) γ k := by
  induction k with
  | zero => rw [rho_zero]; exact one_pos
  | succ k ih =>
    rw [rho_one_succ]
    exact mul_pos (ih (by omega)) (hγ (k + 1) (by omega) hk)

private theorem scale_one_pos {γ : ℕ → ℝ} {n : ℕ} (hγ : ∀ m, 1 ≤ m → m < n → 0 < γ m) {k : ℕ}
    (hk0 : 0 < k) (hkn : k ≤ n) : 0 < scale (fun _ => 1) γ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [scale_succ]
  have h0 : 0 ≤ scale (fun _ => 1) γ j := by
    unfold scale
    exact sum_nonneg fun i hi => (rho_one_pos hγ (by simp at hi; omega)).le
  linarith [rho_one_pos hγ (show j < n by omega)]

private theorem hfun_zero (γ : ℕ → ℝ) (n : ℕ) : hfun γ n 0 = 0 := by
  simp [hfun, scale_zero]

private theorem hfun_self {γ : ℕ → ℝ} {n : ℕ} (hγ : ∀ m, 1 ≤ m → m < n → 0 < γ m) (hn : 0 < n) :
    hfun γ n n = 1 :=
  div_self (scale_one_pos hγ hn le_rfl).ne'

private theorem hfun_one (γ : ℕ → ℝ) (n : ℕ) : hfun γ n 1 = 1 / scale (fun _ => 1) γ n := by
  simp [hfun, scale_one]

-- The increments of `hfun`: `hfun (k + 1) - hfun k = ρ k / S n`.
private theorem hfun_succ_sub (γ : ℕ → ℝ) (n k : ℕ) :
    hfun γ n (k + 1) - hfun γ n k = rho (fun _ => 1) γ k / scale (fun _ => 1) γ n := by
  simp only [hfun, scale_succ]
  ring

private theorem hfun_mono {γ : ℕ → ℝ} {n : ℕ} (hγ : ∀ m, 1 ≤ m → m < n → 0 < γ m) (hn : 0 < n)
    {k k' : ℕ} (hkk : k ≤ k') (hk' : k' ≤ n) : hfun γ n k ≤ hfun γ n k' := by
  induction k' with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact le_rfl
  | succ j ih =>
    rcases Nat.lt_or_ge k (j + 1) with h | h
    · have h1 := ih (by omega) (by omega)
      have h2 := hfun_succ_sub γ n j
      have h3 : 0 ≤ rho (fun _ => 1) γ j / scale (fun _ => 1) γ n :=
        div_nonneg (rho_one_pos hγ (by omega)).le (scale_one_pos hγ hn le_rfl).le
      linarith
    · obtain rfl : k = j + 1 := by omega
      exact le_rfl

private theorem hfun_le_one {γ : ℕ → ℝ} {n : ℕ} (hγ : ∀ m, 1 ≤ m → m < n → 0 < γ m) (hn : 0 < n)
    {k : ℕ} (hk : k ≤ n) : hfun γ n k ≤ 1 := by
  rw [← hfun_self hγ hn]
  exact hfun_mono hγ hn hk le_rfl

-- The defining relation of the increments: `Δ_k = γ_k Δ_{k-1}`.
private theorem hfun_step (γ : ℕ → ℝ) (n k : ℕ) :
    hfun γ n (k + 2) - hfun γ n (k + 1) = γ (k + 1) * (hfun γ n (k + 1) - hfun γ n k) := by
  rw [hfun_succ_sub, hfun_succ_sub, rho_one_succ]
  ring

end BirthDeath

/-! ### Residents on the star, mutants on the clique -/

section StarClique

variable {n : ℕ} [NeZero n] {r : ℝ}

-- The backward biases of the comparison chain: `1 / (r (n - 1 - m))` for `m ≤ n - 2`, then `1 / r`.
private noncomputable def scBias (n : ℕ) (r : ℝ) (m : ℕ) : ℝ :=
  if m + 2 ≤ n then 1 / (r * ((n : ℝ) - 1 - m)) else 1 / r

omit [NeZero n] in
private theorem scBias_pos (hr : 0 < r) (m : ℕ) : 0 < scBias n r m := by
  unfold scBias
  split_ifs with h
  · have : (m : ℝ) + 2 ≤ n := by exact_mod_cast h
    exact div_pos one_pos (mul_pos hr (by linarith))
  · exact div_pos one_pos hr

-- The comparison function: the absorption probability of the comparison chain from the number
-- of mutant leaves, and `1` at `univ`.
private noncomputable def scFun (n : ℕ) [NeZero n] (r : ℝ) (S : Finset (Fin n)) : ℝ :=
  if S = univ then 1 else hfun (scBias n r) n #(S.erase 0)

private theorem scFun_of_ne {S : Finset (Fin n)} (hS : S ≠ univ) :
    scFun n r S = hfun (scBias n r) n #(S.erase 0) := by
  simp [scFun, hS]

private theorem scFun_univ : scFun n r univ = 1 := by
  simp [scFun]

private theorem scFun_subharmonic (hn : 3 ≤ n) (hr : 0 < r) (S : Finset (Fin n))
    (hS0 : S ≠ ∅) (hSU : S ≠ univ) :
    scFun n r S ≤ ∑ T, transitionMatrix (starWeights n) (cliqueWeights n) r S T * scFun n r T := by
  have hn2 : 2 ≤ n := by omega
  have hR := starWeights_mem_rowStochastic (n := n) hn2
  have hM := cliqueWeights_mem_rowStochastic hn2
  have hγ : ∀ m, 1 ≤ m → m < n → 0 < scBias n r m := fun m _ _ => scBias_pos hr m
  have hn0 : 0 < n := by omega
  have key := sum_transitionMatrix_mul_sub hR hM hr S (scFun n r)
  have hF := sum_fitness_pos (V := Fin n) hr S
  suffices hnum : 0 ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ, (r * cliqueWeights n x y *
      (scFun n r (insert y S) - scFun n r S) +
        starWeights n y x * (scFun n r (S.erase x) - scFun n r S)) by
    have := div_nonneg hnum hF.le
    linarith
  set H := hfun (scBias n r) n with hH
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : ∀ x y : Fin n, x ≠ y → cliqueWeights n x y = 1 / ((n : ℝ) - 1) := fun x y h => by
    rw [cliqueWeights_apply, ite_eq_right_iff.mpr fun h' => absurd h' h]
  have hcardn : ∀ T : Finset (Fin n), #T ≤ n := fun T => by
    simpa using card_le_univ T
  by_cases h0 : (0 : Fin n) ∈ S
  · -- the center is a mutant: every term is nonnegative
    refine sum_nonneg fun x hx => sum_nonneg fun y hy => ?_
    have hy' : y ∉ S := mem_compl.mp hy
    have hy0 : y ≠ 0 := fun h => hy' (h ▸ h0)
    have hxy : x ≠ y := fun h => hy' (h ▸ hx)
    have huS : scFun n r S = H #(S.erase 0) := scFun_of_ne hSU
    have h1 : scFun n r S ≤ scFun n r (insert y S) := by
      by_cases hU : insert y S = univ
      · rw [hU, scFun_univ, huS]
        exact hfun_le_one hγ hn0 (hcardn _)
      · rw [scFun_of_ne hU, huS]
        exact hfun_mono hγ hn0 (card_le_card (erase_subset_erase 0 (subset_insert y S)))
          (hcardn _)
    have h2 : starWeights n y x * (scFun n r (S.erase x) - scFun n r S) = 0 := by
      rw [starWeights_leaf hy0]
      by_cases hx0 : x = 0
      · subst hx0
        have hne : S.erase 0 ≠ univ := fun h => by
          have h0' : (0 : Fin n) ∈ S.erase 0 := by rw [h]; exact mem_univ 0
          simp at h0'
        simp only [↓reduceIte]
        rw [scFun_of_ne hne, huS, erase_idem]
        ring
      · simp only [hx0, ↓reduceIte]
        ring
    rw [h2, add_zero, hc x y hxy]
    exact mul_nonneg (mul_nonneg hr.le (div_nonneg zero_le_one (by linarith))) (by linarith)
  · -- the center is a resident: the sum over `y` vanishes for each mutant `x`
    refine le_of_eq (Eq.symm (sum_eq_zero fun x hx => ?_))
    have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
    set ℓ := #S with hℓ
    have hℓ1 : 1 ≤ ℓ := card_pos.mpr (nonempty_iff_ne_empty.mpr hS0)
    have hℓn : ℓ + 1 ≤ n := by
      have : S ⊆ univ.erase 0 := fun z hz => mem_erase.mpr ⟨fun h => h0 (h ▸ hz), mem_univ z⟩
      have := card_le_card this
      rw [card_erase_of_mem (mem_univ 0), card_univ, Fintype.card_fin] at this
      omega
    have huS : scFun n r S = H ℓ := by rw [scFun_of_ne hSU, erase_eq_of_notMem h0]
    have hdown : scFun n r (S.erase x) = H (ℓ - 1) := by
      have hne : S.erase x ≠ univ := fun h => h0 (mem_of_mem_erase (h ▸ mem_univ 0))
      rw [scFun_of_ne hne, erase_eq_of_notMem (fun h => h0 (mem_of_mem_erase h)),
        card_erase_of_mem hx]
    have hup : ∀ y ∈ Sᶜ.erase 0, scFun n r (insert y S) = H (ℓ + 1) := by
      intro y hy
      have hy0 : y ≠ 0 := ne_of_mem_erase hy
      have hy' : y ∉ S := mem_compl.mp (mem_of_mem_erase hy)
      have h0' : (0 : Fin n) ∉ insert y S := by simp [h0, Ne.symm hy0]
      have hne : insert y S ≠ univ := fun h => h0' (h ▸ mem_univ 0)
      rw [scFun_of_ne hne, erase_eq_of_notMem h0', card_insert_of_notMem hy']
    have hterm : ∀ y ∈ Sᶜ.erase 0, r * cliqueWeights n x y * (scFun n r (insert y S) -
        scFun n r S) + starWeights n y x * (scFun n r (S.erase x) - scFun n r S) =
        r * (1 / ((n : ℝ) - 1)) * (H (ℓ + 1) - H ℓ) := by
      intro y hy
      have hy0 : y ≠ 0 := ne_of_mem_erase hy
      have hxy : x ≠ y := fun h => (mem_compl.mp (mem_of_mem_erase hy)) (h ▸ hx)
      rw [hc x y hxy, hup y hy, huS, starWeights_leaf hy0]
      simp only [hx0, ↓reduceIte]
      ring
    rw [← add_sum_erase _ _ (mem_compl.mpr h0), sum_congr rfl hterm, sum_const,
      card_erase_of_mem (mem_compl.mpr h0), card_compl, Fintype.card_fin, nsmul_eq_mul,
      hc x 0 hx0, starWeights_center, hdown, huS]
    simp only [hx0, ↓reduceIte]
    have hstep := hfun_step (scBias n r) n (ℓ - 1)
    rw [show ℓ - 1 + 2 = ℓ + 1 by omega, show ℓ - 1 + 1 = ℓ by omega] at hstep
    rcases Nat.lt_or_ge (ℓ + 1) n with hlt | hge
    · -- the center becomes a mutant without changing the number of mutant leaves
      have hne : insert 0 S ≠ univ := fun h => by
        have := congrArg card h
        rw [card_insert_of_notMem h0, card_univ, Fintype.card_fin] at this
        omega
      rw [scFun_of_ne hne, erase_insert h0]
      have hb : scBias n r ℓ = 1 / (r * ((n : ℝ) - 1 - ℓ)) := by
        unfold scBias
        simp only [show ℓ + 2 ≤ n by omega, ↓reduceIte]
      rw [hb] at hstep
      have hpos : (0 : ℝ) < (n : ℝ) - 1 - ℓ := by
        have : (ℓ : ℝ) + 2 ≤ n := by exact_mod_cast (show ℓ + 2 ≤ n by omega)
        linarith
      have hcast : ((n - ℓ - 1 : ℕ) : ℝ) = (n : ℝ) - 1 - ℓ := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hcast, hstep]
      field_simp
      ring
    · -- the center becomes a mutant and the mutants take over
      have hℓeq : ℓ + 1 = n := by omega
      have hU : insert 0 S = univ := by
        apply eq_univ_of_card
        rw [card_insert_of_notMem h0, Fintype.card_fin]
        exact hℓeq
      rw [hU, scFun_univ]
      have hb : scBias n r ℓ = 1 / r := by
        unfold scBias
        simp only [show ¬ (ℓ + 2 ≤ n) by omega, ↓reduceIte]
      rw [hb] at hstep
      have h1 : H (ℓ + 1) = 1 := by rw [hℓeq]; exact hfun_self hγ hn0
      have hcast : ((n - ℓ - 1 : ℕ) : ℝ) = 0 := by
        rw [show n - ℓ - 1 = 0 by omega, Nat.cast_zero]
      rw [hcast, ← h1, hstep]
      field_simp
      ring

-- The comparison function lies below the fixation probability.
private theorem scFun_le_fixationFrom (hn : 3 ≤ n) (hr : 0 < r) (S : Finset (Fin n)) :
    scFun n r S ≤ fixationFrom (starWeights n) (cliqueWeights n) r S := by
  have hn2 : 2 ≤ n := by omega
  have hne : (∅ : Finset (Fin n)) ≠ univ := (univ_nonempty (α := Fin n)).ne_empty.symm
  refine le_fixationFrom_of_subharmonic (starWeights_mem_rowStochastic hn2)
    (cliqueWeights_mem_rowStochastic hn2) (cliqueWeights_irreducible hn2) hr ?_ scFun_univ
    (fun T hT0 hTU => scFun_subharmonic hn hr T hT0 hTU) S
  rw [scFun_of_ne hne]
  simp [hfun_zero]

omit [NeZero n] in
-- `ρ_k r^k (n-2)! = (n-2-k)!` for the comparison chain, for `k ≤ n - 2`.
private theorem rho_scBias (hr : 0 < r) {k : ℕ} (hk : k + 2 ≤ n) :
    rho (fun _ => 1) (scBias n r) k * r ^ k * ((n - 2).factorial : ℝ) =
      ((n - 2 - k).factorial : ℝ) := by
  induction k with
  | zero => simp [rho_zero]
  | succ k ih =>
    rw [rho_one_succ, pow_succ]
    have hb : scBias n r (k + 1) = 1 / (r * ((n : ℝ) - 2 - k)) := by
      unfold scBias
      simp only [show k + 1 + 2 ≤ n by omega, ↓reduceIte]
      congr 2
      push_cast
      ring
    have hpos : (0 : ℝ) < (n : ℝ) - 2 - k := by
      have : (k : ℝ) + 3 ≤ n := by exact_mod_cast (show k + 3 ≤ n by omega)
      linarith
    have hfac : ((n - 2 - k).factorial : ℝ) = ((n : ℝ) - 2 - k) * (n - 2 - (k + 1)).factorial := by
      rw [show n - 2 - k = (n - 2 - (k + 1)) + 1 by omega, Nat.factorial_succ]
      push_cast [Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_sub (show k + 1 ≤ n - 2 by omega)]
      ring
    have ih' := ih (by omega)
    rw [hfac] at ih'
    rw [hb]
    field_simp
    nlinarith [ih']

omit [NeZero n] in
-- `t! r^t ≤ 1` when `r t ≤ 1`.
private theorem factorial_mul_pow_le_one (hr : 0 < r) {t : ℕ} (ht : r * t ≤ 1) :
    (t.factorial : ℝ) * r ^ t ≤ 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht' : r * t ≤ 1 := by
      have : r * t ≤ r * (t + 1 : ℕ) := by
        apply mul_le_mul_of_nonneg_left _ hr.le
        exact_mod_cast Nat.le_succ t
      linarith
    rw [Nat.factorial_succ, pow_succ]
    push_cast at ht ⊢
    have h1 := ih ht'
    have h0 : 0 ≤ (t.factorial : ℝ) * r ^ t := by positivity
    nlinarith

omit [NeZero n] in
-- `(M - j)! ≤ M! r^j` for `j ≤ M` when `M! r^M ≥ 1`.
private theorem factorial_sub_le (hr : 0 < r) {M j : ℕ} (hj : j ≤ M)
    (hM : 1 ≤ (M.factorial : ℝ) * r ^ M) : ((M - j).factorial : ℝ) ≤ M.factorial * r ^ j := by
  by_cases hsmall : r * (M - j : ℕ) ≤ 1
  · have h1 := factorial_mul_pow_le_one hr hsmall
    have hpow : r ^ M = r ^ j * r ^ (M - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
    have hp : 0 < r ^ (M - j) := pow_pos hr _
    rw [hpow] at hM
    have : ((M - j).factorial : ℝ) * r ^ (M - j) ≤ (M.factorial * r ^ j) * r ^ (M - j) := by
      nlinarith
    exact le_of_mul_le_mul_right this hp
  · replace hsmall := not_le.mp hsmall
    have key : ∀ i ≤ j, ((M - i).factorial : ℝ) ≤ M.factorial * r ^ i := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        intro hi
        have ih' := ih (by omega)
        have hfac : ((M - i).factorial : ℝ) = ((M - i : ℕ) : ℝ) * (M - (i + 1)).factorial := by
          rw [show M - i = (M - (i + 1)) + 1 by omega, Nat.factorial_succ]
          push_cast
          ring
        have hbig : 1 < r * (M - i : ℕ) := by
          have : ((M - j : ℕ) : ℝ) ≤ (M - i : ℕ) := by exact_mod_cast (by omega : M - j ≤ M - i)
          nlinarith
        have hpos : (0 : ℝ) < (M - i : ℕ) := by
          have : 1 ≤ M - i := by omega
          exact_mod_cast this
        rw [hfac] at ih'
        rw [pow_succ]
        have h0 : 0 ≤ ((M - (i + 1)).factorial : ℝ) := by positivity
        nlinarith
    exact key j le_rfl

/-- **Residents on the star, mutants on the clique.** For $n \ge 4$ vertices and a mutant fitness
$r > 0$ with $r > ((n - 4)!)^{-1/(n-2)}$, the fixation probability of a single mutant
(`fixationProb`) with the star $S_n$ as the resident graph (`starWeights`) and the clique $K_n$ as
the mutant graph (`cliqueWeights`) is at least $1 - 1/n - 1/(r (n - 2)) - 1/(r^2 (n - 3))$.

Source: T. Melissourgos, S. E. Nikoletseas, C. L. Raptopoulos and P. G. Spirakis, "An extension
of the Moran process using type-specific connection graphs", J. Comput. System Sci. 124 (2022)
77–96, numbering of arXiv:1710.07365v3 (the version read), Section 6, "Star vs Clique",
Theorem 11. -/
theorem fixationProb_star_clique_ge (n : ℕ) [NeZero n] (hn : 4 ≤ n) {r : ℝ} (hr : 0 < r)
    (hrn : ((n - 4).factorial : ℝ) ^ (-(1 : ℝ) / ((n : ℝ) - 2)) < r) :
    1 - 1 / (n : ℝ) - 1 / (r * ((n : ℝ) - 2)) - 1 / (r ^ 2 * ((n : ℝ) - 3)) ≤
      fixationProb (starWeights n) (cliqueWeights n) r := by
  have hn3 : 3 ≤ n := by omega
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hγ : ∀ m, 1 ≤ m → m < n → 0 < scBias n r m := fun m _ _ => scBias_pos hr m
  set Z := scale (fun _ => (1 : ℝ)) (scBias n r) n with hZ
  have hZpos : 0 < Z := scale_one_pos hγ (by omega) le_rfl
  -- the fixation probability is at least `(1 - 1/n) / Z`
  have hsingle : ∀ v : Fin n, ({v} : Finset (Fin n)) ≠ univ := fun v h => by
    have := congrArg card h
    rw [card_singleton, card_univ, Fintype.card_fin] at this
    omega
  have hsc : ∑ v : Fin n, scFun n r {v} = ((n : ℝ) - 1) * (1 / Z) := by
    rw [← add_sum_erase univ _ (mem_univ (0 : Fin n)), scFun_of_ne (hsingle 0), erase_singleton,
      card_empty, hfun_zero, zero_add]
    have : ∀ v ∈ univ.erase (0 : Fin n), scFun n r {v} = 1 / Z := by
      intro v hv
      have h0v : (0 : Fin n) ∉ ({v} : Finset (Fin n)) := by
        simpa [eq_comm] using ne_of_mem_erase hv
      rw [scFun_of_ne (hsingle v), erase_eq_of_notMem h0v, card_singleton, hfun_one]
    rw [sum_congr rfl this, sum_const, card_erase_of_mem (mem_univ 0), card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hlow : (1 - 1 / (n : ℝ)) / Z ≤ fixationProb (starWeights n) (cliqueWeights n) r := by
    unfold fixationProb
    have hN : (0 : ℝ) < Fintype.card (Fin n) := by rw [Fintype.card_fin]; linarith
    rw [le_div_iff₀ hN]
    calc (1 - 1 / (n : ℝ)) / Z * Fintype.card (Fin n) = ∑ v : Fin n, scFun n r {v} := by
          rw [hsc, Fintype.card_fin]
          field_simp
      _ ≤ ∑ v, fixationFrom (starWeights n) (cliqueWeights n) r {v} :=
          sum_le_sum fun v _ => scFun_le_fixationFrom hn3 hr {v}
  -- the hypothesis on `r`
  set M := n - 4 with hM
  have hfacpos : (0 : ℝ) < (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos M
  have hfac1 : (1 : ℝ) ≤ (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos M
  have hkey : 1 < r ^ (M + 2) * M.factorial := by
    have hz : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hfacpos.le _) hrn hz
    rw [← Real.rpow_mul hfacpos.le, show -(1 : ℝ) / ((n : ℝ) - 2) * ((n : ℝ) - 2) = -1 by
      field_simp, Real.rpow_neg_one, show (n : ℝ) - 2 = ((M + 2 : ℕ) : ℝ) by
        rw [hM]; push_cast [Nat.cast_sub (show 4 ≤ n by omega)]; ring,
      Real.rpow_natCast] at h1
    rw [inv_lt_iff_one_lt_mul₀ hfacpos] at h1
    linarith
  have hM0 : 1 ≤ (M.factorial : ℝ) * r ^ M := by
    rcases le_or_gt 1 r with h | h
    · nlinarith [one_le_pow₀ h (n := M)]
    · have : r ^ (M + 2) ≤ r ^ M := pow_le_pow_of_le_one hr.le h.le (by omega)
      nlinarith
  have hM1 : 1 ≤ (M.factorial : ℝ) * r ^ (M + 1) := by
    rcases le_or_gt 1 r with h | h
    · nlinarith [one_le_pow₀ h (n := M + 1)]
    · have : r ^ (M + 2) ≤ r ^ (M + 1) := pow_le_pow_of_le_one hr.le h.le (by omega)
      nlinarith
  -- the values of `ρ` at `1` and `2`
  have hb1 : scBias n r 1 = 1 / (r * ((n : ℝ) - 2)) := by
    unfold scBias
    simp only [show 1 + 2 ≤ n by omega, ↓reduceIte]
    congr 2
    push_cast
    ring
  have hb2 : scBias n r 2 = 1 / (r * ((n : ℝ) - 3)) := by
    unfold scBias
    simp only [show 2 + 2 ≤ n by omega, ↓reduceIte]
    congr 2
    push_cast
    ring
  have hrho1 : rho (fun _ => (1 : ℝ)) (scBias n r) 1 = 1 / (r * ((n : ℝ) - 2)) := by
    rw [rho_one_succ, rho_zero, one_mul, hb1]
  have hrho2 : rho (fun _ => (1 : ℝ)) (scBias n r) 2 =
      1 / (r * ((n : ℝ) - 2)) * (1 / (r * ((n : ℝ) - 3))) := by
    rw [rho_one_succ, hrho1, hb2]
  -- every later `ρ` is at most `ρ 2`
  have hFpos : (0 : ℝ) < ((n - 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hle2 : ∀ k ∈ Ico 2 n, rho (fun _ => (1 : ℝ)) (scBias n r) k ≤
      rho (fun _ => (1 : ℝ)) (scBias n r) 2 := by
    intro k hk
    obtain ⟨hk2, hkn⟩ := mem_Ico.mp hk
    have h2 := rho_scBias (n := n) hr (k := 2) (by omega)
    rw [show n - 2 - 2 = M by omega] at h2
    rcases Nat.lt_or_ge (k + 1) n with hlt | hge
    · have hk' := rho_scBias (n := n) hr (k := k) (by omega)
      have hfs := factorial_sub_le hr (M := M) (j := k - 2) (by omega) hM0
      rw [show M - (k - 2) = n - 2 - k by omega] at hfs
      have hrk : r ^ k = r ^ 2 * r ^ (k - 2) := by rw [← pow_add]; congr 1; omega
      have hpk : 0 < r ^ k * ((n - 2).factorial : ℝ) := by positivity
      have hp2 : 0 < r ^ 2 := by positivity
      -- `ρ_k r^k F = (n-2-k)!` and `ρ_2 r^2 F = M!`
      have : rho (fun _ => (1 : ℝ)) (scBias n r) k * (r ^ k * ((n - 2).factorial : ℝ)) ≤
          rho (fun _ => (1 : ℝ)) (scBias n r) 2 * (r ^ k * ((n - 2).factorial : ℝ)) := by
        have e1 : rho (fun _ => (1 : ℝ)) (scBias n r) k * (r ^ k * ((n - 2).factorial : ℝ)) =
            ((n - 2 - k).factorial : ℝ) := by rw [← hk']; ring
        have e2 : rho (fun _ => (1 : ℝ)) (scBias n r) 2 * (r ^ k * ((n - 2).factorial : ℝ)) =
            M.factorial * r ^ (k - 2) := by
          rw [hrk, ← h2]
          ring
        rw [e1, e2]
        exact hfs
      exact le_of_mul_le_mul_right this hpk
    · obtain rfl : k = n - 1 := by omega
      have hk' := rho_scBias (n := n) hr (k := n - 2) (by omega)
      rw [show n - 2 - (n - 2) = 0 by omega, Nat.factorial_zero, Nat.cast_one] at hk'
      have hbn : scBias n r (n - 2 + 1) = 1 / r := by
        unfold scBias
        simp only [show ¬ (n - 2 + 1 + 2 ≤ n) by omega, ↓reduceIte]
      have hrn1 : rho (fun _ => (1 : ℝ)) (scBias n r) (n - 1) =
          rho (fun _ => (1 : ℝ)) (scBias n r) (n - 2) / r := by
        rw [show n - 1 = n - 2 + 1 by omega, rho_one_succ, hbn]
        ring
      rw [hrn1]
      have hrpow : r ^ (n - 2) = r ^ 2 * r ^ M := by rw [← pow_add]; congr 1; omega
      have hp : 0 < r ^ (n - 2) * ((n - 2).factorial : ℝ) * r := by positivity
      have : rho (fun _ => (1 : ℝ)) (scBias n r) (n - 2) / r *
          (r ^ (n - 2) * ((n - 2).factorial : ℝ) * r) ≤
          rho (fun _ => (1 : ℝ)) (scBias n r) 2 * (r ^ (n - 2) * ((n - 2).factorial : ℝ) * r) := by
        have e1 : rho (fun _ => (1 : ℝ)) (scBias n r) (n - 2) / r *
            (r ^ (n - 2) * ((n - 2).factorial : ℝ) * r) = 1 := by
          have : rho (fun _ => (1 : ℝ)) (scBias n r) (n - 2) / r *
              (r ^ (n - 2) * ((n - 2).factorial : ℝ) * r) =
              rho (fun _ => (1 : ℝ)) (scBias n r) (n - 2) * r ^ (n - 2) *
                ((n - 2).factorial : ℝ) := by
            field_simp
          rw [this, hk']
        have e2 : rho (fun _ => (1 : ℝ)) (scBias n r) 2 *
            (r ^ (n - 2) * ((n - 2).factorial : ℝ) * r) = M.factorial * r ^ (M + 1) := by
          rw [hrpow, ← h2]
          ring
        rw [e1, e2]
        exact hM1
      exact le_of_mul_le_mul_right this hp
  -- the bound on `Z`
  have hZle : Z ≤ 1 + 1 / (r * ((n : ℝ) - 2)) + 1 / (r ^ 2 * ((n : ℝ) - 3)) := by
    rw [hZ, scale, range_eq_Ico, ← sum_Ico_consecutive _ (show 0 ≤ 2 by omega)
      (show 2 ≤ n by omega)]
    have h01 : ∑ k ∈ Ico 0 2, rho (fun _ => (1 : ℝ)) (scBias n r) k =
        1 + 1 / (r * ((n : ℝ) - 2)) := by
      rw [show Ico 0 2 = {0, 1} by decide, sum_pair (by norm_num), rho_zero, hrho1]
    have hrest : ∑ k ∈ Ico 2 n, rho (fun _ => (1 : ℝ)) (scBias n r) k ≤
        1 / (r ^ 2 * ((n : ℝ) - 3)) := by
      calc ∑ k ∈ Ico 2 n, rho (fun _ => (1 : ℝ)) (scBias n r) k
          ≤ ∑ k ∈ Ico 2 n, rho (fun _ => (1 : ℝ)) (scBias n r) 2 := sum_le_sum hle2
        _ = 1 / (r ^ 2 * ((n : ℝ) - 3)) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul, hrho2, Nat.cast_sub (by omega)]
          have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
          have h3 : (n : ℝ) - 3 ≠ 0 := by linarith
          field_simp
          ring
    linarith
  -- the final inequality
  have hx0 : 0 ≤ 1 / (r * ((n : ℝ) - 2)) + 1 / (r ^ 2 * ((n : ℝ) - 3)) :=
    add_nonneg (div_nonneg zero_le_one (mul_nonneg hr.le (by linarith)))
      (div_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith)))
  have hc0 : 0 ≤ 1 - 1 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have hc1 : 1 - 1 / (n : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (n : ℝ) := by positivity
    linarith
  set x := 1 / (r * ((n : ℝ) - 2)) + 1 / (r ^ 2 * ((n : ℝ) - 3))
  have h1 : (1 - 1 / (n : ℝ)) / (1 + x) ≤ (1 - 1 / (n : ℝ)) / Z :=
    div_le_div_of_nonneg_left hc0 hZpos (by linarith)
  have h2 : (1 - 1 / (n : ℝ)) - x ≤ (1 - 1 / (n : ℝ)) / (1 + x) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  linarith

end StarClique

/-! ### Residents on the clique, mutants on the star -/

section CliqueStar

variable {n : ℕ} [NeZero n] {r : ℝ}

-- The backward biases of the comparison chain: `1 / r` at `1`, then `(m - 1) / r`.
private noncomputable def csBias (r : ℝ) (m : ℕ) : ℝ :=
  if m ≤ 1 then 1 / r else ((m : ℝ) - 1) / r

private theorem csBias_pos (hr : 0 < r) (m : ℕ) : 0 < csBias r m := by
  unfold csBias
  split_ifs with h
  · exact div_pos one_pos hr
  · have : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    exact div_pos (by linarith) hr

-- The comparison function: by the number of mutants, shifted by one on the sets of at least two
-- mutant leaves.
private noncomputable def csFun (n : ℕ) [NeZero n] (r : ℝ) (S : Finset (Fin n)) : ℝ :=
  if (0 : Fin n) ∈ S then hfun (csBias r) n #S
  else if #S ≤ 1 then hfun (csBias r) n #S else hfun (csBias r) n (#S + 1)

private theorem csFun_superharmonic (hn : 2 ≤ n) (hr : 0 < r) (S : Finset (Fin n))
    (hS0 : S ≠ ∅) (hSU : S ≠ univ) :
    ∑ T, transitionMatrix (cliqueWeights n) (starWeights n) r S T * csFun n r T ≤ csFun n r S := by
  have hR := cliqueWeights_mem_rowStochastic (n := n) hn
  have hM := starWeights_mem_rowStochastic (n := n) hn
  have hγ : ∀ m, 1 ≤ m → m < n → 0 < csBias r m := fun m _ _ => csBias_pos hr m
  have hn0 : 0 < n := by omega
  have key := sum_transitionMatrix_mul_sub hR hM hr S (csFun n r)
  have hF := sum_fitness_pos (V := Fin n) hr S
  suffices hnum : ∑ x ∈ S, ∑ y ∈ Sᶜ, (r * starWeights n x y *
      (csFun n r (insert y S) - csFun n r S) +
        cliqueWeights n y x * (csFun n r (S.erase x) - csFun n r S)) ≤ 0 by
    have := div_nonpos_of_nonpos_of_nonneg hnum hF.le
    linarith
  set K := hfun (csBias r) n with hK
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : ∀ x y : Fin n, x ≠ y → cliqueWeights n x y = 1 / ((n : ℝ) - 1) := fun x y h => by
    rw [cliqueWeights_apply, ite_eq_right_iff.mpr fun h' => absurd h' h]
  have hcardn : ∀ T : Finset (Fin n), #T ≤ n := fun T => by simpa using card_le_univ T
  have hmono : ∀ a b, a ≤ b → b ≤ n → K a ≤ K b := fun a b hab hb => hfun_mono hγ hn0 hab hb
  set m := #S with hm
  have hm1 : 1 ≤ m := card_pos.mpr (nonempty_iff_ne_empty.mpr hS0)
  have hmn : m + 1 ≤ n := by
    have := (card_lt_iff_ne_univ S).mpr hSU
    rw [Fintype.card_fin] at this
    omega
  -- the step relation of `K`
  have hstep : ∀ j, K (j + 2) - K (j + 1) = csBias r (j + 1) * (K (j + 1) - K j) :=
    fun j => hfun_step (csBias r) n j
  by_cases h0 : (0 : Fin n) ∈ S
  · -- the center is a mutant
    have huS : csFun n r S = K m := by simp [csFun, h0, ← hK, ← hm]
    have hup : ∀ y ∈ Sᶜ, csFun n r (insert y S) = K (m + 1) := by
      intro y hy
      have hy' : y ∉ S := mem_compl.mp hy
      simp [csFun, h0, card_insert_of_notMem hy', ← hK, ← hm]
    have hdownleaf : ∀ x ∈ S, x ≠ 0 → csFun n r (S.erase x) = K (m - 1) := by
      intro x hx hx0
      have h0' : (0 : Fin n) ∈ S.erase x := mem_erase.mpr ⟨Ne.symm hx0, h0⟩
      simp [csFun, h0', card_erase_of_mem hx, ← hK, ← hm]
    have hc0 : #(S.erase 0) = m - 1 := by rw [card_erase_of_mem h0]
    have h0' : (0 : Fin n) ∉ S.erase 0 := by simp
    -- the bracket that each `y` multiplies
    have hbracket : r * (K (m + 1) - K m) + (csFun n r (S.erase 0) - K m) +
        ((m - 1 : ℕ) : ℝ) * (K (m - 1) - K m) ≤ 0 := by
      rcases Nat.lt_or_ge m 2 with hm2 | hm2
      · obtain hm1' : m = 1 := by omega
        have hS1 : S.erase 0 = ∅ := by
          rw [← card_eq_zero, hc0]
          omega
        have hce : csFun n r (S.erase 0) = 0 := by
          rw [hS1]
          simp [csFun, hfun_zero]
        have h1 := hstep 0
        have hb : csBias r (0 + 1) = 1 / r := by simp [csBias]
        have hK0 : K 0 = 0 := hfun_zero _ _
        rw [hb, hK0] at h1
        rw [hce, hm1']
        simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, zero_add] at h1 ⊢
        have : r * (K 2 - K 1) = K 1 := by
          rw [h1]
          field_simp
          ring
        linarith
      · have h1 := hstep (m - 1)
        rw [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] at h1
        have hb : csBias r m = ((m : ℝ) - 1) / r := by
          unfold csBias
          simp only [show ¬ (m ≤ 1) by omega, ↓reduceIte]
        rw [hb] at h1
        have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hd : csFun n r (S.erase 0) ≤ K m := by
          unfold csFun
          simp only [h0', ↓reduceIte, hc0]
          split_ifs
          · exact hmono _ _ (by omega) (by omega)
          · exact hmono _ _ (by omega) (by omega)
        have : r * (K (m + 1) - K m) = ((m : ℝ) - 1) * (K m - K (m - 1)) := by
          rw [h1]
          field_simp
        rw [hcast]
        nlinarith
    -- each `y` contributes `1 / (n - 1)` times the bracket
    rw [sum_comm]
    refine sum_nonpos fun y hy => ?_
    have hy' : y ∉ S := mem_compl.mp hy
    have hy0 : y ≠ 0 := fun h => hy' (h ▸ h0)
    rw [← add_sum_erase S _ h0]
    have hrest : ∀ x ∈ S.erase 0, r * starWeights n x y * (csFun n r (insert y S) -
        csFun n r S) + cliqueWeights n y x * (csFun n r (S.erase x) - csFun n r S) =
        1 / ((n : ℝ) - 1) * (K (m - 1) - K m) := by
      intro x hx
      have hx0 : x ≠ 0 := ne_of_mem_erase hx
      have hxS : x ∈ S := mem_of_mem_erase hx
      have hyx : y ≠ x := fun h => hy' (h ▸ hxS)
      rw [starWeights_leaf hx0, hc y x hyx, hdownleaf x hxS hx0, huS]
      simp only [hy0, ↓reduceIte]
      ring
    rw [sum_congr rfl hrest, sum_const, hc0, nsmul_eq_mul, starWeights_center, hc y 0 hy0,
      hup y hy, huS]
    simp only [hy0, ↓reduceIte]
    have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
    have : r * (1 / ((n : ℝ) - 1)) * (K (m + 1) - K m) +
        1 / ((n : ℝ) - 1) * (csFun n r (S.erase 0) - K m) +
        ((m - 1 : ℕ) : ℝ) * (1 / ((n : ℝ) - 1) * (K (m - 1) - K m)) =
        1 / ((n : ℝ) - 1) * (r * (K (m + 1) - K m) + (csFun n r (S.erase 0) - K m) +
          ((m - 1 : ℕ) : ℝ) * (K (m - 1) - K m)) := by ring
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos hpos hbracket
  · -- the center is a resident
    refine sum_nonpos fun x hx => ?_
    have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
    have hmn' : m + 1 ≤ n := hmn
    have huS : csFun n r S = if m ≤ 1 then K m else K (m + 1) := by
      simp [csFun, h0, ← hK, ← hm]
    have hup0 : csFun n r (insert 0 S) = K (m + 1) := by
      simp [csFun, card_insert_of_notMem h0, ← hK, ← hm]
    have h0x : (0 : Fin n) ∉ S.erase x := fun h => h0 (mem_of_mem_erase h)
    have hdown : csFun n r (S.erase x) = if m - 1 ≤ 1 then K (m - 1) else K m := by
      simp only [csFun, h0x, ↓reduceIte, card_erase_of_mem hx, ← hK, ← hm]
      split_ifs <;> first | rfl | (congr 1; omega)
    have hterm0 : r * starWeights n x 0 * (csFun n r (insert 0 S) - csFun n r S) +
        cliqueWeights n 0 x * (csFun n r (S.erase x) - csFun n r S) =
        r * (K (m + 1) - csFun n r S) + 1 / ((n : ℝ) - 1) * (csFun n r (S.erase x) -
          csFun n r S) := by
      rw [starWeights_leaf hx0, hc 0 x (Ne.symm hx0), hup0]
      simp only [↓reduceIte]
      ring
    have hterm : ∀ y ∈ Sᶜ.erase 0, r * starWeights n x y * (csFun n r (insert y S) -
        csFun n r S) + cliqueWeights n y x * (csFun n r (S.erase x) - csFun n r S) =
        1 / ((n : ℝ) - 1) * (csFun n r (S.erase x) - csFun n r S) := by
      intro y hy
      have hy0 : y ≠ 0 := ne_of_mem_erase hy
      have hyx : y ≠ x := fun h => (mem_compl.mp (mem_of_mem_erase hy)) (h ▸ hx)
      rw [starWeights_leaf hx0, hc y x hyx]
      simp only [hy0, ↓reduceIte]
      ring
    rw [← add_sum_erase _ _ (mem_compl.mpr h0), hterm0, sum_congr rfl hterm, sum_const,
      card_erase_of_mem (mem_compl.mpr h0), card_compl, Fintype.card_fin, nsmul_eq_mul]
    have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
    have hcnt : (0 : ℝ) ≤ ((n - m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · obtain hm1' : m = 1 := by omega
      have hS1 : #S = 1 := by rw [← hm]; exact hm1'
      have hK0 : K 0 = 0 := hfun_zero _ _
      rw [huS, hdown, hm1', hS1]
      simp only [le_refl, ↓reduceIte, Nat.sub_self, zero_le_one, hK0,
        show (1 : ℕ) + 1 = 2 by rfl]
      have h1 := hstep 0
      have hb : csBias r (0 + 1) = 1 / r := by simp [csBias]
      rw [hb, hK0] at h1
      simp only [zero_add] at h1
      have hr2 : r * (K 2 - K 1) = K 1 := by
        rw [h1]
        field_simp
        ring
      have hcast : ((n - 1 - 1 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hcast, hr2]
      have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
      have : K 1 + 1 / ((n : ℝ) - 1) * (0 - K 1) + ((n : ℝ) - 2) * (1 / ((n : ℝ) - 1) * (0 - K 1)) =
          0 := by
        field_simp
        ring
      rw [this]
    · have hle : csFun n r (S.erase x) ≤ K (m + 1) := by
        rw [hdown]
        split_ifs
        · exact hmono _ _ (by omega) (by omega)
        · exact hmono _ _ (by omega) (by omega)
      rw [huS]
      simp only [show ¬ (m ≤ 1) by omega, ↓reduceIte, sub_self, mul_zero, zero_add]
      have : csFun n r (S.erase x) - K (m + 1) ≤ 0 := by linarith
      have h1 : 1 / ((n : ℝ) - 1) * (csFun n r (S.erase x) - K (m + 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hpos this
      nlinarith [mul_nonneg hcnt hpos]

omit [NeZero n] in
-- `ρ_k r^k = (k - 1)!` for `k ≥ 1`.
private theorem rho_csBias (hr : 0 < r) {k : ℕ} (hk : 1 ≤ k) :
    rho (fun _ => 1) (csBias r) k * r ^ k = ((k - 1).factorial : ℝ) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [rho_one_succ, rho_zero, csBias, hr.ne']
    · rw [rho_one_succ, pow_succ]
      have hb : csBias r (k + 1) = (k : ℝ) / r := by
        unfold csBias
        simp only [show ¬ (k + 1 ≤ 1) by omega, ↓reduceIte]
        push_cast
        ring
      have ih' := ih hk0
      rw [hb, show k + 1 - 1 = (k - 1) + 1 by omega, Nat.factorial_succ,
        show k - 1 + 1 = k by omega]
      push_cast
      rw [← ih']
      field_simp

/-- **Residents on the clique, mutants on the star.** For $n \ge 2$ vertices and a mutant fitness
$r > 0$, the fixation probability of a single mutant (`fixationProb`) with the clique $K_n$ as the
resident graph (`cliqueWeights`) and the star $S_n$ as the mutant graph (`starWeights`) is at most
$r^{n-1} / (n - 2)!$.

Source: T. Melissourgos, S. E. Nikoletseas, C. L. Raptopoulos and P. G. Spirakis, "An extension
of the Moran process using type-specific connection graphs", J. Comput. System Sci. 124 (2022)
77–96, numbering of arXiv:1710.07365v3 (the version read), Section 6, "Star vs Clique",
Theorem 14. -/
theorem fixationProb_clique_star_le (n : ℕ) [NeZero n] (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    fixationProb (cliqueWeights n) (starWeights n) r ≤ r ^ (n - 1) / (n - 2).factorial := by
  have hR := cliqueWeights_mem_rowStochastic (n := n) hn
  have hM := starWeights_mem_rowStochastic (n := n) hn
  have hγ : ∀ m, 1 ≤ m → m < n → 0 < csBias r m := fun m _ _ => csBias_pos hr m
  have hn0 : 0 < n := by omega
  set K := hfun (csBias r) n with hK
  have hK0 : K 0 = 0 := hfun_zero _ _
  have hKn : K n = 1 := hfun_self hγ hn0
  have hKnn : ∀ k, 0 ≤ K k := fun k => by
    have hrho : ∀ j, 0 ≤ rho (fun _ => (1 : ℝ)) (csBias r) j := fun j => by
      unfold rho
      exact prod_nonneg fun i _ => div_nonneg (csBias_pos hr _).le zero_le_one
    exact div_nonneg (sum_nonneg fun j _ => hrho j) (sum_nonneg fun j _ => hrho j)
  -- every single mutant has fixation probability at most `K 1`
  have hsingle : ∀ v : Fin n, fixationFrom (cliqueWeights n) (starWeights n) r {v} ≤ K 1 := by
    intro v
    have h := fixationFrom_le_of_superharmonic hR hM hr (u := csFun n r)
      (fun T => by unfold csFun; split_ifs <;> exact hKnn _)
      (by simp [csFun, hK0, ← hK]) (by simp [csFun, hKn, ← hK])
      (fun T hT0 hTU => csFun_superharmonic hn hr T hT0 hTU) {v}
    have hv : csFun n r {v} = K 1 := by
      unfold csFun
      split_ifs <;> simp_all
    rwa [hv] at h
  have hfp : fixationProb (cliqueWeights n) (starWeights n) r ≤ K 1 := by
    unfold fixationProb
    rw [div_le_iff₀ (by rw [Fintype.card_fin]; exact_mod_cast hn0)]
    calc ∑ v, fixationFrom (cliqueWeights n) (starWeights n) r {v} ≤ ∑ _v : Fin n, K 1 :=
          sum_le_sum fun v _ => hsingle v
      _ = K 1 * Fintype.card (Fin n) := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  -- `K 1 = 1 / Z` with `Z ≥ ρ_{n-1} = (n - 2)! / r^{n-1}`
  have hZ : ((n - 2).factorial : ℝ) / r ^ (n - 1) ≤ scale (fun _ => (1 : ℝ)) (csBias r) n := by
    have hρ := rho_csBias (r := r) hr (k := n - 1) (by omega)
    rw [show n - 1 - 1 = n - 2 by omega] at hρ
    have hle : rho (fun _ => (1 : ℝ)) (csBias r) (n - 1) ≤
        scale (fun _ => (1 : ℝ)) (csBias r) n := by
      unfold scale
      exact single_le_sum (f := fun j => rho (fun _ => (1 : ℝ)) (csBias r) j)
        (fun j hj => (rho_one_pos hγ (mem_range.mp hj)).le) (mem_range.mpr (by omega))
    have hpow : 0 < r ^ (n - 1) := pow_pos hr _
    rw [div_le_iff₀ hpow, ← hρ]
    nlinarith [hle]
  have hfac : (0 : ℝ) < (n - 2).factorial := by exact_mod_cast Nat.factorial_pos _
  have hpow : 0 < r ^ (n - 1) := pow_pos hr _
  have hK1 : K 1 = 1 / scale (fun _ => (1 : ℝ)) (csBias r) n := hfun_one _ _
  have hZpos : 0 < scale (fun _ => (1 : ℝ)) (csBias r) n := lt_of_lt_of_le (by positivity) hZ
  calc fixationProb (cliqueWeights n) (starWeights n) r ≤ K 1 := hfp
    _ = 1 / scale (fun _ => (1 : ℝ)) (csBias r) n := hK1
    _ ≤ 1 / (((n - 2).factorial : ℝ) / r ^ (n - 1)) :=
        one_div_le_one_div_of_le (by positivity) hZ
    _ = r ^ (n - 1) / (n - 2).factorial := by rw [one_div_div]

end CliqueStar

/-! ### Exponentially small and nearly certain fixation -/

section Extreme

-- For large `n`, `r > ((n - 4)!)^{-1/(n-2)}`.
private theorem eventually_star_clique_hyp {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ((n - 4).factorial : ℝ) ^ (-(1 : ℝ) / ((n : ℝ) - 2)) < r := by
  have hlim := (FloorSemiring.tendsto_pow_div_factorial_atTop (K := ℝ) r⁻¹).comp
    (tendsto_sub_atTop_nat 4)
  have hr2 : 0 < r ^ 2 := by positivity
  filter_upwards [hlim.eventually (gt_mem_nhds hr2), eventually_ge_atTop 5] with n hn hn5
  simp only [Function.comp] at hn
  set m := n - 4 with hm
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  -- `1 < r^{n-2} m!`
  have h1 : 1 < r ^ (n - 2) * m.factorial := by
    rw [div_lt_iff₀ hfac, inv_pow] at hn
    have hpow : r ^ (n - 2) = r ^ 2 * r ^ m := by rw [← pow_add]; congr 1; omega
    rw [hpow]
    have hrm : 0 < r ^ m := pow_pos hr m
    have : (r ^ m)⁻¹ * r ^ m = 1 := inv_mul_cancel₀ hrm.ne'
    nlinarith
  have hz : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (5 : ℝ) ≤ n := by exact_mod_cast hn5
    linarith
  have hcast : (n : ℝ) - 2 = ((n - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  -- take the `1/(n-2)`-th power of `(m!)⁻¹ < r^{n-2}`
  have h2 : (m.factorial : ℝ)⁻¹ < r ^ (n - 2) := by
    rw [inv_lt_iff_one_lt_mul₀ hfac]
    linarith
  have h3 := Real.rpow_lt_rpow (inv_nonneg.mpr hfac.le) h2 (one_div_pos.mpr hz)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← hcast, mul_one_div_cancel hz.ne',
    Real.rpow_one, Real.inv_rpow hfac.le, ← Real.rpow_neg hfac.le] at h3
  convert h3 using 2
  ring

/-- **Exponentially small and nearly certain fixation.** For every constant mutant fitness
$r > 0$, with $n + 1$ vertices:
1. residents on the clique and mutants on the star (`cliqueWeights`, `starWeights`) give a
   fixation probability of a single mutant smaller than any exponentially small quantity: for
   every $a > 1$, $a^{n+1} f(K_{n+1}, S_{n+1}; r) \to 0$ as $n \to \infty$;
2. residents on the star and mutants on the clique give a fixation probability at least
   $1 - C/(n+1)$ for a constant $C$ and all large $n$.

The two readings with explicit quantifiers are derived here.

Source's version: Melissourgos, Nikoletseas, Raptopoulos and Spirakis state that there is a pair
of graphs whose fixation probability is $o(a^{-n})$ for constant $a > 1$ and constant $r$, and a
pair of families of graphs whose fixation probability is at least $1 - O(1/n)$ for constant
$r > 0$ (Theorem 15), from their Theorems 11 and 14.

Source: T. Melissourgos, S. E. Nikoletseas, C. L. Raptopoulos and P. G. Spirakis, "An extension
of the Moran process using type-specific connection graphs", J. Comput. System Sci. 124 (2022)
77–96, numbering of arXiv:1710.07365v3 (the version read), Section 6, Theorem 15. -/
theorem fixationProb_extreme_pairs {r : ℝ} (hr : 0 < r) :
    (∀ a : ℝ, 1 < a → Tendsto (fun n : ℕ => a ^ (n + 1) *
      fixationProb (cliqueWeights (n + 1)) (starWeights (n + 1)) r) atTop (𝓝 0)) ∧
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, 1 - C / ((n : ℝ) + 1) ≤
      fixationProb (starWeights (n + 1)) (cliqueWeights (n + 1)) r := by
  refine ⟨fun a ha => ?_, ?_⟩
  · -- `0 ≤ a^{n+1} f ≤ a² r (a r)^{n-1} / (n-1)!`
    have ha0 : 0 < a := by linarith
    have hlim := ((FloorSemiring.tendsto_pow_div_factorial_atTop (K := ℝ) (a * r)).comp
      (tendsto_sub_atTop_nat 1)).const_mul (a ^ 2 * r)
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact mul_nonneg (by positivity) (fixationProb_nonneg (cliqueWeights_mem_rowStochastic
        (by omega)) (starWeights_mem_rowStochastic (by omega)) hr).2
    · filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hle := fixationProb_clique_star_le (m + 1 + 1) (by omega) hr
      simp only [Nat.add_sub_cancel, show m + 1 + 1 - 2 = m by omega] at hle
      simp only [Function.comp, Nat.add_sub_cancel]
      calc a ^ (m + 1 + 1) * fixationProb (cliqueWeights (m + 1 + 1)) (starWeights (m + 1 + 1)) r
          ≤ a ^ (m + 1 + 1) * (r ^ (m + 1) / m.factorial) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = a ^ 2 * r * ((a * r) ^ m / m.factorial) := by
            rw [mul_pow]
            ring
  · -- from the star/clique bound, with `1/(N-2) ≤ 2/N` and `1/(N-3) ≤ 2/N` for `N ≥ 6`
    refine ⟨1 + 2 / r + 2 / r ^ 2, ?_⟩
    have hhyp := (tendsto_add_atTop_nat 1).eventually (eventually_star_clique_hyp hr)
    filter_upwards [hhyp, eventually_ge_atTop 5] with n hn hn5
    have h := fixationProb_star_clique_ge (n + 1) (by omega) hr hn
    push_cast at h ⊢
    have hN : (6 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (5 : ℝ) ≤ n := by exact_mod_cast hn5
      linarith
    have h1 : 1 / (r * ((n : ℝ) + 1 - 2)) ≤ 2 / r / ((n : ℝ) + 1) := by
      rw [div_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
      nlinarith
    have h2 : 1 / (r ^ 2 * ((n : ℝ) + 1 - 3)) ≤ 2 / r ^ 2 / ((n : ℝ) + 1) := by
      rw [div_div, div_le_div_iff₀ (by have := pow_pos hr 2; nlinarith) (by positivity)]
      have := pow_pos hr 2
      nlinarith
    have h3 : (1 + 2 / r + 2 / r ^ 2) / ((n : ℝ) + 1) =
        1 / ((n : ℝ) + 1) + 2 / r / ((n : ℝ) + 1) + 2 / r ^ 2 / ((n : ℝ) + 1) := by ring
    linarith

/-- **The upper bound is asymptotically tight.** For every constant mutant fitness $r > 0$,
$1 - 1/(r + n + 1)$ minus the fixation probability of a single mutant (`fixationProb`) with
residents on the star (`starWeights`) and mutants on the clique (`cliqueWeights`) on $n + 1$
vertices tends to $0$ as $n \to \infty$. This reading with explicit quantifiers is derived here.

Source's version: Melissourgos, Nikoletseas, Raptopoulos and Spirakis state that the bound
$1 - 1/(r + n)$ is asymptotically tight for constant $r$, by their Theorem 11 (Theorem 8).

Source: T. Melissourgos, S. E. Nikoletseas, C. L. Raptopoulos and P. G. Spirakis, "An extension
of the Moran process using type-specific connection graphs", J. Comput. System Sci. 124 (2022)
77–96, numbering of arXiv:1710.07365v3 (the version read), Section 5, Theorem 8, and Section 6,
Theorem 11. -/
theorem fixationProb_le_tight {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => (1 - 1 / (r + ((n + 1 : ℕ) : ℝ))) -
      fixationProb (starWeights (n + 1)) (cliqueWeights (n + 1)) r) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := (fixationProb_extreme_pairs hr).2
  have hlim : Tendsto (fun n : ℕ => C / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    rw [mul_one_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h := (fixationProb_le (starWeights_mem_rowStochastic (n := n + 1) (by omega))
      (cliqueWeights_mem_rowStochastic (by omega)) starWeights_diag hr).2
    rw [Fintype.card_fin] at h
    linarith
  · filter_upwards [hC] with n hn
    have : 0 ≤ 1 / (r + ((n + 1 : ℕ) : ℝ)) := by positivity
    linarith

end Extreme

/-! ### Undirected residents against clique mutants -/

section UndirectedClique

variable {n : ℕ} {c r : ℝ}

-- The backward biases of the comparison chain: `(c/r) (n - 1) / max(m, n - m)`.
private noncomputable def ucBias (n : ℕ) (c r : ℝ) (m : ℕ) : ℝ :=
  c / r * ((n : ℝ) - 1) / max (m : ℝ) ((n : ℝ) - m)

private theorem ucBias_pos (hn : 2 ≤ n) (hc : 0 < c) (hr : 0 < r) {m : ℕ} (hm : 1 ≤ m) :
    0 < ucBias n c r m := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold ucBias
  exact div_pos (mul_pos (div_pos hc hr) (by linarith)) (lt_of_lt_of_le (by linarith)
    (le_max_left _ _))

-- The ratio bound forces `c ≥ 1`.
private theorem one_le_of_ratio [NeZero n] {WR : Matrix (Fin n) (Fin n) ℝ}
    (hR : WR ∈ Matrix.rowStochastic ℝ (Fin n)) (hratio : ∀ x y, WR x y ≤ c * WR y x) : 1 ≤ c := by
  have hnn : ∀ x y, 0 ≤ WR x y := fun x y => Matrix.nonneg_of_mem_rowStochastic hR
  obtain ⟨y, hy⟩ : ∃ y, 0 < WR 0 y := by
    by_contra h
    push Not at h
    have : ∑ y, WR 0 y = 0 := sum_eq_zero fun y _ => le_antisymm (h y) (hnn 0 y)
    rw [Matrix.sum_row_of_mem_rowStochastic hR] at this
    exact one_ne_zero this
  have h1 := hratio 0 y
  have h2 := hratio y 0
  have hc0 : 0 < c := by
    by_contra hc
    push Not at hc
    nlinarith [hnn y 0]
  have hy0 : 0 < WR y 0 := by
    by_contra h
    push Not at h
    nlinarith
  nlinarith

-- The flux of residents onto mutants across `S` is at most `c min(|S|, n - |S|)`.
private theorem resident_flux_le {WR : Matrix (Fin n) (Fin n) ℝ}
    (hR : WR ∈ Matrix.rowStochastic ℝ (Fin n)) (hc1 : 1 ≤ c)
    (hratio : ∀ x y, WR x y ≤ c * WR y x) (S : Finset (Fin n)) :
    ∑ x ∈ S, ∑ y ∈ Sᶜ, WR y x ≤ c * min (#S : ℝ) ((n : ℝ) - #S) := by
  have hrow := Matrix.sum_row_of_mem_rowStochastic hR
  have hnn : ∀ x y, 0 ≤ WR x y := fun x y => Matrix.nonneg_of_mem_rowStochastic hR
  -- at most `c |S|`
  have h1 : ∑ x ∈ S, ∑ y ∈ Sᶜ, WR y x ≤ c * #S := by
    calc ∑ x ∈ S, ∑ y ∈ Sᶜ, WR y x ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ, c * WR x y :=
          sum_le_sum fun x _ => sum_le_sum fun y _ => hratio y x
      _ ≤ ∑ x ∈ S, c * ∑ y, WR x y := by
          refine sum_le_sum fun x _ => ?_
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun y _ _ => hnn x y) (by linarith)
      _ = c * #S := by simp [hrow, mul_comm]
  -- at most `n - |S|`
  have h2 : ∑ x ∈ S, ∑ y ∈ Sᶜ, WR y x ≤ (n : ℝ) - #S := by
    rw [sum_comm]
    calc ∑ y ∈ Sᶜ, ∑ x ∈ S, WR y x ≤ ∑ y ∈ Sᶜ, ∑ x, WR y x :=
          sum_le_sum fun y _ => sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun x _ _ => hnn y x
      _ = (n : ℝ) - #S := by
          simp only [hrow, sum_const, card_compl, Fintype.card_fin, nsmul_eq_mul, mul_one]
          rw [Nat.cast_sub (card_le_univ S |>.trans (by simp))]
  rcases le_total (#S : ℝ) ((n : ℝ) - #S) with h | h
  · rw [min_eq_left h]
    exact h1
  · rw [min_eq_right h]
    have : (0 : ℝ) ≤ (n : ℝ) - #S := by
      have := card_le_univ S
      rw [Fintype.card_fin] at this
      have : (#S : ℝ) ≤ n := by exact_mod_cast this
      linarith
    nlinarith

-- The comparison function: the absorption probability of the comparison chain from the number
-- of mutants.
private noncomputable def ucFun (n : ℕ) (c r : ℝ) (S : Finset (Fin n)) : ℝ :=
  hfun (ucBias n c r) n #S

private theorem ucFun_subharmonic (hn : 2 ≤ n) (hc1 : 1 ≤ c) (hr : 0 < r)
    {WR : Matrix (Fin n) (Fin n) ℝ} (hR : WR ∈ Matrix.rowStochastic ℝ (Fin n))
    (hratio : ∀ x y, WR x y ≤ c * WR y x) (S : Finset (Fin n)) (hS0 : S ≠ ∅) (hSU : S ≠ univ) :
    ucFun n c r S ≤ ∑ T, transitionMatrix WR (cliqueWeights n) r S T * ucFun n c r T := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hM := cliqueWeights_mem_rowStochastic hn
  have hc : 0 < c := by linarith
  have hγ : ∀ m, 1 ≤ m → m < n → 0 < ucBias n c r m := fun m hm _ => ucBias_pos hn hc hr hm
  have hn0 : 0 < n := by omega
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have key := sum_transitionMatrix_mul_sub hR hM hr S (ucFun n c r)
  have hF := sum_fitness_pos (V := Fin n) hr S
  set i := #S with hi
  have hi1 : 1 ≤ i := card_pos.mpr (nonempty_iff_ne_empty.mpr hS0)
  have hin : i + 1 ≤ n := by
    have := (card_lt_iff_ne_univ S).mpr hSU
    rw [Fintype.card_fin] at this
    omega
  set H := hfun (ucBias n c r) n with hH
  have hterm : ∀ x ∈ S, ∀ y ∈ Sᶜ, r * cliqueWeights n x y * (ucFun n c r (insert y S) -
      ucFun n c r S) + WR y x * (ucFun n c r (S.erase x) - ucFun n c r S) =
      r / ((n : ℝ) - 1) * (H (i + 1) - H i) + WR y x * (H (i - 1) - H i) := by
    intro x hx y hy
    have hy' : y ∉ S := mem_compl.mp hy
    have hxy : x ≠ y := fun h => hy' (h ▸ hx)
    simp only [ucFun, cliqueWeights_apply, hxy, ↓reduceIte, card_insert_of_notMem hy',
      card_erase_of_mem hx, ← hH, ← hi]
    ring
  have hsum : ∑ x ∈ S, ∑ y ∈ Sᶜ, (r * cliqueWeights n x y * (ucFun n c r (insert y S) -
      ucFun n c r S) + WR y x * (ucFun n c r (S.erase x) - ucFun n c r S)) =
      r / ((n : ℝ) - 1) * ((i : ℝ) * ((n : ℝ) - i)) * (H (i + 1) - H i) -
        (∑ x ∈ S, ∑ y ∈ Sᶜ, WR y x) * (H i - H (i - 1)) := by
    rw [sum_congr rfl fun x hx => sum_congr rfl fun y hy => hterm x hx y hy]
    simp only [sum_add_distrib, sum_const, card_compl, Fintype.card_fin, nsmul_eq_mul, ← sum_mul,
      ← hi]
    rw [Nat.cast_sub (by omega)]
    ring
  -- the step relation and the flux bound
  have hstep := hfun_step (ucBias n c r) n (i - 1)
  rw [show i - 1 + 2 = i + 1 by omega, show i - 1 + 1 = i by omega] at hstep
  have hΔ : 0 ≤ H i - H (i - 1) := by
    have := hfun_mono hγ hn0 (show i - 1 ≤ i by omega) (by omega)
    linarith
  have hD := resident_flux_le hR hc1 hratio S
  rw [← hi] at hD
  have hmax : 0 < max (i : ℝ) ((n : ℝ) - i) := lt_of_lt_of_le (by
    have : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    linarith) (le_max_left _ _)
  have hcoef : r / ((n : ℝ) - 1) * ((i : ℝ) * ((n : ℝ) - i)) * ucBias n c r i =
      c * min (i : ℝ) ((n : ℝ) - i) := by
    unfold ucBias
    rw [← min_mul_max (i : ℝ) ((n : ℝ) - i)]
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have hnum : 0 ≤ r / ((n : ℝ) - 1) * ((i : ℝ) * ((n : ℝ) - i)) * (H (i + 1) - H i) -
      (∑ x ∈ S, ∑ y ∈ Sᶜ, WR y x) * (H i - H (i - 1)) := by
    rw [hstep, ← mul_assoc, hcoef]
    nlinarith
  rw [hsum] at key
  have := div_nonneg hnum hF.le
  linarith

-- The terms of the scale function of the comparison chain, extended by `0`.
private noncomputable def ucTerm (c r : ℝ) (n k : ℕ) : ℝ :=
  if k < n then rho (fun _ => 1) (ucBias n c r) k else 0

private theorem scale_ucBias_eq_tsum (n : ℕ) :
    scale (fun _ => 1) (ucBias n c r) n = ∑' k, ucTerm c r n k := by
  rw [tsum_eq_sum (s := range n) fun k hk => by simp [ucTerm, mem_range.not.mp hk]]
  unfold scale
  exact sum_congr rfl fun k hk => by simp [ucTerm, mem_range.mp hk]

-- Each bias is at most `2c/r`.
private theorem ucBias_le (hn : 2 ≤ n) (hc : 0 < c) (hr : 0 < r) (m : ℕ) :
    ucBias n c r m ≤ 2 * c / r := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hM : (n : ℝ) / 2 ≤ max (m : ℝ) ((n : ℝ) - m) := by
    rcases le_total (m : ℝ) ((n : ℝ) - m) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hMpos : 0 < max (m : ℝ) ((n : ℝ) - m) := lt_of_lt_of_le (by linarith) hM
  unfold ucBias
  rw [div_le_iff₀ hMpos]
  have hcr : 0 < c / r := div_pos hc hr
  have : 2 * c / r = 2 * (c / r) := by ring
  rw [this]
  nlinarith

-- The terms converge to those of the geometric series of ratio `c/r`.
private theorem tendsto_ucTerm (k : ℕ) :
    Tendsto (fun n => ucTerm c r n k) atTop (𝓝 ((c / r) ^ k)) := by
  have hfac : ∀ m : ℕ, Tendsto (fun n : ℕ => c / r * ((n : ℝ) - 1) / ((n : ℝ) - (m + 1)))
      atTop (𝓝 (c / r)) := by
    intro m
    have hden : Tendsto (fun n : ℕ => (n : ℝ) - (m + 1)) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-((m : ℝ) + 1)) tendsto_natCast_atTop_atTop).congr
        fun n => by ring
    have h0 : Tendsto (fun n : ℕ => (m : ℝ) / ((n : ℝ) - (m + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    have h1 := (h0.const_add 1).const_mul (c / r)
    rw [add_zero, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (m + 1)] with n hn
    have : (0 : ℝ) < (n : ℝ) - (m + 1) := by
      have : ((m + 1 : ℕ) : ℝ) < n := by exact_mod_cast hn
      push_cast at this
      linarith
    field_simp
    ring
  have hprod := tendsto_finsetProd (range k) fun m _ => hfac m
  rw [prod_const, card_range] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (2 * k + 1)] with n hn
  have hk : k < n := by omega
  simp only [ucTerm, hk, ↓reduceIte, rho, div_one]
  refine prod_congr rfl fun m hm => ?_
  have hm' : m < k := mem_range.mp hm
  unfold ucBias
  congr 1
  have : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) - (m + 1 : ℕ) := by
    have : 2 * (m + 1) ≤ n := by omega
    have : ((2 * (m + 1) : ℕ) : ℝ) ≤ n := by exact_mod_cast this
    push_cast at this ⊢
    linarith
  rw [max_eq_right this]
  push_cast
  ring

/-- **Undirected residents against clique mutants.** Let $c$ and $r$ be reals with $r > 2c$. For
every $\varepsilon > 0$ there is $N_0$ such that, for every $n \ge N_0$ and every row-stochastic
weight matrix $W_R$ on `Fin n` with $w^R_{xy} \le c w^R_{yx}$ for all $x$ and $y$, the fixation
probability of a single mutant (`fixationProb`) with residents on $W_R$ and mutants on the clique
$K_n$ (`cliqueWeights`) is at least $1 - c/r - \varepsilon$. The hypothesis on $W_R$ says that its
graph is undirected and that the two weights of each edge have ratio at most $c$. This reading
with explicit quantifiers, uniform over $W_R$, is derived here.

Source's version: Melissourgos, Nikoletseas, Raptopoulos and Spirakis state, for an undirected
unweighted resident graph $G_R$, whose weights are $w^R_{xy} = 1 / \deg x$ on its edges, with
$w^R_{xy} / w^R_{yx} \le c$ on every edge, so that $c$ is at least the largest ratio
$\deg y / \deg x$ of the degrees of adjacent vertices, and $G_M = K_n$, a lower bound on the
fixation probability that tends to $1 - c/r$ as $n \to \infty$ when $r > 2c$ (Theorem 16).

Source: T. Melissourgos, S. E. Nikoletseas, C. L. Raptopoulos and P. G. Spirakis, "An extension
of the Moran process using type-specific connection graphs", J. Comput. System Sci. 124 (2022)
77–96, numbering of arXiv:1710.07365v3 (the version read), Section 6, "Arbitrary Undirected Graphs
vs Clique", Theorem 16; the weighted case and the quantified reading are derived here. -/
theorem fixationProb_undirected_clique_ge {c r : ℝ} (hcr : 2 * c < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ WR : Matrix (Fin n) (Fin n) ℝ, WR ∈ Matrix.rowStochastic ℝ (Fin n) →
      (∀ x y, WR x y ≤ c * WR y x) → 1 - c / r - ε ≤ fixationProb WR (cliqueWeights n) r := by
  -- no weight matrix satisfies the hypothesis when `c < 1`
  by_cases hc1 : 1 ≤ c
  swap
  · refine ⟨1, fun n hn WR hR hratio => absurd ?_ hc1⟩
    have : NeZero n := ⟨by omega⟩
    exact one_le_of_ratio hR hratio
  have hc : 0 < c := by linarith
  have hr : 0 < r := by linarith
  have hq0 : 0 ≤ c / r := (div_pos hc hr).le
  have hq1 : c / r < 1 := by rw [div_lt_one hr]; linarith
  have h2q : 2 * c / r < 1 := by rw [div_lt_one hr]; exact hcr
  -- the scale functions converge to `(1 - c/r)⁻¹`
  have hZ : Tendsto (fun n => scale (fun _ => (1 : ℝ)) (ucBias n c r) n) atTop
      (𝓝 (1 - c / r)⁻¹) := by
    rw [← tsum_geometric_of_lt_one hq0 hq1]
    refine (tendsto_tsum_of_dominated_convergence (bound := fun k => (2 * c / r) ^ k)
      (summable_geometric_of_lt_one (by positivity) h2q) tendsto_ucTerm ?_).congr
      fun n => (scale_ucBias_eq_tsum n).symm
    filter_upwards [eventually_ge_atTop 2] with n hn k
    unfold ucTerm
    split_ifs with hk
    · have hpos : ∀ m ∈ range k, 0 ≤ ucBias n c r (m + 1) / 1 := fun m _ =>
        div_nonneg (ucBias_pos hn hc hr (by omega)).le zero_le_one
      have hρ : rho (fun _ => (1 : ℝ)) (ucBias n c r) k =
          ∏ m ∈ range k, ucBias n c r (m + 1) / 1 := rfl
      rw [hρ, Real.norm_of_nonneg (prod_nonneg hpos)]
      calc ∏ m ∈ range k, ucBias n c r (m + 1) / 1
          ≤ ∏ _m ∈ range k, 2 * c / r := Finset.prod_le_prod₀ hpos fun m _ => by
            rw [div_one]; exact ucBias_le hn hc hr _
        _ = (2 * c / r) ^ k := by rw [prod_const, card_range]
    · rw [norm_zero]
      positivity
  have hlim : Tendsto (fun n => (scale (fun _ => (1 : ℝ)) (ucBias n c r) n)⁻¹) atTop
      (𝓝 (1 - c / r)) := by
    have := hZ.inv₀ (inv_ne_zero (by linarith))
    rwa [inv_inv] at this
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlim.eventually (lt_mem_nhds
    (show 1 - c / r - ε < 1 - c / r by linarith)))
  refine ⟨max N₁ 2, fun n hn WR hR hratio => ?_⟩
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hγ : ∀ m, 1 ≤ m → m < n → 0 < ucBias n c r m := fun m hm _ => ucBias_pos hn2 hc hr hm
  -- every single mutant has fixation probability at least `1 / Z`
  have hsingle : ∀ v : Fin n, (scale (fun _ => (1 : ℝ)) (ucBias n c r) n)⁻¹ ≤
      fixationFrom WR (cliqueWeights n) r {v} := by
    intro v
    have hne : (∅ : Finset (Fin n)) ≠ univ := (univ_nonempty (α := Fin n)).ne_empty.symm
    have h := le_fixationFrom_of_subharmonic hR (cliqueWeights_mem_rowStochastic hn2)
      (cliqueWeights_irreducible hn2) hr (u := ucFun n c r) (by simp [ucFun, hfun_zero])
      (by simp [ucFun, hfun_self hγ (by omega)])
      (fun T hT0 hTU => ucFun_subharmonic hn2 hc1 hr hR hratio T hT0 hTU) {v}
    rwa [ucFun, card_singleton, hfun_one, one_div] at h
  have hfp : (scale (fun _ => (1 : ℝ)) (ucBias n c r) n)⁻¹ ≤
      fixationProb WR (cliqueWeights n) r := by
    unfold fixationProb
    rw [le_div_iff₀ (by rw [Fintype.card_fin]; exact_mod_cast (show 0 < n by omega))]
    calc (scale (fun _ => (1 : ℝ)) (ucBias n c r) n)⁻¹ * Fintype.card (Fin n) =
        ∑ _v : Fin n, (scale (fun _ => (1 : ℝ)) (ucBias n c r) n)⁻¹ := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ v, fixationFrom WR (cliqueWeights n) r {v} := sum_le_sum fun v _ => hsingle v
  have := hN₁ n (le_of_max_le_left hn)
  linarith

end UndirectedClique

/-! ### Absorption time -/

section Absorption

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Expected absorption time of the two-graph Moran process.** For real matrices $W_R$ and $W_M$
on a finite vertex set $V$, a real $r$ and a set $S$ of vertices, the sum over $t \ge 0$ of
$\sum_T P^t(S, T)$ over the sets $T$ other than $\emptyset$ and $V$, where $P$ is
`transitionMatrix WR WM r`; the sum is read as $0$ unless the series converges absolutely. When
$W_R$ and $W_M$ are row-stochastic, $r > 0$ and $V$ is nonempty, $P$ is a stochastic matrix under
which $\emptyset$ and $V$ are absorbing, the term of index $t$ is the probability $P(\tau > t)$
that the process started from $S$ has not reached $\emptyset$ or $V$ by step $t$, and the sum,
when the series converges, is the expected value of the absorption time $\tau$.

Source: introduced here, for the absorption time $\tau$ of T. Melissourgos, S. E. Nikoletseas,
C. L. Raptopoulos and P. G. Spirakis, "An extension of the Moran process using type-specific
connection graphs", J. Comput. System Sci. 124 (2022) 77–96, numbering of arXiv:1710.07365v3 (the
version read), Section 7, which is stated there for the row-stochastic weight matrices of strongly
connected directed graphs and $r > 0$. -/
noncomputable def absorptionTime (WR WM : Matrix V V ℝ) (r : ℝ) (S : Finset V) : ℝ :=
  ∑' t : ℕ, ∑ T ∈ univ.filter (fun T : Finset V => T ≠ ∅ ∧ T ≠ univ),
    (transitionMatrix WR WM r ^ t) S T

-- A nonnegative potential that drops by at least `1` in expectation outside the absorbing states
-- and does not grow at them bounds the partial sums of the probabilities of not being absorbed.
private theorem sum_pow_le_of_potential {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) (A : Finset ι) {φ : ι → ℝ} (hφ : ∀ s, 0 ≤ φ s)
    (hdrop : ∀ s, ∑ s', P s s' * φ s' ≤ φ s - if s ∈ A then 1 else 0) (x : ι) (N : ℕ) :
    ∑ t ∈ range N, ∑ s ∈ A, (P ^ t) x s ≤ φ x := by
  have hnn : ∀ t s, 0 ≤ (P ^ t) x s := fun t s =>
    Matrix.nonneg_of_mem_rowStochastic (pow_mem hP t)
  -- the expected potential after `t` steps
  set m : ℕ → ℝ := fun t => ∑ s, (P ^ t) x s * φ s with hm
  have hstep : ∀ t, m (t + 1) ≤ m t - ∑ s ∈ A, (P ^ t) x s := by
    intro t
    simp only [hm, pow_succ, Matrix.mul_apply, sum_mul]
    rw [sum_comm]
    calc ∑ y, ∑ x_1, (P ^ t) x y * P y x_1 * φ x_1
        = ∑ y, (P ^ t) x y * ∑ x_1, P y x_1 * φ x_1 := by
          refine sum_congr rfl fun y _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ y, (P ^ t) x y * (φ y - if y ∈ A then 1 else 0) :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hdrop y) (hnn t y)
      _ = ∑ s, (P ^ t) x s * φ s - ∑ s ∈ A, (P ^ t) x s := by
          simp only [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero]
          rw [sum_ite_mem, univ_inter]
  have htel : ∀ N, m N + ∑ t ∈ range N, ∑ s ∈ A, (P ^ t) x s ≤ m 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      linarith [hstep N]
  have hm0 : m 0 = φ x := by simp [hm, Matrix.one_apply]
  have hmN : 0 ≤ m N := sum_nonneg fun s _ => mul_nonneg (hnn N s) (hφ s)
  linarith [htel N]

-- The source's Claim 21: `r m (n - m)/(n - 1) - c min(m, n - m) ≥ r - c` on `1 ≤ m ≤ n - 1`.
private theorem drift_claim {n : ℕ} {c r : ℝ} (hn : 3 ≤ n) (hc : 0 ≤ c)
    (hr : 2 * c * (1 + 1 / ((n : ℝ) - 2)) ≤ r) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m + 1 ≤ n) :
    r - c ≤ r / ((n : ℝ) - 1) * ((m : ℝ) * ((n : ℝ) - m)) - c * min (m : ℝ) ((n : ℝ) - m) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
  have hr0 : 0 ≤ r := le_trans (by
    have : (0 : ℝ) ≤ 1 / ((n : ℝ) - 2) := div_nonneg zero_le_one (by linarith)
    nlinarith) hr
  set a := min (m : ℝ) ((n : ℝ) - m) with ha
  set b := max (m : ℝ) ((n : ℝ) - m) with hb
  have hab : (m : ℝ) * ((n : ℝ) - m) = a * b := (min_mul_max _ _).symm
  have hsum : a + b = n := by rw [ha, hb, min_add_max]; ring
  have ha1 : 1 ≤ a := le_min hm1' (by linarith)
  have hale : a ≤ b := min_le_max
  have hb2 : (n : ℝ) - 2 ≤ 2 * (b - 1) := by linarith
  -- `r (n - 2) ≥ 2 c (n - 1)`
  have hr2 : 2 * c * ((n : ℝ) - 1) ≤ r * ((n : ℝ) - 2) := by
    have h := mul_le_mul_of_nonneg_right hr (show (0 : ℝ) ≤ (n : ℝ) - 2 by linarith)
    have hn2' : (n : ℝ) - 2 ≠ 0 := by linarith
    have : 2 * c * (1 + 1 / ((n : ℝ) - 2)) * ((n : ℝ) - 2) = 2 * c * ((n : ℝ) - 1) := by
      field_simp
      ring
    linarith
  have hkey : c * ((n : ℝ) - 1) ≤ r * (b - 1) := by nlinarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hfac : 0 ≤ r / ((n : ℝ) - 1) * (b - 1) - c := by
    rw [div_mul_eq_mul_div, sub_nonneg, le_div_iff₀ hn1]
    linarith
  have hid : r / ((n : ℝ) - 1) * (a * b) - c * a - (r - c) =
      (a - 1) * (r / ((n : ℝ) - 1) * (b - 1) - c) := by
    have : a * b - (n - 1) = (a - 1) * (b - 1) := by rw [← hsum]; ring
    field_simp
    linear_combination r * this
  rw [hab]
  nlinarith [mul_nonneg (show 0 ≤ a - 1 by linarith) hfac]

/-- **Polynomial absorption time.** Let $n \ge 3$, let $W_R$ be a row-stochastic weight matrix on
`Fin n` with $w^R_{xy} \le c w^R_{yx}$ for all $x$ and $y$ (an undirected graph whose two weights
on each edge have ratio at most $c$), and let $r \ge 2c (1 + 1/(n - 2))$. With residents on $W_R$
and mutants on the clique $K_n$ (`cliqueWeights`), let $P$ be the matrix
`transitionMatrix WR (cliqueWeights n) r`. From every set of mutants $S$, the series over $t \ge 0$
of $\sum_T P^t(S, T)$, over the sets $T$ other than $\emptyset$ and `Fin n`, converges, and its
sum, the expected absorption time (`absorptionTime`), is at most $r n^2 / (r - c)$.

Source's version: Melissourgos, Nikoletseas, Raptopoulos and Spirakis state, for an undirected
unweighted resident graph $G_R$, whose weights are $w^R_{xy} = 1 / \deg x$ on its edges, with
$w^R_{xy} / w^R_{yx} \le c$ on every edge, so that $c$ is at least the largest ratio
$\deg y / \deg x$ of the degrees of adjacent vertices, $G_M = K_n$, $n \ge 3$ and
$r \ge 2c (1 + 1/(n - 2))$, that the expected absorption time from every set of mutants is at most
$r n^2 / (r - c)$ (Theorem 19).

Source: T. Melissourgos, S. E. Nikoletseas, C. L. Raptopoulos and P. G. Spirakis, "An extension
of the Moran process using type-specific connection graphs", J. Comput. System Sci. 124 (2022)
77–96, numbering of arXiv:1710.07365v3 (the version read), Section 7, Theorem 19; the weighted case
is derived here. -/
theorem absorptionTime_le {n : ℕ} (hn : 3 ≤ n) {c r : ℝ} {WR : Matrix (Fin n) (Fin n) ℝ}
    (hR : WR ∈ Matrix.rowStochastic ℝ (Fin n)) (hratio : ∀ x y, WR x y ≤ c * WR y x)
    (hr : 2 * c * (1 + 1 / ((n : ℝ) - 2)) ≤ r) (S : Finset (Fin n)) :
    Summable (fun t : ℕ => ∑ T ∈ univ.filter (fun T : Finset (Fin n) => T ≠ ∅ ∧ T ≠ univ),
      (transitionMatrix WR (cliqueWeights n) r ^ t) S T) ∧
    absorptionTime WR (cliqueWeights n) r S ≤ r / (r - c) * (n : ℝ) ^ 2 := by
  have : NeZero n := ⟨by omega⟩
  have hn2 : 2 ≤ n := by omega
  have hM := cliqueWeights_mem_rowStochastic hn2
  have hc1 : 1 ≤ c := one_le_of_ratio hR hratio
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hr2c : 2 * c ≤ r := le_trans (by
    have : (0 : ℝ) ≤ 1 / ((n : ℝ) - 2) := div_nonneg zero_le_one (by linarith)
    nlinarith) hr
  have hr0 : 0 < r := by linarith
  have hrc : 0 < r - c := by linarith
  set P := transitionMatrix WR (cliqueWeights n) r with hP
  have hPs : P ∈ Matrix.rowStochastic ℝ (Finset (Fin n)) :=
    transitionMatrix_mem_rowStochastic hR hM hr0
  set κ := r * n / (r - c) with hκ
  have hκ0 : 0 < κ := div_pos (mul_pos hr0 (by linarith)) hrc
  set A := univ.filter (fun T : Finset (Fin n) => T ≠ ∅ ∧ T ≠ univ) with hA
  -- the potential: `κ (n - |T|)`, and `0` at `∅`
  set φ : Finset (Fin n) → ℝ := fun T => if T = ∅ then 0 else κ * ((n : ℝ) - #T) with hφ
  have hcard : ∀ T : Finset (Fin n), (#T : ℝ) ≤ n := fun T => by
    have := card_le_univ T
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hφnn : ∀ T, 0 ≤ φ T := fun T => by
    simp only [hφ]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg hκ0.le (by linarith [hcard T])
  have hdrop : ∀ T, ∑ T', P T T' * φ T' ≤ φ T - if T ∈ A then 1 else 0 := by
    intro T
    by_cases hT : T = ∅ ∨ T = univ
    · -- an absorbing state
      have hTA : T ∉ A := by
        rw [hA, mem_filter]
        intro ht
        exact hT.elim ht.2.1 ht.2.2
      have habs : P T T = 1 := transitionMatrix_absorbing hR hM hr0 T (by
        rcases hT with rfl | rfl <;> simp)
      have hrow : ∀ T', T' ≠ T → P T T' = 0 := by
        intro T' hT'
        have hsum := Matrix.sum_row_of_mem_rowStochastic hPs T
        rw [← add_sum_erase _ _ (mem_univ T), habs] at hsum
        have hz : ∑ x ∈ univ.erase T, P T x = 0 := by linarith
        exact (sum_eq_zero_iff_of_nonneg fun x _ => Matrix.nonneg_of_mem_rowStochastic hPs).mp
          hz T' (mem_erase.mpr ⟨hT', mem_univ _⟩)
      rw [sum_eq_single T (fun T' _ hT' => by rw [hrow T' hT', zero_mul])
        (fun h => absurd (mem_univ T) h), habs, one_mul]
      simp only [hTA, ↓reduceIte, sub_zero, le_refl]
    · -- a mixed state: the potential drops by at least `1`
      obtain ⟨hT0, hTU⟩ := not_or.mp hT
      have hTA : T ∈ A := by
        rw [hA, mem_filter]
        exact ⟨mem_univ T, hT0, hTU⟩
      simp only [hTA, ↓reduceIte]
      have key := sum_transitionMatrix_mul_sub hR hM hr0 T φ
      set i := #T with hi
      have hi1 : 1 ≤ i := card_pos.mpr (nonempty_iff_ne_empty.mpr hT0)
      have hin : i + 1 ≤ n := by
        have := (card_lt_iff_ne_univ T).mpr hTU
        rw [Fintype.card_fin] at this
        omega
      have hφT : φ T = κ * ((n : ℝ) - i) := by simp [hφ, hT0, ← hi]
      have hup : ∀ y ∈ Tᶜ, φ (insert y T) - φ T = -κ := by
        intro y hy
        have hy' : y ∉ T := mem_compl.mp hy
        rw [hφT]
        simp only [hφ, insert_ne_empty, ↓reduceIte, card_insert_of_notMem hy', ← hi]
        push_cast
        ring
      have hdown : ∀ x ∈ T, φ (T.erase x) - φ T ≤ κ := by
        intro x hx
        rw [hφT]
        simp only [hφ]
        split_ifs with h
        · nlinarith [hcard T]
        · rw [card_erase_of_mem hx, ← hi, Nat.cast_sub hi1]
          push_cast
          linarith
      have hnum : ∑ x ∈ T, ∑ y ∈ Tᶜ, (r * cliqueWeights n x y * (φ (insert y T) - φ T) +
          WR y x * (φ (T.erase x) - φ T)) ≤
          -κ * (r / ((n : ℝ) - 1) * ((i : ℝ) * ((n : ℝ) - i)) - ∑ x ∈ T, ∑ y ∈ Tᶜ, WR y x) := by
        have hle : ∀ x ∈ T, ∀ y ∈ Tᶜ, r * cliqueWeights n x y * (φ (insert y T) - φ T) +
            WR y x * (φ (T.erase x) - φ T) ≤ -κ * (r / ((n : ℝ) - 1)) + κ * WR y x := by
          intro x hx y hy
          have hxy : x ≠ y := fun h => (mem_compl.mp hy) (h ▸ hx)
          rw [hup y hy, cliqueWeights_apply, ite_eq_right_iff.mpr fun h => absurd h hxy]
          have := mul_le_mul_of_nonneg_left (hdown x hx)
            (Matrix.nonneg_of_mem_rowStochastic hR (i := y) (j := x))
          have : r * (1 / ((n : ℝ) - 1)) * -κ = -κ * (r / ((n : ℝ) - 1)) := by ring
          linarith
        refine (sum_le_sum fun x hx => sum_le_sum fun y hy => hle x hx y hy).trans (le_of_eq ?_)
        simp only [sum_add_distrib, sum_const, card_compl, Fintype.card_fin, nsmul_eq_mul,
          ← mul_sum, ← hi]
        rw [Nat.cast_sub (by omega)]
        ring
      have hD := resident_flux_le hR hc1 hratio T
      rw [← hi] at hD
      have hclaim := drift_claim hn (by linarith) hr hi1 hin
      have hnum' : ∑ x ∈ T, ∑ y ∈ Tᶜ, (r * cliqueWeights n x y * (φ (insert y T) - φ T) +
          WR y x * (φ (T.erase x) - φ T)) ≤ -(κ * (r - c)) := by
        refine hnum.trans ?_
        nlinarith
      -- the total fitness is at most `r n`
      have hF : ∑ w, fitness r T w ≤ r * n := by
        calc ∑ w, fitness r T w ≤ ∑ _w : Fin n, r := sum_le_sum fun w _ => by
              unfold fitness
              split_ifs
              · exact le_rfl
              · linarith
          _ = r * n := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      have hFpos := sum_fitness_pos (V := Fin n) hr0 T
      have hκrc : κ * (r - c) = r * n := by
        rw [hκ]
        field_simp
      rw [hκrc] at hnum'
      have hq : (∑ x ∈ T, ∑ y ∈ Tᶜ, (r * cliqueWeights n x y * (φ (insert y T) - φ T) +
          WR y x * (φ (T.erase x) - φ T))) / ∑ w, fitness r T w ≤ -1 := by
        rw [div_le_iff₀ hFpos]
        nlinarith
      linarith
  -- the partial sums are at most `φ S ≤ κ n`
  have hpart : ∀ N, ∑ t ∈ range N, ∑ T ∈ A, (P ^ t) S T ≤ r / (r - c) * (n : ℝ) ^ 2 := by
    intro N
    refine (sum_pow_le_of_potential hPs A hφnn hdrop S N).trans ?_
    have : φ S ≤ κ * n := by
      simp only [hφ]
      split_ifs
      · positivity
      · have := Nat.cast_nonneg (α := ℝ) #S
        nlinarith
    calc φ S ≤ κ * n := this
      _ = r / (r - c) * (n : ℝ) ^ 2 := by rw [hκ]; ring
  have hnn : ∀ t, 0 ≤ ∑ T ∈ A, (P ^ t) S T := fun t =>
    sum_nonneg fun T _ => Matrix.nonneg_of_mem_rowStochastic (pow_mem hPs t)
  exact ⟨summable_of_sum_range_le hnn hpart, Real.tsum_le_of_sum_range_le hnn hpart⟩

end Absorption

end Domains.Biology.Ecology.TwoGraphMoranBounds
