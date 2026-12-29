/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Concentration.McDiarmidMarkovChain
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for McDiarmid's inequality along one run of a Markov chain

The examples use the chain on two states that keeps its state with probability $\rho$, whose rows
are $|2\rho - 1|$ apart in total variation.
-/

@[expose] public section

namespace MathlibExtTest.Probability.Concentration.McDiarmidMarkovChain

open MathlibExt.Probability.McDiarmidMarkovChain Finset
open MathlibExt.Probability.MarkovMixing (tvDist)

/-- The chain on two states that keeps its state with probability `ρ`. -/
noncomputable def keep (ρ : ℝ) : Fin 2 → Fin 2 → ℝ := fun x y => if x = y then ρ else 1 - ρ

/-- The value `0` in the state `0` and `1` in the state `1`. -/
def val : Fin 2 → ℝ := ![0, 1]

/-- The rows of the chain that keeps its state with probability `ρ` are `|2ρ - 1|` apart. -/
theorem keep_tvDist (ρ : ℝ) (x x' : Fin 2) : tvDist (keep ρ x) (keep ρ x') ≤ |2 * ρ - 1| := by
  have h : |1 - 2 * ρ| = |2 * ρ - 1| := by rw [← abs_neg]; ring_nf
  fin_cases x <;> fin_cases x' <;>
    simp [tvDist, keep, Fin.sum_univ_two] <;> rw [show 1 - ρ - ρ = 1 - 2 * ρ by ring,
      show ρ - (1 - ρ) = 2 * ρ - 1 by ring, h] <;> linarith [abs_nonneg (2 * ρ - 1)]

/-- The rows of the chain are probability vectors for `0 ≤ ρ ≤ 1`. -/
theorem keep_stochastic {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    (∀ x y, 0 ≤ keep ρ x y) ∧ ∀ x, ∑ y, keep ρ x y = 1 := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · unfold keep; split_ifs <;> linarith
  · fin_cases x <;> simp [keep, Fin.sum_univ_two]

/-- A sum over the runs of two states. -/
theorem sum_runs (F : (Fin 2 → Fin 2) → ℝ) :
    ∑ x, F x = F ![0, 0] + F ![0, 1] + F ![1, 0] + F ![1, 1] := by
  rw [← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, add_assoc]

/-- The law of a run of two states. -/
theorem pathLaw_two (μ : Fin 2 → ℝ) (P : ℕ → Fin 2 → Fin 2 → ℝ) (a b : Fin 2) :
    pathLaw 1 μ P ![a, b] = μ a * P 0 a b := by
  simp [pathLaw]

/-- The sensitivities of `val (x 0) + val (x 1)` are `1`. -/
theorem val_sum_update (x : Fin 2 → Fin 2) (i : Fin 2) (s : Fin 2) :
    |(fun x : Fin 2 → Fin 2 => val (x 0) + val (x 1)) (Function.update x i s) -
      (fun x : Fin 2 → Fin 2 => val (x 0) + val (x 1)) x| ≤ (fun _ => (1 : ℝ)) i := by
  have hv : ∀ a b : Fin 2, |val a - val b| ≤ 1 := by
    intro a b; fin_cases a <;> fin_cases b <;> norm_num [val]
  fin_cases i
  · simp only [Function.update]
    simp only [Fin.zero_eta, Fin.isValue, ↓reduceDIte, eq_rec_constant]
    have : (1 : Fin 2) ≠ 0 := by decide
    simp only [this, ↓reduceDIte]
    simpa using hv s (x 0)
  · simp only [Function.update]
    have : (0 : Fin 2) ≠ 1 := by decide
    simp only [this, ↓reduceDIte, Fin.mk_one, Fin.isValue]
    simpa using hv s (x 1)

/-- **The run of two states that keeps its state with probability $3/4$, from the uniform law.**
For $f = X_0 + X_1$, $E f = 1$, each of the tails $\mathrm{P}(f - E f \ge 1)$ and
$\mathrm{P}(E f - f \ge 1)$ is $3/8$, and the bound is $\exp(-8/13)$, with $C_0 = 3/2$ and
$C_1 = 1$. -/
theorem three_eighths :
    ∑ x, pathLaw 1 (fun _ => 1 / 2) (fun _ => keep (3 / 4)) x * (val (x 0) + val (x 1)) = 1 ∧
    ∑ x ∈ univ.filter (fun x => 1 ≤ val (x 0) + val (x 1) - 1),
      pathLaw 1 (fun _ => 1 / 2) (fun _ => keep (3 / 4)) x = 3 / 8 ∧
    ∑ x ∈ univ.filter (fun x => 1 ≤ 1 - (val (x 0) + val (x 1))),
      pathLaw 1 (fun _ => 1 / 2) (fun _ => keep (3 / 4)) x = 3 / 8 ∧
    (3 / 8 : ℝ) ≤ Real.exp (-8 / 13) := by
  have hm : ∑ x, pathLaw 1 (fun _ => 1 / 2) (fun _ => keep (3 / 4)) x * (val (x 0) + val (x 1))
      = 1 := by
    rw [sum_runs]; simp only [pathLaw_two]; norm_num [keep, val]
  have ht : ∑ x ∈ univ.filter (fun x => 1 ≤ val (x 0) + val (x 1) - 1),
      pathLaw 1 (fun _ => 1 / 2) (fun _ => keep (3 / 4)) x = 3 / 8 := by
    rw [sum_filter, sum_runs]; simp only [pathLaw_two]; norm_num [keep, val]
  have ht' : ∑ x ∈ univ.filter (fun x => 1 ≤ 1 - (val (x 0) + val (x 1))),
      pathLaw 1 (fun _ => 1 / 2) (fun _ => keep (3 / 4)) x = 3 / 8 := by
    rw [sum_filter, sum_runs]; simp only [pathLaw_two]; norm_num [keep, val]
  refine ⟨hm, ht, ht', ?_⟩
  obtain ⟨hP, hP1⟩ := keep_stochastic (ρ := 3 / 4) (by norm_num) (by norm_num)
  obtain ⟨h1, h2, -, -, h4⟩ := path_concentration (n := 1) (μ := fun _ => 1 / 2)
    (P := fun _ => keep (3 / 4)) (c := fun _ => 1) (θ := fun _ => 1 / 2)
    (f := fun x => val (x 0) + val (x 1)) (fun _ => by norm_num)
    (by simp) (fun _ _ => hP) (fun _ _ => hP1)
    (fun _ _ x x' => (keep_tvDist _ x x').trans (by norm_num)) val_sum_update
  have hC1 : pathCoeff 1 (fun _ => (1 : ℝ)) (fun _ => 1 / 2) 1 = 1 := h2
  have hC0 : pathCoeff 1 (fun _ => (1 : ℝ)) (fun _ => 1 / 2) 0 = 3 / 2 := by
    rw [h1 0 (by norm_num), hC1]; norm_num
  have hV : ∑ i ∈ range 2, pathCoeff 1 (fun _ => (1 : ℝ)) (fun _ => 1 / 2) i ^ 2 = 13 / 4 := by
    rw [sum_range_succ, sum_range_one, hC0, hC1]; norm_num
  have := h4 1 zero_le_one
  rw [hV, hm, ht'] at this
  convert this using 2
  norm_num


/-- **The independent case.** For $\rho = 1/2$ the rows are equal ($\theta = 0$), the states are
independent and $C_i = c_i$: for $f = X_0 + X_1$ the bound is $\exp(-\varepsilon^2)$, McDiarmid's
bound with $c_0 = c_1 = 1$. -/
theorem independent_case {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ x ∈ univ.filter (fun x => ε ≤ val (x 0) + val (x 1) -
        ∑ x', pathLaw 1 (fun _ => 1 / 2) (fun _ => keep (1 / 2)) x' * (val (x' 0) + val (x' 1))),
      pathLaw 1 (fun _ => 1 / 2) (fun _ => keep (1 / 2)) x ≤ Real.exp (-ε ^ 2) := by
  obtain ⟨hP, hP1⟩ := keep_stochastic (ρ := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨h1, h2, -, h4, -⟩ := path_concentration (n := 1) (μ := fun _ => 1 / 2)
    (P := fun _ => keep (1 / 2)) (c := fun _ => 1) (θ := fun _ => 0)
    (f := fun x => val (x 0) + val (x 1)) (fun _ => by norm_num) (by simp)
    (fun _ _ => hP) (fun _ _ => hP1)
    (fun _ _ x x' => (keep_tvDist _ x x').trans (by norm_num)) val_sum_update
  have hC1 : pathCoeff 1 (fun _ => (1 : ℝ)) (fun _ => 0) 1 = 1 := h2
  have hC0 : pathCoeff 1 (fun _ => (1 : ℝ)) (fun _ => 0) 0 = 1 := by
    rw [h1 0 (by norm_num), hC1]; norm_num
  have := h4 ε hε
  rw [sum_range_succ, sum_range_one, hC0, hC1] at this
  convert this using 2
  ring

/-- **A chain that never moves.** For $\rho = 1$ the rows are $\theta = 1$ apart and
$C_i = \sum_{j \ge i} c_j$: $C_0 = 2$ and $C_1 = 1$ for $f = X_0 + X_1$, and the tail
$\mathrm{P}(f - E f \ge 1) = 1/2$ is at most $\exp(-2/5)$. -/
theorem never_moves :
    pathCoeff 1 (fun _ => (1 : ℝ)) (fun _ => 1) 0 = 2 ∧
    ∑ x ∈ univ.filter (fun x => 1 ≤ val (x 0) + val (x 1) - 1),
      pathLaw 1 (fun _ => 1 / 2) (fun _ => keep 1) x = 1 / 2 ∧
    (1 / 2 : ℝ) ≤ Real.exp (-2 / 5) := by
  obtain ⟨hP, hP1⟩ := keep_stochastic (ρ := 1) (by norm_num) (by norm_num)
  obtain ⟨h1, h2, -, h4, -⟩ := path_concentration (n := 1) (μ := fun _ => 1 / 2)
    (P := fun _ => keep 1) (c := fun _ => 1) (θ := fun _ => 1)
    (f := fun x => val (x 0) + val (x 1)) (fun _ => by norm_num) (by simp)
    (fun _ _ => hP) (fun _ _ => hP1)
    (fun _ _ x x' => (keep_tvDist _ x x').trans (by norm_num)) val_sum_update
  have hC1 : pathCoeff 1 (fun _ => (1 : ℝ)) (fun _ => 1) 1 = 1 := h2
  have hC0 : pathCoeff 1 (fun _ => (1 : ℝ)) (fun _ => 1) 0 = 2 := by
    rw [h1 0 (by norm_num), hC1]; norm_num
  have hm : ∑ x, pathLaw 1 (fun _ => 1 / 2) (fun _ => keep 1) x * (val (x 0) + val (x 1)) = 1 := by
    rw [sum_runs]; simp only [pathLaw_two]; norm_num [keep, val]
  have ht : ∑ x ∈ univ.filter (fun x => 1 ≤ val (x 0) + val (x 1) - 1),
      pathLaw 1 (fun _ => 1 / 2) (fun _ => keep 1) x = 1 / 2 := by
    rw [sum_filter, sum_runs]; simp only [pathLaw_two]; norm_num [keep, val]
  refine ⟨hC0, ht, ?_⟩
  have := h4 1 zero_le_one
  rw [sum_range_succ, sum_range_one, hC0, hC1, hm, ht] at this
  convert this using 2
  norm_num

/-- **One state.** For $n = 0$ the bound on the exponential moment is Hoeffding's lemma: for a
function $g$ with values in an interval of length $D$ and a probability vector $\mu$,
$\sum_y \mu(y) e^{\lambda (g(y) - \mu(g))} \le e^{\lambda^2 D^2/8}$. -/
theorem one_state {S : Type*} [Fintype S] {μ : S → ℝ} (hμ : ∀ y, 0 ≤ μ y) (hμ1 : ∑ y, μ y = 1)
    {g : S → ℝ} {D : ℝ} (hg : ∀ y y', |g y - g y'| ≤ D) (l : ℝ) :
    ∑ x : Fin 1 → S, pathLaw 0 μ (fun _ _ y => μ y) x *
      Real.exp (l * (g (x 0) - ∑ x' : Fin 1 → S, pathLaw 0 μ (fun _ _ y => μ y) x' * g (x' 0))) ≤
      Real.exp (l ^ 2 * D ^ 2 / 8) := by
  obtain ⟨-, h2, h3, -, -⟩ := path_concentration (n := 0) (μ := μ) (P := fun _ _ y => μ y)
    (c := fun _ => D) (θ := fun _ => 0) (f := fun x => g (x 0)) hμ hμ1 (by simp) (by simp)
    (by simp) (fun x i s => by
      have hi : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      subst hi
      simpa using hg s (x 0))
  have := h3 l
  rwa [sum_range_one, h2] at this

/-- **The average along a run.** For $\rho = 3/4$, $n = 1$ and $g = $ `val` ($D = 1$,
$\theta = 1/2$), the tail of the average at $\varepsilon = 1/2$ is $3/8$, below the bound
$\exp(-1/4)$. -/
theorem average_example :
    ∑ x ∈ univ.filter (fun x => (1 / 2 : ℝ) ≤ (∑ t, val (x t)) / (1 + 1) -
        ∑ x', pathLaw 1 (fun _ => 1 / 2) (fun _ => keep (3 / 4)) x' *
          ((∑ t, val (x' t)) / (1 + 1))),
      pathLaw 1 (fun _ => 1 / 2) (fun _ => keep (3 / 4)) x = 3 / 8 ∧
    (3 / 8 : ℝ) ≤ Real.exp (-1 / 4) := by
  obtain ⟨hP, hP1⟩ := keep_stochastic (ρ := 3 / 4) (by norm_num) (by norm_num)
  have hg : ∀ y y', |val y - val y'| ≤ 1 := by
    intro a b; fin_cases a <;> fin_cases b <;> norm_num [val]
  have h := (average_concentration (n := 1) (μ := fun _ => 1 / 2) (P := keep (3 / 4))
    (θ := 1 / 2) (fun _ => by norm_num) (by simp) hP hP1
    (fun x x' => (keep_tvDist _ x x').trans (by norm_num)) (by norm_num) hg
    (ε := 1 / 2) (by norm_num)).1
  have ht : ∑ x ∈ univ.filter (fun x => (1 / 2 : ℝ) ≤ (∑ t, val (x t)) / (1 + 1) -
        ∑ x', pathLaw 1 (fun _ => 1 / 2) (fun _ => keep (3 / 4)) x' *
          ((∑ t, val (x' t)) / (1 + 1))),
      pathLaw 1 (fun _ => 1 / 2) (fun _ => keep (3 / 4)) x = 3 / 8 := by
    rw [sum_filter, sum_runs, sum_runs]; simp only [pathLaw_two]
    norm_num [Fin.sum_univ_succ, keep, val]
  refine ⟨ht, ?_⟩
  push_cast at h
  rw [ht] at h
  convert h using 2
  norm_num

/-- **A constant function.** For $D = 0$ the bound of the average reads $1$. -/
theorem constant_bound (n : ℕ) (ε θ : ℝ) :
    Real.exp (-2 * (n + 1) * ε ^ 2 * (1 - θ) ^ 2 / (0 : ℝ) ^ 2) = 1 := by
  simp

/-- **A wrong start.** For $\rho = 3/4$, the stationary uniform law $\pi$, the start in the state
$0$ ($\mathrm{TV}(\mu, \pi) = 1/2$), $g = $ `val` and $n = 1$: $E_\mu[A] = 1/8$, $\pi(g) = 1/2$,
and the bound $D\,\mathrm{TV}(\mu, \pi)(1 + \theta)/2 = 3/8$ of both items is attained; the mean
of the average for the start from $\pi$ is $1/2$. -/
theorem wrong_start_example :
    ∑ x, pathLaw 1 ![1, 0] (fun _ => keep (3 / 4)) x * ((∑ t, val (x t)) / (1 + 1)) = 1 / 8 ∧
    tvDist ![1, 0] (fun _ : Fin 2 => (1 / 2 : ℝ)) = 1 / 2 ∧
    |(1 / 8 : ℝ) - 1 / 2| = 3 / 8 ∧
    1 * (1 / 2) * (∑ t ∈ range 2, (1 / 2 : ℝ) ^ t) / 2 = 3 / 8 ∧
    1 * (1 / 2) * (1 - (1 / 2 : ℝ) ^ 2) / (2 * (1 - 1 / 2)) = 3 / 8 ∧
    |∑ x, pathLaw 1 ![1, 0] (fun _ => keep (3 / 4)) x * ((∑ t, val (x t)) / (1 + 1)) -
      ∑ y, (fun _ : Fin 2 => (1 / 2 : ℝ)) y * val y| ≤
      1 * tvDist ![1, 0] (fun _ : Fin 2 => (1 / 2 : ℝ)) * (∑ t ∈ range (1 + 1), (1 / 2) ^ t) /
        (1 + 1) ∧
    ∑ x, pathLaw 1 (fun _ => 1 / 2) (fun _ => keep (3 / 4)) x * ((∑ t, val (x t)) / (1 + 1)) =
      1 / 2 := by
  obtain ⟨hP, hP1⟩ := keep_stochastic (ρ := 3 / 4) (by norm_num) (by norm_num)
  have hg : ∀ y y', |val y - val y'| ≤ 1 := by
    intro a b; fin_cases a <;> fin_cases b <;> norm_num [val]
  obtain ⟨h1, -, h3⟩ := wrong_start (n := 1) (μ := ![1, 0]) (π := fun _ => 1 / 2)
    (P := keep (3 / 4)) (θ := 1 / 2) (by simp)
    (fun y => by fin_cases y <;> simp [keep, Fin.sum_univ_two] <;> norm_num)
    hP hP1 (fun x x' => (keep_tvDist _ x x').trans (by norm_num)) hg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sum_runs]; simp only [pathLaw_two]; norm_num [Fin.sum_univ_succ, keep, val]
  · simp [tvDist, Fin.sum_univ_two]; norm_num
  · norm_num [abs_of_neg]
  · rw [sum_range_succ, sum_range_one]; norm_num
  · norm_num
  · push_cast at h1 ⊢; exact h1
  · push_cast at h3 ⊢; rw [h3]; norm_num [Fin.sum_univ_two, val]

/-- **One discounted return.** For $\rho = 3/4$, the uniform start, $g = $ `val`, $\gamma = 1/2$
and $n = 1$: $G = X_0 + X_1/2$ has mean $3/4$, the tail $\mathrm{P}(G - 3/4 \ge 3/4) = 3/8$ is
below the bound $\exp(-243/512)$, and for $\gamma = 1$ the bound reads $1$. -/
theorem discounted_example :
    ∑ x ∈ univ.filter (fun x => (3 / 4 : ℝ) ≤ ∑ t : Fin 2, (1 / 2 : ℝ) ^ (t : ℕ) * val (x t) -
        ∑ x', pathLaw 1 (fun _ => 1 / 2) (fun _ => keep (3 / 4)) x' *
          ∑ t : Fin 2, (1 / 2 : ℝ) ^ (t : ℕ) * val (x' t)),
      pathLaw 1 (fun _ => 1 / 2) (fun _ => keep (3 / 4)) x = 3 / 8 ∧
    (3 / 8 : ℝ) ≤ Real.exp (-243 / 512) ∧
    ∀ ε θ D : ℝ, Real.exp (-2 * ε ^ 2 * (1 - 1 * θ) ^ 2 * (1 - 1 ^ 2) / D ^ 2) = 1 := by
  obtain ⟨hP, hP1⟩ := keep_stochastic (ρ := 3 / 4) (by norm_num) (by norm_num)
  have hg : ∀ y y', |val y - val y'| ≤ 1 := by
    intro a b; fin_cases a <;> fin_cases b <;> norm_num [val]
  have h := (discounted_return (n := 1) (μ := fun _ => 1 / 2) (P := keep (3 / 4))
    (θ := 1 / 2) (γ := 1 / 2) (fun _ => by norm_num) (by simp) hP hP1
    (fun x x' => (keep_tvDist _ x x').trans (by norm_num)) (by norm_num) (by norm_num)
    (by norm_num) hg (ε := 3 / 4) (by norm_num)).1
  have ht : ∑ x ∈ univ.filter (fun x => (3 / 4 : ℝ) ≤ ∑ t : Fin 2, (1 / 2 : ℝ) ^ (t : ℕ) *
        val (x t) - ∑ x', pathLaw 1 (fun _ => 1 / 2) (fun _ => keep (3 / 4)) x' *
          ∑ t : Fin 2, (1 / 2 : ℝ) ^ (t : ℕ) * val (x' t)),
      pathLaw 1 (fun _ => 1 / 2) (fun _ => keep (3 / 4)) x = 3 / 8 := by
    rw [sum_filter, sum_runs, sum_runs]; simp only [pathLaw_two]
    norm_num [Fin.sum_univ_succ, keep, val]
  refine ⟨ht, ?_, fun ε θ D => by simp⟩
  rw [ht] at h
  convert h using 2
  norm_num

end MathlibExtTest.Probability.Concentration.McDiarmidMarkovChain
