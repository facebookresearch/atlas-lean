/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.TrajectoryHoeffding
public import MathlibExt.Probability.CanonicalMarkovChain
public import MathlibExt.Probability.FiniteMarkovChain

/-!
# Hoeffding's inequality along one trajectory of a Markov chain: tests

* The chain on two states that leaves state `0` with probability `1/10` and state `1` with
  probability `2/10`, with `f = (0, 1)`: its rows sum to `1`; any two rows are at total variation
  distance at most `7/10`, and the two rows exactly `7/10`; `h = (0, 10/3)` solves `h - P h = f -
  1/3`; the bound `1 / (1 - 7/10) = 10/3` of `poisson_span_le` holds for `h` and is attained by
  `h(1) - h(0)`; every solution for `f` has `m = 1/3` by `exists_poisson_of_tvDist_lt_one`. For `f =
  5`, every solution satisfies `h(0) = h(1)`. For its canonical chain (`markovChainMeasure`) from
  any initial law: `P(S_n - n/3 ≥ 10/3 + u) ≤ exp(-9u²/(50n))` for `u ≥ 0`, the bound of
  `average_concentration` with `c = 10/3`, and the case `c = 0` for `f = 5`.
* The chain that always switches (`α = 1`), with `f = (1, 0)` and `h = (1/2, 0)`: its two rows are
  at total variation distance `1`; every stationary law equals `(1/2, 1/2)`; the trajectory
  `0, 1, 0, 1, …` on a one-point space with a constant filtration has the Markov property of this
  chain, `|S_n - n/2| ≤ 1/2` along it for every `n`, and `exists_average_concentration` gives a
  constant `C ≥ 0` for it.
* The chain whose two rows are both `(1/3, 2/3)` (`α = 0`): every solution for `f = (1, 4)` has
  `h(1) - h(0) = 3 = f(1) - f(0)`.

The canonical-chain examples assume a probability initial law and the stated bounds on `u`, `n` and
`δ` where applicable. The examples about arbitrary solutions take the Poisson equation as a
hypothesis.
-/

open MeasureTheory ProbabilityTheory Finset Matrix
open MathlibExt.Probability.MarkovMixing MathlibExt.Probability.MarkovChain.TrajectoryHoeffding
open MathlibExt.Probability.MarkovChainConstruction MathlibExt.Probability.FiniteMarkovChain

namespace MathlibExtTest.Probability.MarkovChain.TrajectoryHoeffding

/-! ### The chain that leaves its states with probabilities `1/10` and `2/10` -/

/-- The chain on two states that leaves state `0` with probability `1/10` and state `1` with
probability `2/10`. -/
noncomputable def slow : Matrix (Fin 2) (Fin 2) ℝ := !![9 / 10, 1 / 10; 2 / 10, 8 / 10]

/-- The function `f = (0, 1)`. -/
noncomputable def slowF : Fin 2 → ℝ := ![0, 1]

/-- The function `h = (0, 10/3)`. -/
noncomputable def slowH : Fin 2 → ℝ := ![0, 10 / 3]

/-- The rows of `slow` sum to `1`. -/
theorem slow_sum : ∀ x, ∑ y, slow x y = 1 := fun x => by
  fin_cases x <;> norm_num [slow, Fin.sum_univ_two]

/-- `slow` is row-stochastic. -/
theorem slow_mem : slow ∈ rowStochastic ℝ (Fin 2) :=
  mem_rowStochastic_iff_sum.2
    ⟨fun x y => by fin_cases x <;> fin_cases y <;> norm_num [slow], slow_sum⟩

/-- Any two rows of `slow` are at total variation distance at most `7/10`. -/
theorem slow_tvDist : ∀ x x', tvDist (slow x) (slow x') ≤ 7 / 10 := fun x x' => by
  fin_cases x <;> fin_cases x' <;> norm_num [tvDist, slow, Fin.sum_univ_two, abs_of_neg]

/-- The two rows of `slow` are at total variation distance exactly `7/10`. -/
theorem slow_tvDist_eq : tvDist (slow 0) (slow 1) = 7 / 10 := by
  norm_num [tvDist, slow, Fin.sum_univ_two, abs_of_neg]

/-- `h = (0, 10/3)` solves `h - P h = f - 1/3`. -/
theorem slow_poisson : ∀ x, slowH x - (slow *ᵥ slowH) x = slowF x - 1 / 3 := fun x => by
  fin_cases x <;> norm_num [slowH, slowF, slow, mulVec, dotProduct, Fin.sum_univ_two]

/-- The bound of `poisson_span_le` with `α = 7/10` and `D = 1` is `1 / (1 - 7/10) = 10/3`, and
`h(1) - h(0) = 10/3` attains it. -/
example : (∀ x y, slowH x - slowH y ≤ 1 / (1 - 7 / 10)) ∧ slowH 1 - slowH 0 = 1 / (1 - 7 / 10) :=
  ⟨(poisson_span_le slow_sum slow_tvDist slow_poisson (D := 1)
      (fun x y => by fin_cases x <;> fin_cases y <;> norm_num [slowF])).1 (by norm_num),
    by norm_num [slowH]⟩

/-- For `slow` and `f = (0, 1)`, every solution of the Poisson equation has `m = 1/3`. -/
example : ∀ (m : ℝ) (h : Fin 2 → ℝ), (∀ x, h x - (slow *ᵥ h) x = slowF x - m) → m = 1 / 3 := by
  obtain ⟨π, -, huniq, -, hm⟩ :=
    exists_poisson_of_tvDist_lt_one slow_mem slow_tvDist (by norm_num) slowF
  have hπ : π = ![2 / 3, 1 / 3] := (huniq ![2 / 3, 1 / 3] (by norm_num [Fin.sum_univ_two])
    (by ext y; fin_cases y <;> norm_num [vecMul, dotProduct, slow, Fin.sum_univ_two])).symm
  intro m h hh
  rw [hm m h hh, hπ]
  norm_num [dotProduct, slowF, Fin.sum_univ_two]

/-- For `slow` and `f = 5`, every solution of the Poisson equation satisfies `h(0) = h(1)`
(`poisson_span_le` with `D = 0`). -/
example {h : Fin 2 → ℝ} {m : ℝ} (hh : ∀ x, h x - (slow *ᵥ h) x = 5 - m) : h 0 = h 1 := by
  have h1 := (poisson_span_le slow_sum slow_tvDist (f := fun _ => 5) hh (D := 0)
    (fun x y => by norm_num)).1 (by norm_num)
  have a := h1 0 1
  have b := h1 1 0
  norm_num at a b
  linarith

/-- `slow` as a `StochasticMatrix`. -/
noncomputable def slowStoch : StochasticMatrix 1 :=
  ⟨slow, fun x y => by fin_cases x <;> fin_cases y <;> norm_num [slow], slow_sum⟩

/-- The kernel of `slowStoch` gives the set `{y}` the mass `slow x y`. -/
theorem slowKernel_eq :
    (Matrix.of fun x y => (finiteChainKernel slowStoch x {y}).toReal) = slow := by
  ext x y
  rw [Matrix.of_apply, ← Finset.coe_singleton, finiteChainKernel_apply, Finset.sum_singleton,
    ENNReal.toReal_ofReal (slowStoch.nonneg x y)]
  rfl

/-- For the canonical chain of `slow` from any initial law, with `f = (0, 1)` and `u ≥ 0`: `P(S_n -
n/3 ≥ 10/3 + u) ≤ exp(-9u²/(50n))`. -/
example (μ₀ : Measure (Fin 2)) [IsProbabilityMeasure μ₀] (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (markovChainMeasure (finiteChainKernel slowStoch) μ₀).real
        {ω | 10 / 3 + u ≤ ∑ t ∈ range n, slowF (ω t) - n * (1 / 3)} ≤
      Real.exp (-9 * u ^ 2 / (50 * n)) := by
  obtain ⟨hX, hP⟩ :=
    isMarkovChain_condExp (isMarkovChain_markovChainMeasure (finiteChainKernel slowStoch) μ₀)
  rw [slowKernel_eq] at hP
  have h := (poisson_concentration hX hP slow_poisson (c := 10 / 3)
    (fun x y => by fin_cases x <;> fin_cases y <;> norm_num [slowH]) n).2.2.1 u hu
  have e : (-9 * u ^ 2 / (50 * n) : ℝ) = -2 * u ^ 2 / (n * (10 / 3) ^ 2) := by
    rcases eq_or_ne (n : ℝ) 0 with hn | hn
    · simp [hn]
    · field_simp
      ring
  rw [e]
  exact h

/-- For the canonical chain of `slow` from any initial law, with `f = (0, 1)`, `n ≥ 1` and
`δ > 0`: with probability at least `1 - δ`, `|S_n/n - 1/3| ≤ (10/3)(1/n + √(log(2/δ)/(2n)))`. -/
example (μ₀ : Measure (Fin 2)) [IsProbabilityMeasure μ₀] {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ : 0 < δ) :
    1 - δ ≤ (markovChainMeasure (finiteChainKernel slowStoch) μ₀).real
      {ω | |(∑ t ∈ range n, slowF (ω t)) / n - 1 / 3| ≤
        10 / 3 * (1 / n + Real.sqrt (Real.log (2 / δ) / (2 * n)))} := by
  obtain ⟨hX, hP⟩ :=
    isMarkovChain_condExp (isMarkovChain_markovChainMeasure (finiteChainKernel slowStoch) μ₀)
  rw [slowKernel_eq] at hP
  exact average_concentration hX hP slow_poisson
    (fun x y => by fin_cases x <;> fin_cases y <;> norm_num [slowH]) hn hδ

/-- The degenerate case `c = 0`: for the canonical chain of `slow`, the constant `f = 5` and
`h = 0`, `n ≥ 1` and `δ > 0`, the event `|S_n/n - 5| ≤ 0` has probability at least `1 - δ`. -/
example (μ₀ : Measure (Fin 2)) [IsProbabilityMeasure μ₀] {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ : 0 < δ) :
    1 - δ ≤ (markovChainMeasure (finiteChainKernel slowStoch) μ₀).real
      {ω | |(∑ t ∈ range n, (fun _ => (5 : ℝ)) (ω t)) / n - 5| ≤
        0 * (1 / n + Real.sqrt (Real.log (2 / δ) / (2 * n)))} := by
  obtain ⟨hX, hP⟩ :=
    isMarkovChain_condExp (isMarkovChain_markovChainMeasure (finiteChainKernel slowStoch) μ₀)
  rw [slowKernel_eq] at hP
  exact average_concentration (f := fun _ => 5) (h := fun _ => 0) (m := 5) (c := 0) hX hP
    (fun x => by simp [mulVec, dotProduct]) (fun x y => by simp) hn hδ

/-! ### The chain that always switches -/

/-- The chain on two states that always switches. -/
noncomputable def flipMat : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- The function `f = (1, 0)`. -/
noncomputable def flipF : Fin 2 → ℝ := ![1, 0]

/-- The function `h = (1/2, 0)`. -/
noncomputable def flipH : Fin 2 → ℝ := ![1 / 2, 0]

/-- `flipMat` sends a function `g` to `x ↦ g (x + 1)`. -/
theorem flipMat_mulVec (g : Fin 2 → ℝ) (x : Fin 2) : (flipMat *ᵥ g) x = g (x + 1) := by
  fin_cases x <;> simp [flipMat, mulVec, dotProduct, Fin.sum_univ_two]

/-- `flipMat` is row-stochastic. -/
theorem flipMat_mem : flipMat ∈ rowStochastic ℝ (Fin 2) :=
  mem_rowStochastic_iff_sum.2 ⟨fun x y => by fin_cases x <;> fin_cases y <;> norm_num [flipMat],
    fun x => by fin_cases x <;> norm_num [flipMat, Fin.sum_univ_two]⟩

/-- The two rows of `flipMat` are at total variation distance `1`. -/
theorem flipMat_tvDist : tvDist (flipMat 0) (flipMat 1) = 1 := by
  norm_num [tvDist, flipMat, Fin.sum_univ_two]

/-- Every stationary law of `flipMat` equals `(1/2, 1/2)`. -/
theorem flipMat_uniq : ∀ v : Fin 2 → ℝ, (∀ s, 0 ≤ v s) → ∑ s, v s = 1 → v ᵥ* flipMat = v →
    v = ![1 / 2, 1 / 2] := by
  intro v _ h1 hv
  have e := congrFun hv 0
  simp [vecMul, dotProduct, flipMat, Fin.sum_univ_two] at e h1
  ext y
  fin_cases y <;> simp <;> linarith

/-- `h = (1/2, 0)` solves `h - P h = f - 1/2`. -/
theorem flipMat_poisson : ∀ x, flipH x - (flipMat *ᵥ flipH) x = flipF x - 1 / 2 := fun x => by
  rw [flipMat_mulVec]
  fin_cases x <;> norm_num [flipH, flipF]

/-- The constant filtration on `Unit`. -/
def unitFiltration : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
  ⟨fun _ => inferInstance, fun _ _ _ => le_rfl, fun _ => le_rfl⟩

/-- The trajectory `0, 1, 0, 1, …` of `flipMat`. -/
def flipPath : ℕ → Unit → Fin 2 := fun t _ => if Even t then 0 else 1

/-- Each step of `flipPath` adds `1` in `Fin 2`. -/
theorem flipPath_succ (t : ℕ) (ω : Unit) : flipPath (t + 1) ω = flipPath t ω + 1 := by
  by_cases h : Even t <;> simp [flipPath, h, Nat.even_add_one]

/-- The trajectory `flipPath` has the Markov property of `flipMat` under the point mass. -/
theorem flipPath_markov : (∀ t, Measurable[unitFiltration t] (flipPath t)) ∧
    ∀ t (g : Fin 2 → ℝ), (Measure.dirac ())[fun ω => g (flipPath (t + 1) ω) | unitFiltration t]
      =ᵐ[Measure.dirac ()] fun ω => (flipMat *ᵥ g) (flipPath t ω) := by
  refine ⟨fun t => measurable_of_countable _, fun t g => ?_⟩
  rw [condExp_of_stronglyMeasurable (unitFiltration.le t)
    (measurable_of_countable _).stronglyMeasurable Integrable.of_finite]
  refine Filter.Eventually.of_forall fun ω => ?_
  simp [flipPath_succ, flipMat_mulVec]

/-- Along `flipPath`, with `f = (1, 0)`: `|S_n - n/2| ≤ 1/2` for every `n`. This follows from
the identity of `poisson_concentration` with `h = (1/2, 0)`. -/
example (n : ℕ) : |∑ t ∈ range n, flipF (flipPath t ()) - n * (1 / 2)| ≤ 1 / 2 := by
  obtain ⟨hX, hP⟩ := flipPath_markov
  have hid := (poisson_concentration (μ := Measure.dirac ()) hX hP flipMat_poisson (c := 1 / 2)
    (fun x y => by fin_cases x <;> fin_cases y <;> norm_num [flipH]) n).1 ()
  have hD : ∀ t, flipH (flipPath (t + 1) ()) - (flipMat *ᵥ flipH) (flipPath t ()) = 0 :=
    fun t => by simp [flipPath_succ, flipMat_mulVec]
  rw [hid, sum_congr rfl fun t _ => hD t, sum_const_zero, add_zero]
  generalize flipPath 0 () = a
  generalize flipPath n () = b
  fin_cases a <;> fin_cases b <;> norm_num [flipH]

/-- `exists_average_concentration` applies to `flipMat` (`α = 1`): there is `C ≥ 0` with
`P(|S_n/n - 1/2| ≤ C (1/n + √(log(2/δ)/(2n)))) ≥ 1 - δ` along `flipPath`, for every `n ≥ 1` and
`δ > 0`. -/
example : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 < δ →
    1 - δ ≤ (Measure.dirac ()).real {ω | |(∑ t ∈ range n, flipF (flipPath t ω)) / n - 1 / 2| ≤
      C * (1 / n + Real.sqrt (Real.log (2 / δ) / (2 * n)))} := by
  have hκ : ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s = 1 ∧
      ![1 / 2, 1 / 2] ᵥ* flipMat = ![1 / 2, 1 / 2] :=
    ⟨by norm_num [Fin.sum_univ_two], by
      ext y; fin_cases y <;> norm_num [vecMul, dotProduct, flipMat, Fin.sum_univ_two]⟩
  obtain ⟨C, hC, hall⟩ := exists_average_concentration.{0} flipMat_mem hκ flipMat_uniq flipF
  obtain ⟨hX, hP⟩ := flipPath_markov
  have hm : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ⬝ᵥ flipF = 1 / 2 := by
    norm_num [dotProduct, flipF, Fin.sum_univ_two]
  refine ⟨C, hC, fun n hn δ hδ => ?_⟩
  have := hall (Measure.dirac ()) unitFiltration flipPath hX hP n hn δ hδ
  rwa [hm] at this

/-! ### A chain whose rows are equal -/

/-- The chain whose two rows are both `(1/3, 2/3)`. -/
noncomputable def same : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 3, 2 / 3; 1 / 3, 2 / 3]

/-- With `α = 0` (`poisson_span_le`): every solution of `h - P h = f - m` for `f = (1, 4)` has
`h(1) - h(0) = 3 = f(1) - f(0)`. -/
example {h : Fin 2 → ℝ} {m : ℝ} (hh : ∀ x, h x - (same *ᵥ h) x = ![1, 4] x - m) :
    h 1 - h 0 = 3 := by
  have hsum : ∀ x, ∑ y, same x y = 1 := fun x => by
    fin_cases x <;> norm_num [same, Fin.sum_univ_two]
  have htv : ∀ x x', tvDist (same x) (same x') ≤ 0 := fun x x' => by
    fin_cases x <;> fin_cases x' <;> norm_num [tvDist, same, Fin.sum_univ_two]
  rw [(poisson_span_le hsum htv hh (D := 3)
    (fun x y => by fin_cases x <;> fin_cases y <;> norm_num)).2 rfl 1 0]
  norm_num

end MathlibExtTest.Probability.MarkovChain.TrajectoryHoeffding
