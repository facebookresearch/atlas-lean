/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Multinomial
public import MathlibExt.Probability.ProbabilityMassFunction.Expectation
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform

/-!
# Wright–Fisher model with a geometric seed bank

A haploid population has $N$ active individuals and a seed bank of $M$ dormant individuals, each
of a type from a set $E$. In every generation, for a number $c \le \min(N, M)$, the active
individuals produce $N - c$ active offspring and $c$ new dormant individuals by multinomial
sampling with equal parental weights, $c$ dormant individuals drawn uniformly without replacement
become active, and the other $M - c$ dormant individuals stay dormant; offspring inherit the type
of their parent. The type configurations of the active and the dormant individuals form a Markov
chain, and for a type $a$ the frequencies of $a$ among the active and among the dormant
individuals form the allele-frequency process, with values in $I^N \times I^M$, where
$I^L = \{0, 1/L, \dots, 1\}$.

## Main definitions

* `Params`, `Params.epsilon`, `Params.delta`: the numbers $N$ and $M$ of active and dormant
  individuals, the number $c$ of individuals that become active, and of new dormant individuals,
  in each generation, and $\varepsilon = c/N$, $\delta = c/M$.
* `Config`: type configurations of the active and the dormant individuals.
* `parentalSampling`, `germination`: multinomial sampling of offspring with equal parental weights
  and the uniform ordered sample of germinating dormant individuals.
* `offspringTypes`, `nextActive`, `nextDormant`, `step`: one generation.
* `typeConfigurationProcess`: the type-configuration process.
* `alleleFrequencies`, `frequencyGrid`, `alleleFrequencyProcess`: allele frequencies, the grid
  $I^L$ and the allele-frequency process.
* `canonicalConfig`, `frequencyStep`, `frequencyLaw`, `frequencyExpectation`: a two-type
  configuration with given frequencies, the transition law of the allele-frequency chain, its law
  $\mathbb P_{x,y}$ and the expectation $\mathbb E_{x,y}$.

## Main results

* `alleleFrequencies_mem_frequencyGrid`: allele frequencies lie in $I^N \times I^M$.
* `step_map_alleleFrequencies`: after one generation, the allele frequencies have law
  `frequencyStep` at the current allele frequencies.
* `alleleFrequencyProcess_eq_frequencyLaw`: the allele-frequency process started from a type
  configuration with allele frequencies $(x, y)$ has law $\mathbb P_{x,y}$.

## Conventions

The active individuals are `Fin P.N` and the dormant ones `Fin P.M`. The source places the new
dormant individuals in the slots of the germinating ones and leaves the other labels open; here
the $N - c$ active offspring take the active slots $0, \dots, N - c - 1$, listed by parent in
increasing order, the germinating dormant individuals are drawn as an ordered sample
$g_0, \dots, g_{c-1}$ and the $j$-th of them takes the active slot $N - c + j$, and the new
dormant individuals, listed by parent in increasing order, take the slots $g_0, \dots, g_{c-1}$
in turn. The labelled configuration is not exchangeable in general; allele frequencies count
individuals and ignore the labels.

## References

* [J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, *A new coalescent for seed-bank
  models* (arXiv:1411.4747v3, 2016, Section 2.1)][blath2016new]
-/

public section

open Finset ProbabilityTheory

namespace Domains.Biology.PopulationGenetics.Coalescent.SeedBankWrightFisher

/-- **Parameters of the seed-bank model.** Positive numbers $N$ of active and $M$ of dormant
individuals, and a number $c \le \min(N, M)$ of dormant individuals that become active, and of new
dormant individuals, in each generation.

Source: [J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, *A new coalescent for
seed-bank models* (arXiv:1411.4747v3, 2016, Section 2.1 and Proposition 2.2)][blath2016new], which
takes $\varepsilon \in [0, 1]$ with $\varepsilon N \le M$ and $c = \varepsilon N = \delta M$; the
ATLAS roadmap page *Wright–Fisher model with a geometric seed bank* states the parameters in this
form. -/
structure Params where
  /-- The number $N$ of active individuals. -/
  N : ℕ
  /-- The number $M$ of dormant individuals. -/
  M : ℕ
  /-- The number $c$ of dormant individuals that become active in each generation. -/
  c : ℕ
  /-- There is an active individual. -/
  N_pos : 0 < N
  /-- There is a dormant individual. -/
  M_pos : 0 < M
  /-- At most $N$ individuals switch. -/
  c_le_N : c ≤ N
  /-- At most $M$ individuals switch. -/
  c_le_M : c ≤ M

namespace Params

variable (P : Params)

/-- **The fraction $\varepsilon$.** The ratio $\varepsilon = c/N$ of the number of new dormant
individuals in a generation to the number of active individuals.

Source: [J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, *A new coalescent for
seed-bank models* (arXiv:1411.4747v3, 2016, Section 2.1 and Proposition 2.2)][blath2016new]. -/
noncomputable def epsilon : ℝ := P.c / P.N

/-- **The fraction $\delta$.** The ratio $\delta = c/M$ of the number of dormant individuals that
become active in a generation to the number of dormant individuals.

Source: [J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, *A new coalescent for
seed-bank models* (arXiv:1411.4747v3, 2016, Section 2.1 and Proposition 2.2)][blath2016new]. -/
noncomputable def delta : ℝ := P.c / P.M

-- Unfolds `Params.epsilon`.
theorem epsilon_def : P.epsilon = P.c / P.N := by
  unfold epsilon
  rfl

-- Unfolds `Params.delta`.
theorem delta_def : P.delta = P.c / P.M := by
  unfold delta
  rfl

end Params

/-- **Type configurations.** For a set $E$ of types, a pair $(\xi, \eta)$ of the types $\xi(i)$ of
the active individuals $i$ and the types $\eta(j)$ of the dormant individuals $j$.

Source: [J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, *A new coalescent for
seed-bank models* (arXiv:1411.4747v3, 2016, Definition 2.1)][blath2016new]. -/
abbrev Config (P : Params) (E : Type*) : Type _ := (Fin P.N → E) × (Fin P.M → E)

/-- **Multinomial sampling with equal parental weights.** The law of the numbers $\nu_i$ of
offspring of the active individuals $i$ when $n$ offspring each choose a parent among the $N$
active individuals with probability $1/N$ each: the multinomial law with $n$ trials and equal cell
probabilities.

Source: [J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, *A new coalescent for
seed-bank models* (arXiv:1411.4747v3, 2016, Section 2.1, the first and fourth items of the
mechanism)][blath2016new]. -/
noncomputable def parentalSampling (P : Params) (n : ℕ) : PMF (Fin P.N → ℕ) :=
  multinomial n (fun _ => (P.N : ℝ)⁻¹) (fun _ => inv_nonneg.2 (Nat.cast_nonneg _)) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 P.N_pos.ne'))

/-- **Germination.** The uniform law on the ordered samples $(g_0, \dots, g_{c-1})$ of $c$
distinct dormant individuals: $c$ dormant individuals drawn uniformly without replacement, in the
order of drawing.

Source: [J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, *A new coalescent for
seed-bank models* (arXiv:1411.4747v3, 2016, Section 2.1, the second item of the
mechanism)][blath2016new], which draws the sample without an order; the order, introduced here,
places the drawn individuals. -/
noncomputable def germination (P : Params) : PMF (Fin P.c ↪ Fin P.M) :=
  haveI : Nonempty (Fin P.c ↪ Fin P.M) := ⟨Fin.castLEEmb P.c_le_M⟩
  PMF.uniformFintype _

/-- **Offspring types in parent order.** For the types $\xi(i)$ of $n$ parents and their numbers
$\nu_i$ of offspring, the list in which the parents $0, 1, \dots, n - 1$ in turn contribute
$\nu_i$ copies of their type $\xi(i)$.

Source: introduced here. -/
def offspringTypes {E : Type*} {n : ℕ} (ξ : Fin n → E) (ν : Fin n → ℕ) : List E :=
  (List.finRange n).flatMap fun i => List.replicate (ν i) (ξ i)

/-- **Active individuals of the next generation.** For the types $\xi$ of the active and $\eta$ of
the dormant individuals, numbers $\nu$ of active offspring of the active individuals and an
ordered sample $g$ of germinating dormant individuals, the active slot $k$ takes the $k$-th entry
of the list of the offspring types in parent order followed by
$\eta(g_0), \dots, \eta(g_{c-1})$, and keeps its type $\xi(k)$ when the list has no $k$-th
entry.

Source: introduced here, to place the individuals of [J. Blath, A. González Casanova, N. Kurt and
M. Wilke-Berenguer, *A new coalescent for seed-bank models* (arXiv:1411.4747v3, 2016, Section 2.1,
the first three items of the mechanism)][blath2016new]. -/
def nextActive (P : Params) {E : Type*} (ξ : Fin P.N → E) (η : Fin P.M → E) (ν : Fin P.N → ℕ)
    (g : Fin P.c ↪ Fin P.M) : Fin P.N → E :=
  fun k => (offspringTypes ξ ν ++ List.ofFn fun j => η (g j)).getD k (ξ k)

/-- **Dormant individuals of the next generation.** For the types $\xi$ of the active and $\eta$
of the dormant individuals, numbers $\mu$ of new dormant individuals of the active individuals and
an ordered sample $g$ of germinating dormant individuals, the slot $g_j$ takes the $j$-th entry of
the list of the new dormant individuals' types in parent order, or keeps its type $\eta(g_j)$
when the list has no $j$-th entry, and every other slot keeps its type.

Source: introduced here, to place the individuals of [J. Blath, A. González Casanova, N. Kurt and
M. Wilke-Berenguer, *A new coalescent for seed-bank models* (arXiv:1411.4747v3, 2016, Section 2.1,
the fourth and fifth items of the mechanism)][blath2016new]. -/
noncomputable def nextDormant (P : Params) {E : Type*} (ξ : Fin P.N → E) (η : Fin P.M → E)
    (μ : Fin P.N → ℕ) (g : Fin P.c ↪ Fin P.M) : Fin P.M → E :=
  Function.extend g (fun j => (offspringTypes ξ μ).getD j (η (g j))) η

/-- **One generation.** The law of the type configuration of the next generation from the type
configuration $(\xi, \eta)$: the numbers $\nu$ of active offspring of the active individuals have
law `parentalSampling P (N - c)`, their numbers $\mu$ of new dormant individuals have law
`parentalSampling P c`, the ordered sample $g$ of germinating dormant individuals has law
`germination P`, the three are independent, and the next configuration is
`(nextActive P ξ η ν g, nextDormant P ξ η μ g)`.

Source: [J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, *A new coalescent for
seed-bank models* (arXiv:1411.4747v3, 2016, Section 2.1, the mechanism, Definition 2.1 and
Proposition 2.2)][blath2016new], where the counts that the three samplings contribute are
independent, with the individuals placed as `nextActive` and `nextDormant` place them. -/
noncomputable def step (P : Params) {E : Type*} (z : Config P E) : PMF (Config P E) :=
  (parentalSampling P (P.N - P.c)).bind fun ν =>
    (parentalSampling P P.c).bind fun μ =>
      (germination P).map fun g => (nextActive P z.1 z.2 ν g, nextDormant P z.1 z.2 μ g)

/-- The law of the first `n + 1` states of the Markov chain with transition law `K` started at
`x₀`. -/
private noncomputable def markovPathLaw {S : Type*} (K : S → PMF S) (x₀ : S) :
    (n : ℕ) → PMF (Fin (n + 1) → S)
  | 0 => PMF.pure fun _ => x₀
  | n + 1 => (markovPathLaw K x₀ n).bind fun p => (K (p (Fin.last n))).map (Fin.snoc p)

/-- **Type-configuration process.** The law of the type configurations
$(\xi_0, \eta_0), \dots, (\xi_n, \eta_n)$ of the first $n + 1$ generations of the Markov chain
started at $(\xi_0, \eta_0)$ that moves by `step P` in each generation, with the individuals
placed as `step` places them.

Source: [J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, *A new coalescent for
seed-bank models* (arXiv:1411.4747v3, 2016, Definition 2.1)][blath2016new]. -/
noncomputable def typeConfigurationProcess (P : Params) {E : Type*} (z₀ : Config P E) (n : ℕ) :
    PMF (Fin (n + 1) → Config P E) :=
  markovPathLaw (step P) z₀ n

/-- **Allele frequencies.** For a type $a$, the frequency
$X = \frac1N \sum_i \mathbf 1_{\{\xi(i) = a\}}$ of $a$ among the active individuals and the
frequency $Y = \frac1M \sum_j \mathbf 1_{\{\eta(j) = a\}}$ of $a$ among the dormant individuals of
a type configuration $(\xi, \eta)$.

Source: [J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, *A new coalescent for
seed-bank models* (arXiv:1411.4747v3, 2016, Section 2.1, (2.1))][blath2016new]. -/
noncomputable def alleleFrequencies (P : Params) {E : Type*} [DecidableEq E] (a : E)
    (z : Config P E) : ℝ × ℝ :=
  ((#{i | z.1 i = a} : ℕ) / (P.N : ℝ), (#{j | z.2 j = a} : ℕ) / (P.M : ℝ))

/-- **Frequency grid.** For a positive integer $L$, the set $I^L = \{0, 1/L, \dots, 1\}$ of the
numbers $k/L$ with $k \in \{0, \dots, L\}$; for $L = 0$ it is $\{0\}$, by the convention
$x/0 = 0$.

Source: [J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, *A new coalescent for
seed-bank models* (arXiv:1411.4747v3, 2016, Section 2.1, after (2.1))][blath2016new]. -/
def frequencyGrid (L : ℕ) : Set ℝ := {x | ∃ k : ℕ, k ≤ L ∧ x = k / L}

/-- **Allele-frequency process.** For a type $a$, the law of the allele frequencies
$(X_0, Y_0), \dots, (X_n, Y_n)$ of $a$ in the first $n + 1$ generations of the type-configuration
process started at $(\xi_0, \eta_0)$.

Source: [J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, *A new coalescent for
seed-bank models* (arXiv:1411.4747v3, 2016, Section 2.1, (2.1))][blath2016new]. -/
noncomputable def alleleFrequencyProcess (P : Params) {E : Type*} [DecidableEq E] (a : E)
    (z₀ : Config P E) (n : ℕ) : PMF (Fin (n + 1) → ℝ × ℝ) :=
  (typeConfigurationProcess P z₀ n).map fun p k => alleleFrequencies P a (p k)

/-- **A two-type configuration with given frequencies.** For numbers $x$ and $y$, the type
configuration in which the active individuals $0, \dots, \lfloor xN \rfloor - 1$ and the dormant
individuals $0, \dots, \lfloor yM \rfloor - 1$ have type `true` and all others have type `false`.

Source: introduced here. -/
noncomputable def canonicalConfig (P : Params) (x y : ℝ) : Config P Bool :=
  (fun i => decide ((i : ℕ) < ⌊x * P.N⌋₊), fun j => decide ((j : ℕ) < ⌊y * P.M⌋₊))

/-- **Transition law of the allele-frequency chain.** For $(x, y)$ in $I^N \times I^M$, the law of
the allele frequencies of `true` after one generation from `canonicalConfig P x y`.

Source: introduced here; [J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, *A new
coalescent for seed-bank models* (arXiv:1411.4747v3, 2016, Section 2.1, after (2.1), and
Proposition 2.2)][blath2016new] describes the allele frequencies as discrete-time Markov chains with
values in $I^N$ and $I^M$ and gives the transition probabilities of the pair. -/
noncomputable def frequencyStep (P : Params) (xy : ℝ × ℝ) : PMF (ℝ × ℝ) :=
  (step P (canonicalConfig P xy.1 xy.2)).map (alleleFrequencies P true)

/-- **Law of the allele-frequency chain.** For $(x, y)$ in $I^N \times I^M$, the law
$\mathbb P_{x,y}$ of the first $n + 1$ states of the Markov chain started at $(x, y)$ that moves by
`frequencyStep P`.

Source: [J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, *A new coalescent for
seed-bank models* (arXiv:1411.4747v3, 2016, Section 2.1, after (2.1))][blath2016new]. -/
noncomputable def frequencyLaw (P : Params) (x y : ℝ) (n : ℕ) : PMF (Fin (n + 1) → ℝ × ℝ) :=
  markovPathLaw (frequencyStep P) (x, y) n

/-- **Expectation under $\mathbb P_{x,y}$.** For a real function $F$ of the first $n + 1$ states,
its expectation $\mathbb E_{x,y}[F]$ under `frequencyLaw P x y n`, as `PMF.expect` defines it.

Source: [J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, *A new coalescent for
seed-bank models* (arXiv:1411.4747v3, 2016, Section 2.1, after (2.1))][blath2016new]. -/
noncomputable def frequencyExpectation (P : Params) (x y : ℝ) (n : ℕ)
    (F : (Fin (n + 1) → ℝ × ℝ) → ℝ) : ℝ :=
  (frequencyLaw P x y n).expect F

section API

variable (P : Params) {E : Type*}

-- The mass of `parentalSampling` at a vector of offspring numbers.
theorem parentalSampling_apply (n : ℕ) (ν : Fin P.N → ℕ) :
    parentalSampling P n ν = ENNReal.ofReal (multinomialReal n (fun _ => (P.N : ℝ)⁻¹) ν) := by
  unfold parentalSampling
  exact multinomial_apply _ _ _

-- The mass of `germination` at an ordered sample.
theorem germination_apply (g : Fin P.c ↪ Fin P.M) :
    germination P g = (Fintype.card (Fin P.c ↪ Fin P.M) : ENNReal)⁻¹ := by
  have : Nonempty (Fin P.c ↪ Fin P.M) := ⟨Fin.castLEEmb P.c_le_M⟩
  unfold germination
  exact PMF.uniformFintype_apply g

-- Unfolds `offspringTypes`.
theorem offspringTypes_def {n : ℕ} (ξ : Fin n → E) (ν : Fin n → ℕ) :
    offspringTypes ξ ν = (List.finRange n).flatMap fun i => List.replicate (ν i) (ξ i) := by
  unfold offspringTypes
  rfl

-- Unfolds `nextActive`.
theorem nextActive_apply (ξ : Fin P.N → E) (η : Fin P.M → E) (ν : Fin P.N → ℕ)
    (g : Fin P.c ↪ Fin P.M) (k : Fin P.N) :
    nextActive P ξ η ν g k = (offspringTypes ξ ν ++ List.ofFn fun j => η (g j)).getD k (ξ k) := by
  unfold nextActive
  rfl

-- Unfolds `nextDormant`.
theorem nextDormant_def (ξ : Fin P.N → E) (η : Fin P.M → E) (μ : Fin P.N → ℕ)
    (g : Fin P.c ↪ Fin P.M) :
    nextDormant P ξ η μ g =
      Function.extend g (fun j => (offspringTypes ξ μ).getD j (η (g j))) η := by
  unfold nextDormant
  rfl

-- Unfolds `step`.
theorem step_def (z : Config P E) :
    step P z = (parentalSampling P (P.N - P.c)).bind fun ν =>
      (parentalSampling P P.c).bind fun μ =>
        (germination P).map fun g => (nextActive P z.1 z.2 ν g, nextDormant P z.1 z.2 μ g) := by
  unfold step
  rfl

-- The type-configuration process in generation `0`.
theorem typeConfigurationProcess_zero (z₀ : Config P E) :
    typeConfigurationProcess P z₀ 0 = PMF.pure fun _ => z₀ := by
  rw [typeConfigurationProcess, markovPathLaw]

-- The type-configuration process up to generation `n + 1`.
theorem typeConfigurationProcess_succ (z₀ : Config P E) (n : ℕ) :
    typeConfigurationProcess P z₀ (n + 1) = (typeConfigurationProcess P z₀ n).bind fun p =>
      (step P (p (Fin.last n))).map (Fin.snoc p) := by
  rw [typeConfigurationProcess, typeConfigurationProcess, markovPathLaw]

-- Unfolds `alleleFrequencies`.
theorem alleleFrequencies_def [DecidableEq E] (a : E) (z : Config P E) :
    alleleFrequencies P a z =
      ((#{i | z.1 i = a} : ℕ) / (P.N : ℝ), (#{j | z.2 j = a} : ℕ) / (P.M : ℝ)) := by
  unfold alleleFrequencies
  rfl

-- Unfolds membership in `frequencyGrid`.
theorem mem_frequencyGrid_iff {L : ℕ} {x : ℝ} :
    x ∈ frequencyGrid L ↔ ∃ k : ℕ, k ≤ L ∧ x = k / L := by
  unfold frequencyGrid
  rfl

-- Unfolds `alleleFrequencyProcess`.
theorem alleleFrequencyProcess_def [DecidableEq E] (a : E) (z₀ : Config P E) (n : ℕ) :
    alleleFrequencyProcess P a z₀ n =
      (typeConfigurationProcess P z₀ n).map fun p k => alleleFrequencies P a (p k) := by
  unfold alleleFrequencyProcess
  rfl

-- Unfolds `canonicalConfig`.
theorem canonicalConfig_def (x y : ℝ) :
    canonicalConfig P x y = (fun i : Fin P.N => decide ((i : ℕ) < ⌊x * P.N⌋₊),
      fun j : Fin P.M => decide ((j : ℕ) < ⌊y * P.M⌋₊)) := by
  unfold canonicalConfig
  rfl

-- Unfolds `frequencyStep`.
theorem frequencyStep_def (xy : ℝ × ℝ) :
    frequencyStep P xy = (step P (canonicalConfig P xy.1 xy.2)).map (alleleFrequencies P true) := by
  unfold frequencyStep
  rfl

-- The allele-frequency chain at time `0`.
theorem frequencyLaw_zero (x y : ℝ) : frequencyLaw P x y 0 = PMF.pure fun _ => (x, y) := by
  rw [frequencyLaw, markovPathLaw]

-- The allele-frequency chain up to time `n + 1`.
theorem frequencyLaw_succ (x y : ℝ) (n : ℕ) :
    frequencyLaw P x y (n + 1) = (frequencyLaw P x y n).bind fun p =>
      (frequencyStep P (p (Fin.last n))).map (Fin.snoc p) := by
  rw [frequencyLaw, frequencyLaw, markovPathLaw]

-- Unfolds `frequencyExpectation`.
theorem frequencyExpectation_def (x y : ℝ) (n : ℕ) (F : (Fin (n + 1) → ℝ × ℝ) → ℝ) :
    frequencyExpectation P x y n F = (frequencyLaw P x y n).expect F := by
  unfold frequencyExpectation
  rfl

end API

/-- **Offspring numbers add up.** Offspring numbers drawn by `parentalSampling P n` sum to $n$.

Source: derived here, from `ProbabilityTheory.multinomialReal_of_sum_ne`. -/
theorem sum_eq_of_mem_support_parentalSampling {P : Params} {n : ℕ} {ν : Fin P.N → ℕ}
    (h : ν ∈ (parentalSampling P n).support) : ∑ i, ν i = n := by
  by_contra hne
  rw [PMF.mem_support_iff] at h
  exact h (by rw [parentalSampling_apply, multinomialReal_of_sum_ne hne, ENNReal.ofReal_zero])

/-- **Allele frequencies lie on the grid.** The allele frequencies of a type configuration lie in
$I^N \times I^M$.

Source: derived here; [J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, *A new
coalescent for seed-bank models* (arXiv:1411.4747v3, 2016, Section 2.1, after (2.1))][blath2016new]
gives $I^N$ and $I^M$ as the sets of values of the two allele frequencies. -/
theorem alleleFrequencies_mem_frequencyGrid (P : Params) {E : Type*} [DecidableEq E] (a : E)
    (z : Config P E) : alleleFrequencies P a z ∈ frequencyGrid P.N ×ˢ frequencyGrid P.M :=
  ⟨⟨_, (card_filter_le _ _).trans (by simp), rfl⟩,
    ⟨_, (card_filter_le _ _).trans (by simp), rfl⟩⟩

section Proofs

/-- The multinomial mass with equal cell probabilities is invariant under relabelling cells. -/
private theorem multinomialReal_comp_perm {ι : Type*} [Fintype ι] (n : ℕ) (r : ℝ) (x : ι → ℕ)
    (σ : Equiv.Perm ι) :
    multinomialReal n (fun _ => r) (x ∘ σ) = multinomialReal n (fun _ => r) x := by
  have hs : ∑ i, (x ∘ σ) i = ∑ i, x i := Equiv.sum_comp σ x
  have hm : Nat.multinomial univ (x ∘ σ) = Nat.multinomial univ x := by
    unfold Nat.multinomial
    rw [hs]
    congr 1
    exact Equiv.prod_comp σ fun i => (x i).factorial
  have hp : ∏ i, r ^ (x ∘ σ) i = ∏ i, r ^ x i := Equiv.prod_comp σ fun i => r ^ x i
  unfold multinomialReal
  rw [hs, hm, hp]

/-- Relabelling the parents leaves `parentalSampling` unchanged. -/
private theorem parentalSampling_map_perm (P : Params) (n : ℕ) (σ : Equiv.Perm (Fin P.N)) :
    (parentalSampling P n).map (fun ν => ν ∘ σ) = parentalSampling P n := by
  ext x
  rw [PMF.map_apply, tsum_eq_single (x ∘ σ.symm)]
  · rw [ite_eq_left (by ext i; simp), parentalSampling_apply, parentalSampling_apply,
      multinomialReal_comp_perm]
  · intro ν hν
    refine ite_eq_right ?_
    rintro rfl
    exact hν (by ext i; simp)

/-- Relabelling the dormant individuals leaves `germination` unchanged. -/
private theorem germination_map_trans (P : Params) (τ : Equiv.Perm (Fin P.M)) :
    (germination P).map (fun g => g.trans τ.toEmbedding) = germination P := by
  ext g'
  rw [PMF.map_apply, tsum_eq_single (g'.trans τ.symm.toEmbedding)]
  · rw [ite_eq_left (by ext j; simp), germination_apply, germination_apply]
  · intro g hg
    refine ite_eq_right ?_
    rintro rfl
    exact hg (by ext j; simp)

private theorem bind_parentalSampling_comp_perm (P : Params) (n : ℕ) (σ : Equiv.Perm (Fin P.N))
    {β : Type*} (Q : (Fin P.N → ℕ) → PMF β) :
    (parentalSampling P n).bind (fun ν => Q (ν ∘ σ)) = (parentalSampling P n).bind Q := by
  conv_rhs => rw [← parentalSampling_map_perm P n σ]
  rw [PMF.bind_map]
  rfl

private theorem map_germination_trans (P : Params) (τ : Equiv.Perm (Fin P.M)) {β : Type*}
    (C : (Fin P.c ↪ Fin P.M) → β) :
    (germination P).map (fun g => C (g.trans τ.toEmbedding)) = (germination P).map C := by
  conv_rhs => rw [← germination_map_trans P τ]
  rw [PMF.map_comp]
  rfl

private theorem card_getD_eq_count {E : Type*} [DecidableEq E] {n : ℕ} (L : List E)
    (hL : L.length = n) (d : Fin n → E) (b : E) :
    #{k : Fin n | L.getD k (d k) = b} = L.count b := by
  have hfun : List.ofFn (fun k : Fin n => L.getD k (d k)) = L := by
    apply List.ext_getElem (by simp [hL])
    intro i h1 h2
    simp [List.getElem?_eq_getElem h2]
  rw [← List.count_ofFn, hfun]

private theorem count_offspringTypes {E : Type*} [DecidableEq E] {n : ℕ} (ξ : Fin n → E)
    (ν : Fin n → ℕ) (b : E) :
    (offspringTypes ξ ν).count b = ∑ i, if ξ i = b then ν i else 0 := by
  rw [offspringTypes, List.count_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]
  simp [List.count_replicate]

private theorem length_offspringTypes {E : Type*} {n : ℕ} (ξ : Fin n → E) (ν : Fin n → ℕ) :
    (offspringTypes ξ ν).length = ∑ i, ν i := by
  rw [offspringTypes, List.length_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]
  simp

private theorem offspringTypes_comp {E F : Type*} {n : ℕ} (φ : E → F) (ξ : Fin n → E)
    (ν : Fin n → ℕ) : offspringTypes (φ ∘ ξ) ν = (offspringTypes ξ ν).map φ := by
  simp [offspringTypes, List.map_flatMap, List.map_replicate]

private theorem card_nextActive {P : Params} {E : Type*} [DecidableEq E] (ξ : Fin P.N → E)
    (η : Fin P.M → E) {ν : Fin P.N → ℕ} (hν : ∑ i, ν i = P.N - P.c) (g : Fin P.c ↪ Fin P.M)
    (b : E) :
    #{k | nextActive P ξ η ν g k = b} = (∑ i, if ξ i = b then ν i else 0) + #{j | η (g j) = b} := by
  have hlen : (offspringTypes ξ ν ++ List.ofFn fun j => η (g j)).length = P.N := by
    rw [List.length_append, length_offspringTypes, hν, List.length_ofFn]
    have := P.c_le_N
    omega
  simp only [nextActive_apply]
  rw [card_getD_eq_count _ hlen, List.count_append, count_offspringTypes, List.count_ofFn]

private theorem card_nextDormant {P : Params} {E : Type*} [DecidableEq E] (ξ : Fin P.N → E)
    (η : Fin P.M → E) {μ : Fin P.N → ℕ} (hμ : ∑ i, μ i = P.c) (g : Fin P.c ↪ Fin P.M) (b : E) :
    #{s | nextDormant P ξ η μ g s = b} =
      #{s | η s = b ∧ s ∉ univ.map g} + ∑ i, if ξ i = b then μ i else 0 := by
  set F := nextDormant P ξ η μ g with hF
  have hsplit := Finset.card_filter_add_card_filter_not (s := ({s | F s = b} : Finset _))
    (fun s => s ∈ univ.map g)
  rw [← hsplit, add_comm, Finset.filter_filter, Finset.filter_filter]
  congr 1
  · refine congrArg card (Finset.filter_congr fun s _ => ?_)
    refine and_congr_left fun hs => ?_
    rw [hF, nextDormant_def, Function.extend_apply']
    simpa using hs
  · have hlen : (offspringTypes ξ μ).length = P.c := by rw [length_offspringTypes, hμ]
    rw [← count_offspringTypes, ← card_getD_eq_count _ hlen (fun j => η (g j)) b]
    rw [← Finset.card_map g]
    congr 1
    ext s
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hs, j, rfl⟩
      exact ⟨j, by rwa [hF, nextDormant_def, g.injective.extend_apply] at hs, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by rwa [hF, nextDormant_def, g.injective.extend_apply], j, rfl⟩

private theorem card_filter_comp_equiv {α : Type*} [Fintype α] (e : α ≃ α) (p : α → Prop)
    [DecidablePred p] : #{x | p (e x)} = #{x | p x} := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (e.subtypeEquiv fun _ => Iff.rfl)

private theorem exists_perm_of_card_eq {n : ℕ} {ξ ξ' : Fin n → Bool}
    (h : #{i | ξ' i = true} = #{i | ξ i = true}) : ∃ σ : Equiv.Perm (Fin n), ξ' = ξ ∘ σ := by
  have hcard : ∀ b, Fintype.card {i // ξ' i = b} = Fintype.card {i // ξ i = b} := by
    intro b
    rw [Fintype.card_subtype, Fintype.card_subtype]
    cases b
    · have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (fun i => ξ' i = true)
      have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (fun i => ξ i = true)
      simp only [Bool.not_eq_true] at h1 h2
      omega
    · exact h
  refine ⟨Equiv.ofFiberEquiv fun b => Fintype.equivOfCardEq (hcard b), ?_⟩
  ext i
  exact (Equiv.ofFiberEquiv_map _ i).symm

/-- The numbers of individuals of type `true` among the active and the dormant individuals. -/
private def trueCounts (P : Params) (z : Config P Bool) : ℕ × ℕ :=
  (#{i | z.1 i = true}, #{j | z.2 j = true})

/-- The numbers of type `true` after one generation, as a function of the sampled numbers. -/
private def countsAfter (P : Params) (ξ : Fin P.N → Bool) (η : Fin P.M → Bool)
    (ν μ : Fin P.N → ℕ) (g : Fin P.c ↪ Fin P.M) : ℕ × ℕ :=
  ((∑ i, if ξ i = true then ν i else 0) + #{j | η (g j) = true},
    #{s | η s = true ∧ s ∉ univ.map g} + ∑ i, if ξ i = true then μ i else 0)

private theorem trueCounts_next (P : Params) (ξ : Fin P.N → Bool) (η : Fin P.M → Bool)
    {ν μ : Fin P.N → ℕ} (hν : ∑ i, ν i = P.N - P.c) (hμ : ∑ i, μ i = P.c)
    (g : Fin P.c ↪ Fin P.M) :
    trueCounts P (nextActive P ξ η ν g, nextDormant P ξ η μ g) = countsAfter P ξ η ν μ g := by
  simp only [trueCounts, countsAfter]
  rw [card_nextActive ξ η hν g, card_nextDormant ξ η hμ g]

private theorem countsAfter_perm (P : Params) (ξ : Fin P.N → Bool) (η : Fin P.M → Bool)
    (σ : Equiv.Perm (Fin P.N)) (τ : Equiv.Perm (Fin P.M)) (ν μ : Fin P.N → ℕ)
    (g : Fin P.c ↪ Fin P.M) :
    countsAfter P (ξ ∘ σ) (η ∘ τ) ν μ g =
      countsAfter P ξ η (ν ∘ σ.symm) (μ ∘ σ.symm) (g.trans τ.toEmbedding) := by
  have hsum : ∀ κ : Fin P.N → ℕ, (∑ i, if (ξ ∘ σ) i = true then κ i else 0) =
      ∑ i, if ξ i = true then (κ ∘ σ.symm) i else 0 := by
    intro κ
    rw [← Equiv.sum_comp σ (fun i => if ξ i = true then (κ ∘ σ.symm) i else 0)]
    simp
  have hrest : #{s | (η ∘ τ) s = true ∧ s ∉ univ.map g} =
      #{s | η s = true ∧ s ∉ univ.map (g.trans τ.toEmbedding)} := by
    rw [← card_filter_comp_equiv τ (fun s => η s = true ∧ s ∉ univ.map (g.trans τ.toEmbedding))]
    refine congrArg card (Finset.filter_congr fun s _ => ?_)
    simp
  simp only [countsAfter, hsum, hrest]
  rfl

private theorem step_map_trueCounts (P : Params) (ξ : Fin P.N → Bool) (η : Fin P.M → Bool) :
    (step P (ξ, η)).map (trueCounts P) =
      (parentalSampling P (P.N - P.c)).bind fun ν => (parentalSampling P P.c).bind fun μ =>
        (germination P).map fun g => countsAfter P ξ η ν μ g := by
  rw [step_def]
  simp only [PMF.map_bind, PMF.map_comp]
  have hcongr : ∀ (p : PMF (Fin P.N → ℕ)) {f g : (Fin P.N → ℕ) → PMF (ℕ × ℕ)},
      (∀ a ∈ p.support, f a = g a) → p.bind f = p.bind g := fun p f g h => by
    rw [← PMF.bindOnSupport_eq_bind, ← PMF.bindOnSupport_eq_bind]
    exact congrArg p.bindOnSupport (funext fun a => funext fun ha => h a ha)
  refine hcongr _ fun ν hν => hcongr _ fun μ hμ => ?_
  congr 1
  funext g
  exact trueCounts_next P ξ η (sum_eq_of_mem_support_parentalSampling hν)
    (sum_eq_of_mem_support_parentalSampling hμ) g

private theorem step_map_trueCounts_perm (P : Params) (ξ : Fin P.N → Bool) (η : Fin P.M → Bool)
    (σ : Equiv.Perm (Fin P.N)) (τ : Equiv.Perm (Fin P.M)) :
    (step P (ξ ∘ σ, η ∘ τ)).map (trueCounts P) = (step P (ξ, η)).map (trueCounts P) := by
  rw [step_map_trueCounts, step_map_trueCounts]
  simp only [countsAfter_perm]
  have h2 : ∀ ν : Fin P.N → ℕ, ((parentalSampling P P.c).bind fun μ => (germination P).map
      fun g => countsAfter P ξ η (ν ∘ σ.symm) (μ ∘ σ.symm) (g.trans τ.toEmbedding)) =
      (parentalSampling P P.c).bind fun μ => (germination P).map
        fun g => countsAfter P ξ η (ν ∘ σ.symm) μ g := by
    intro ν
    have h3 : ∀ μ : Fin P.N → ℕ, (germination P).map (fun g =>
        countsAfter P ξ η (ν ∘ σ.symm) (μ ∘ σ.symm) (g.trans τ.toEmbedding)) =
        (germination P).map (fun g => countsAfter P ξ η (ν ∘ σ.symm) (μ ∘ σ.symm) g) :=
      fun μ => map_germination_trans P τ _
    simp only [h3]
    exact bind_parentalSampling_comp_perm P P.c σ.symm
      (fun μ => (germination P).map fun g => countsAfter P ξ η (ν ∘ σ.symm) μ g)
  simp only [h2]
  exact bind_parentalSampling_comp_perm P (P.N - P.c) σ.symm (fun ν =>
    (parentalSampling P P.c).bind fun μ => (germination P).map fun g => countsAfter P ξ η ν μ g)

private theorem trueCounts_canonicalConfig (P : Params) (z : Config P Bool) :
    trueCounts P (canonicalConfig P (alleleFrequencies P true z).1
      (alleleFrequencies P true z).2) = trueCounts P z := by
  have hN : (P.N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 P.N_pos.ne'
  have hM : (P.M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 P.M_pos.ne'
  simp only [trueCounts, canonicalConfig, alleleFrequencies, div_mul_cancel₀ _ hN,
    div_mul_cancel₀ _ hM, Nat.floor_natCast, decide_eq_true_eq]
  rw [Fin.card_filter_val_lt, Fin.card_filter_val_lt,
    min_eq_right ((card_filter_le _ _).trans (by simp)),
    min_eq_right ((card_filter_le _ _).trans (by simp))]

private theorem step_map_alleleFrequencies_bool (P : Params) (z : Config P Bool) :
    (step P z).map (alleleFrequencies P true) = frequencyStep P (alleleFrequencies P true z) := by
  have hF : alleleFrequencies P true =
      (fun k : ℕ × ℕ => ((k.1 : ℝ) / P.N, (k.2 : ℝ) / P.M)) ∘ trueCounts P := rfl
  have hc := trueCounts_canonicalConfig P z
  rw [frequencyStep_def]
  generalize canonicalConfig P (alleleFrequencies P true z).1
    (alleleFrequencies P true z).2 = w at hc ⊢
  obtain ⟨σ, hσ⟩ := exists_perm_of_card_eq (ξ := w.1) (ξ' := z.1) (congrArg Prod.fst hc).symm
  obtain ⟨τ, hτ⟩ := exists_perm_of_card_eq (ξ := w.2) (ξ' := z.2) (congrArg Prod.snd hc).symm
  have hz : z = (w.1 ∘ σ, w.2 ∘ τ) := Prod.ext hσ hτ
  rw [hF, ← PMF.map_comp, ← PMF.map_comp, hz, step_map_trueCounts_perm]

private theorem step_map_mapTypes (P : Params) {E F : Type*} (φ : E → F) (z : Config P E) :
    (step P z).map (fun w => (φ ∘ w.1, φ ∘ w.2)) = step P (φ ∘ z.1, φ ∘ z.2) := by
  rw [step_def, step_def]
  simp only [PMF.map_bind, PMF.map_comp]
  congr 1
  funext ν
  congr 1
  funext μ
  congr 1
  funext g
  simp only [Function.comp_apply, Prod.mk.injEq]
  constructor
  · funext k
    rw [Function.comp_apply, nextActive_apply, nextActive_apply, offspringTypes_comp,
      show (List.ofFn fun j => (φ ∘ z.2) (g j)) = (List.ofFn fun j => z.2 (g j)).map φ by
        rw [List.map_ofFn]; rfl, ← List.map_append, Function.comp_apply, List.getD_map]
  · funext s
    rw [Function.comp_apply, nextDormant_def, nextDormant_def, Function.apply_extend φ,
      offspringTypes_comp]
    congr 1
    funext j
    simp

end Proofs

/-- **One generation of allele frequencies.** For every type $a$ and type configuration, the
allele frequencies of $a$ after one generation have law `frequencyStep P` at the current allele
frequencies of $a$.

Source: derived here; [J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, *A new
coalescent for seed-bank models* (arXiv:1411.4747v3, 2016, Section 2.1, after (2.1), and
Proposition 2.2)][blath2016new] describes the allele frequencies as discrete-time Markov chains and
gives the transition probabilities of the pair. -/
theorem step_map_alleleFrequencies (P : Params) {E : Type*} [DecidableEq E] (a : E)
    (z : Config P E) :
    (step P z).map (alleleFrequencies P a) = frequencyStep P (alleleFrequencies P a z) := by
  have h : alleleFrequencies P a = alleleFrequencies P true ∘
      fun w : Config P E => ((fun t => decide (t = a)) ∘ w.1, (fun t => decide (t = a)) ∘ w.2) := by
    funext w
    simp [alleleFrequencies]
  rw [h, ← PMF.map_comp, step_map_mapTypes, step_map_alleleFrequencies_bool]
  rfl

/-- Lumping: when the law of `f` of the next state is `K'` at `f` of the current state, `f` of a
Markov chain with transition law `K` is a Markov chain with transition law `K'`. -/
private theorem markovPathLaw_map {S T : Type*} (K : S → PMF S) (K' : T → PMF T) (f : S → T)
    (hK : ∀ x, (K x).map f = K' (f x)) (x₀ : S) (n : ℕ) :
    (markovPathLaw K x₀ n).map (fun p => f ∘ p) = markovPathLaw K' (f x₀) n := by
  induction n with
  | zero =>
    rw [markovPathLaw, markovPathLaw, PMF.pure_map]
    rfl
  | succ n ih =>
    rw [markovPathLaw, markovPathLaw, PMF.map_bind, ← ih, PMF.bind_map]
    congr 1
    funext p
    simp only [Function.comp_apply, PMF.map_comp]
    rw [← hK, PMF.map_comp]
    congr 1
    funext y
    exact Fin.comp_snoc f p y

/-- **The allele-frequency process is a Markov chain.** For every type $a$ and type configuration
$(\xi_0, \eta_0)$ with allele frequencies $(x, y)$ of $a$, the allele-frequency process of $a$
started at $(\xi_0, \eta_0)$ has law $\mathbb P_{x,y}$, that is, `frequencyLaw P x y`.

Source: derived here; [J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, *A new
coalescent for seed-bank models* (arXiv:1411.4747v3, 2016, Section 2.1, after (2.1), and
Proposition 2.2)][blath2016new] describes the allele frequencies as discrete-time Markov chains and
gives the transition probabilities of the pair. -/
theorem alleleFrequencyProcess_eq_frequencyLaw (P : Params) {E : Type*} [DecidableEq E] (a : E)
    (z₀ : Config P E) (n : ℕ) :
    alleleFrequencyProcess P a z₀ n =
      frequencyLaw P (alleleFrequencies P a z₀).1 (alleleFrequencies P a z₀).2 n := by
  rw [alleleFrequencyProcess, typeConfigurationProcess, frequencyLaw]
  exact markovPathLaw_map (step P) (frequencyStep P) (alleleFrequencies P a)
    (step_map_alleleFrequencies P a) z₀ n

end Domains.Biology.PopulationGenetics.Coalescent.SeedBankWrightFisher
