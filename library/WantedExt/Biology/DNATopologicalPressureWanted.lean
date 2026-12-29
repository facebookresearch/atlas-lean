/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.Ergodic.BernoulliShift
public import MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
# Topological pressure of DNA sequences

The wanted theorem states the claims of D. Koslicki and D. J. Thompson (not read; unverified)
that, for a potential `ψ` on the `64` nucleotide triplets, the transfer matrix `M` on the `16`
dinucleotides has a Perron eigenvalue `λ` whose positive eigenvectors give a stationary Markov
measure on the full shift over the four nucleotides, the equilibrium measure of `ψ`; that among
shift-invariant probability measures this measure maximizes entropy plus mean potential, with
maximum `log λ`, and that it has the Gibbs property; and that, for `n ≥ 2`, the largest pressure
of words of length `4^n + n - 1` is `log₄ ‖M^{n-2}‖^{1/n}`, where `‖M^{n-2}‖^{1/n} → λ`.
-/

@[expose] public section

open Filter MeasureTheory
open MathlibExt.Dynamics.Ergodic.BernoulliShift MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
open scoped Matrix Topology ENNReal

namespace WantedExt.Biology.DNATopologicalPressureWanted

-- The dinucleotides, as ordered pairs of nucleotides `Fin 4`.
@[nolint docBlame]
abbrev Dinucleotide := Fin 4 × Fin 4

-- The full shift space `Σ` of one-sided nucleotide sequences.
@[nolint docBlame]
abbrev Sequence := ℕ → Fin 4

-- The potential `ψ` read on a sequence through its first three letters.
@[nolint docBlame]
def potential (ψ : Fin 4 → Fin 4 → Fin 4 → ℝ) (x : Sequence) : ℝ := ψ (x 0) (x 1) (x 2)

-- The weight `∑_{i=1}^{n-2} ψ(u_i u_{i+1} u_{i+2})` of a word of length `n`, indexed from `0`.
@[nolint docBlame]
def weight (ψ : Fin 4 → Fin 4 → Fin 4 → ℝ) {n : ℕ} (u : Fin n → Fin 4) : ℝ :=
  ∑ i : Fin (n - 2), ψ (u ⟨i, by have := i.isLt; omega⟩) (u ⟨i + 1, by have := i.isLt; omega⟩)
    (u ⟨i + 2, by have := i.isLt; omega⟩)

-- The set `SW_n(w)` of distinct length-`n` subwords of a word of length `4^n + n - 1`.
@[nolint docBlame]
noncomputable def subwords (n : ℕ) (w : Fin (4 ^ n + n - 1) → Fin 4) :
    Finset (Fin n → Fin 4) := by
  classical
  exact Finset.univ.filter fun u => ∃ (k : ℕ) (hk : k + n ≤ 4 ^ n + n - 1),
    ∀ i : Fin n, u i = w ⟨k + i, by have := i.isLt; omega⟩

-- The topological pressure `P(w, ψ)` of a word of length `4^n + n - 1`.
@[nolint docBlame]
noncomputable def wordPressure (ψ : Fin 4 → Fin 4 → Fin 4 → ℝ) (n : ℕ)
    (w : Fin (4 ^ n + n - 1) → Fin 4) : ℝ :=
  (1 / n) * Real.logb 4 (∑ u ∈ subwords n w, Real.exp (weight ψ u))

-- The quantity `P_max(ψ, n)`, summed over all words of length `n`.
@[nolint docBlame]
noncomputable def maxPressure (ψ : Fin 4 → Fin 4 → Fin 4 → ℝ) (n : ℕ) : ℝ :=
  (1 / n) * Real.logb 4 (∑ u : Fin n → Fin 4, Real.exp (weight ψ u))

-- The transfer matrix: `M_{(a,b),(b,c)} = e^{ψ(abc)}`, and `0` between non-overlapping pairs.
@[nolint docBlame]
noncomputable def transferMatrix (ψ : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    Matrix Dinucleotide Dinucleotide ℝ :=
  fun i j => if i.2 = j.1 then Real.exp (ψ i.1 i.2 j.2) else 0

-- The matrix `P_{ij} = M_{ij} r_j / (λ r_i)`.
@[nolint docBlame]
noncomputable def stochasticMatrix (ψ : Fin 4 → Fin 4 → Fin 4 → ℝ) (lam : ℝ)
    (r : Dinucleotide → ℝ) : Matrix Dinucleotide Dinucleotide ℝ :=
  fun i j => transferMatrix ψ i j * r j / (lam * r i)

-- The vector `p_i = l_i r_i / ∑_k l_k r_k`.
@[nolint docBlame]
noncomputable def stationaryVector (r l : Dinucleotide → ℝ) : Dinucleotide → ℝ :=
  fun i => l i * r i / ∑ k, l k * r k

-- The cylinder `[w]` of the sequences that begin with the word `w`.
@[nolint docBlame]
def wordCylinder {n : ℕ} (w : Fin n → Fin 4) : Set Sequence := {x | ∀ i : Fin n, x i = w i}

-- The cylinder masses that define the equilibrium measure:
-- `μ([x_1 ⋯ x_n]) = p(x_1x_2) P(x_1x_2, x_2x_3) ⋯ P(x_{n-2}x_{n-1}, x_{n-1}x_n)` for `n ≥ 2`.
@[nolint docBlame]
def IsEquilibriumCylinderLaw (ψ : Fin 4 → Fin 4 → Fin 4 → ℝ) (lam : ℝ)
    (r l : Dinucleotide → ℝ) (μ : ProbabilityMeasure Sequence) : Prop :=
  ∀ (n : ℕ) (w : Fin (n + 2) → Fin 4),
    (μ (wordCylinder w) : ℝ) = stationaryVector r l (w 0, w 1) *
      ∏ t : Fin n, stochasticMatrix ψ lam r (w t.castSucc.castSucc, w t.succ.castSucc)
        (w t.succ.castSucc, w t.succ.succ)

-- Entropy plus mean potential, `h_m + ∫ ψ dm`, in the extended reals.
@[nolint docBlame]
noncomputable def freeEnergy (ψ : Fin 4 → Fin 4 → Fin 4 → ℝ) (m : ProbabilityMeasure Sequence) :
    EReal :=
  (ksEntropy (m : Measure Sequence) shift : EReal) +
    ((∫ x, potential ψ x ∂(m : Measure Sequence) : ℝ) : EReal)

-- The entrywise `ℓ¹` norm `‖A‖ = ∑_{i,j} |a_{ij}|`.
@[nolint docBlame]
noncomputable def entrywiseNorm (A : Matrix Dinucleotide Dinucleotide ℝ) : ℝ :=
  ∑ i, ∑ j, |A i j|

/-- **Equilibrium measure and Perron–Frobenius formula for the pressure of a triplet
potential.** Let the nucleotides be `Fin 4`, let `ψ` weigh each of the `64` triplets, and let
`σ` be the left shift on the full shift `Σ = (Fin 4)^ℕ`, where `ψ` acts on a sequence through
its first three letters. On the `16` dinucleotides, `M_{(a,b),(b,c)} = e^{ψ(abc)}` and the other
entries of `M` are `0`. The topological pressure of a word `w` of length `4^n + n - 1` is
`P(w, ψ) = (1/n) log₄ ∑_{u ∈ SW_n(w)} exp(∑_{i=1}^{n-2} ψ(u_i u_{i+1} u_{i+2}))`, summed over its
distinct length-`n` subwords, and `h_m` is the Kolmogorov–Sinai entropy of `(Σ, m, σ)`.

D. Koslicki and D. J. Thompson, arXiv:1109.5999 (2011), Sections 2, 4 and 5 (Theorems 5.1–5.4)
(not read; unverified), state that:

* `M` has a simple maximal eigenvalue `λ > 0` with positive right and left eigenvectors `r`
  and `l`; the matrix `P_{ij} = M_{ij} r_j / (λ r_i)` is stochastic, and
  `p_i = l_i r_i / ∑_k l_k r_k` is its stationary vector;
* the equilibrium measure `μ_ψ`, given on cylinders by
  `μ_ψ([x_1 ⋯ x_n]) = p(x_1x_2) P(x_1x_2, x_2x_3) ⋯ P(x_{n-2}x_{n-1}, x_{n-1}x_n)`, is the unique
  equilibrium measure for `ψ` on the full shift: it attains the supremum `P(Σ, ψ)` of
  `h_m + ∫ ψ dm` over shift-invariant probability measures `m`, and
  `P(Σ, ψ) = h_{μ_ψ} + ∫ ψ dμ_ψ = log λ` (Theorem 5.2);
* (Gibbs property, Theorem 5.3) there is `C > 1` with
  `C⁻¹ ≤ μ_ψ([w]) / exp(-n P(Σ, ψ) + ∑_{i=1}^{n-2} ψ(w_i w_{i+1} w_{i+2})) ≤ C` for every `n`
  and every word `w` of length `n`;
* (maximal pressure, Theorem 5.4) the largest topological pressure of a word of length
  `4^n + n - 1`, attained by a word containing every length-`n` word, is
  `P_max(ψ, n) = (1/n) log₄ ∑_{u ∈ (Fin 4)^n} exp(∑_{i=1}^{n-2} ψ(u_i u_{i+1} u_{i+2}))`, which
  equals `log₄ ‖M^{n-2}‖^{1/n}`, with `‖·‖` the entrywise `ℓ¹` norm; and `‖M^{n-2}‖^{1/n} → λ`.

The source's claim that this convergence is exponentially fast, which the page marks false, is
not stated.

Conventions:

* a simple maximal eigenvalue is algebraically simple and equals the spectral radius;
* the later claims are made for every positive eigenvalue with positive eigenvectors `r` and `l`;
* `μ_ψ` is any probability measure with these cylinder masses for `n ≥ 2`; the statement claims
  that one exists;
* `P(Σ, ψ)` is the supremum of `h_m + ∫ ψ dm` in the extended reals; the Gibbs bounds use `log λ`;
* `n ≥ 1` for pressures of words and `P_max`, and `n ≥ 2` for the formula with `M^{n-2}`.

Source: [D. Koslicki and D. J. Thompson, *Coding sequence density estimation via topological
pressure* (Sections 2, 4 and 5, Theorems 5.1–5.4)
(not read; unverified)][koslicki2011coding]. -/
theorem_wanted tripletPotential_equilibriumMeasure (ψ : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∃ (lam : ℝ) (r l : Dinucleotide → ℝ), 0 < lam ∧ (∀ i, 0 < r i) ∧ (∀ i, 0 < l i) ∧
      transferMatrix ψ *ᵥ r = lam • r ∧ l ᵥ* transferMatrix ψ = lam • l ∧
      ENNReal.ofReal lam = spectralRadius ℂ ((transferMatrix ψ).map (algebraMap ℝ ℂ)) ∧
      ((transferMatrix ψ).map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity (lam : ℂ) = 1) ∧
    ∀ (lam : ℝ) (r l : Dinucleotide → ℝ), 0 < lam → (∀ i, 0 < r i) → (∀ i, 0 < l i) →
      transferMatrix ψ *ᵥ r = lam • r → l ᵥ* transferMatrix ψ = lam • l →
      stochasticMatrix ψ lam r ∈ Matrix.rowStochastic ℝ Dinucleotide ∧
      stationaryVector r l ᵥ* stochasticMatrix ψ lam r = stationaryVector r l ∧
      (∃ μ : ProbabilityMeasure Sequence, IsEquilibriumCylinderLaw ψ lam r l μ) ∧
      (∀ μ : ProbabilityMeasure Sequence, IsEquilibriumCylinderLaw ψ lam r l μ →
        MeasurePreserving shift (μ : Measure Sequence) μ ∧
        freeEnergy ψ μ = (Real.log lam : EReal) ∧
        (∀ m : ProbabilityMeasure Sequence, MeasurePreserving shift (m : Measure Sequence) m →
          freeEnergy ψ m ≤ freeEnergy ψ μ) ∧
        (∀ m : ProbabilityMeasure Sequence, MeasurePreserving shift (m : Measure Sequence) m →
          freeEnergy ψ m = freeEnergy ψ μ → m = μ) ∧
        ∃ C : ℝ, 1 < C ∧ ∀ (n : ℕ) (w : Fin n → Fin 4),
          C⁻¹ ≤ (μ (wordCylinder w) : ℝ) / Real.exp (-(n * Real.log lam) + weight ψ w) ∧
          (μ (wordCylinder w) : ℝ) / Real.exp (-(n * Real.log lam) + weight ψ w) ≤ C) ∧
      (∀ n : ℕ, 1 ≤ n →
        IsGreatest (Set.range (wordPressure ψ n)) (maxPressure ψ n) ∧
        ∃ w, subwords n w = Finset.univ ∧ wordPressure ψ n w = maxPressure ψ n) ∧
      (∀ n : ℕ, 2 ≤ n → maxPressure ψ n =
        Real.logb 4 (entrywiseNorm (transferMatrix ψ ^ (n - 2)) ^ (1 / (n : ℝ)))) ∧
      Tendsto (fun n : ℕ => entrywiseNorm (transferMatrix ψ ^ (n - 2)) ^ (1 / (n : ℝ)))
        atTop (𝓝 lam)

end WantedExt.Biology.DNATopologicalPressureWanted

end
