/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.LyapunovEquation
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Stationary
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Diagonal
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Ring

/-!
# Edge decomposition for a first-order transition network

`N` individuals, such as ion channels, move independently among the states of a finite set `ι`
along the edges `k ∈ E` of a finite directed graph, edge `k` going from `i(k)` to `j(k)` with
per-capita rate `α k`. With the stoichiometry vectors `ζ_k = e_{j(k)} - e_{i(k)}`, the occupancy
means evolve by the transposed generator `L x = ∑_k ζ_k α_k x_{i(k)}`. For a stationary
probability vector `π`, set `J_k = N α_k π_{i(k)}`, let the noise matrix `B_k` have column `k`
equal to `√J_k ζ_k` and its other columns zero, let `B = ∑_k B_k`, and let
`C = N (diag π - π πᵀ)`.

In the setting of Schmidt, Galán and Thomas (an irreducible network in detailed balance), `C` is
the stationary covariance matrix of the occupancies, the covariance of the multinomial stationary
snapshots of the population. Citing earlier work for the Lyapunov equation `L C + C Lᵀ = -B Bᵀ`,
their Theorem 1 states that `C` is its unique solution among symmetric matrices with zero column
sums and that it splits uniquely and linearly over the edges, `C = ∑_k C_k`, where `C_k` solves
the same equation with `B_k B_kᵀ` in place of `B Bᵀ` and
`C_k = ∫₀^∞ e^{tL} B_k B_kᵀ (e^{tL})ᵀ dt`; they call the contribution of an edge to a stationary
variance its importance. The theorems below state the Lyapunov equation, the uniqueness of its
solution, the edge decomposition and the integral formula for the matrix `C = N (diag π - π πᵀ)`
as defined, each under the hypotheses it lists; the module constructs neither the population
process, nor its Langevin approximation, nor their covariances.

## Main definitions

* `stoichiometry src tgt k`: the stoichiometry vector `ζ_k = e_{j(k)} - e_{i(k)}`.
* `transposedGenerator src tgt α`: the matrix `L` with `L x = ∑_k ζ_k α_k x_{i(k)}`.
* `noiseMatrix src tgt α N π k`: the matrix `B_k`.
* `stationaryCovariance N π`: the matrix `N (diag π - π πᵀ)`.

## Main results

* `stationaryCovariance_edge_decomposition`: Theorem 1 of the source, the Lyapunov equation for
  `C`, the uniqueness of its solution, and the edge decomposition `C = ∑_k C_k`, with
  `∑_k Mᵀ C_k M = Mᵀ C M` for every `M`.
* `edge_contribution_eq_integral`: the integral formula for `C_k` (Eq. 29 of the source) under
  detailed balance with a positive `π`.

## Implementation notes

* The decomposition needs only a one-dimensional kernel of `L` (Lemma 1, in
  `MathlibExt.Probability.Process.ContinuousTimeMarkovChain.LyapunovEquation`). The source
  states Theorem 1 for an irreducible network satisfying detailed balance, with `L` diagonalizable
  with real eigenvalues, and identifies `C` as the stationary covariance of the population
  through the multinomial law of its stationary snapshots; neither the population process nor
  its Langevin approximation is constructed here.
* The integral formula assumes detailed balance with a positive `π` and a one-dimensional
  kernel. Its integrand is written entrywise, as a real function of `t`.
* Edges may be loops or parallel; a loop has `ζ_k = 0` and contributes nothing. Rates are
  arbitrary reals in the definitions, and `√x = 0` for `x < 0`.

## References

* [D. R. Schmidt, R. F. Galán and P. J. Thomas, *Stochastic shielding and edge importance for
  Markov chains with timescale separation* (Results, Theorem 1; Methods, Notation and Lyapunov
  equation)][schmidt2018stochastic]
-/

@[expose] public noncomputable section

open Finset Matrix ProbabilityTheory

namespace Domains.Biology.Neuroscience.EdgeCovarianceDecomposition

variable {ι E : Type*}

/-- **Stoichiometry vector of an edge of a transition network.** For edges with source map $i$
and target map $j$ from an edge set $E$ to a state set $\iota$, the stoichiometry vector of edge
$k$ is $\zeta_k = e_{j(k)} - e_{i(k)} \in \mathbb{R}^\iota$, where $e_s$ is the standard basis
vector of state $s$.

Source: introduced here, for the stoichiometry vectors of [D. R. Schmidt, R. F. Galán and
P. J. Thomas, *Stochastic shielding and edge importance for Markov chains with timescale
separation* (Methods, Notation)][schmidt2018stochastic], which are defined there for edges whose
source and target states differ. -/
def stoichiometry [DecidableEq ι] (src tgt : E → ι) (k : E) : ι → ℝ :=
  Pi.single (tgt k) 1 - Pi.single (src k) 1

/-- **Transposed generator of a first-order transition network.** For the edges $k$ of a
finite set $E$, edge $k$ going from state $i(k)$ to state $j(k)$ of a set $\iota$, with real rates
$\alpha_k$, the real $\iota \times \iota$ matrix $L = \sum_k \alpha_k \zeta_k e_{i(k)}^\top$, where
$\zeta_k = e_{j(k)} - e_{i(k)}$ is the stoichiometry vector of edge $k$ and $e_s$ is the standard
basis vector of state $s$.

Source: introduced here, for the graph Laplacian $L = (A - D)^\top$ of [D. R. Schmidt,
R. F. Galán and P. J. Thomas, *Stochastic shielding and edge importance for Markov chains with
timescale separation* (Methods, Notation, Eq. 32)][schmidt2018stochastic], which is defined there
for nonnegative rates on directed edges with distinct endpoints, at most one edge from each state
to each other state. -/
def transposedGenerator [DecidableEq ι] [Fintype E] (src tgt : E → ι) (α : E → ℝ) : Matrix ι ι ℝ :=
  ∑ k, α k • vecMulVec (stoichiometry src tgt k) (Pi.single (src k) 1)

/-- **Noise matrix of an edge of a first-order transition network.** For the edges $k$ of a set
$E$, edge $k$ going from state $i(k)$ to state $j(k)$ of a set $\iota$ of states, with real rates
$\alpha_k$, a natural number $N$ and a vector $\pi \in \mathbb{R}^\iota$, let
$J_k = N \alpha_k \pi_{i(k)}$. The noise matrix $B_k$ is the real $\iota \times E$ matrix whose
column $k$ is $\sqrt{J_k}\,\zeta_k$, with $\zeta_k = e_{j(k)} - e_{i(k)}$ and $e_s$ the standard
basis vector of state $s$, and whose other columns are zero (with $\sqrt{x} = 0$ for $x < 0$).

Source: introduced here, for the matrices $B_k$ of [D. R. Schmidt, R. F. Galán and P. J. Thomas,
*Stochastic shielding and edge importance for Markov chains with timescale separation* (Methods,
Notation, Eqs. 36–37)][schmidt2018stochastic], which are defined there for nonnegative rates and
the stationary distribution $\pi$. -/
def noiseMatrix [DecidableEq ι] [DecidableEq E] (src tgt : E → ι) (α : E → ℝ) (N : ℕ)
    (π : ι → ℝ) (k : E) : Matrix ι E ℝ :=
  Matrix.of fun i l => if l = k then √((N : ℝ) * α k * π (src k)) * stoichiometry src tgt k i
    else 0

/-- **The matrix $N(\operatorname{diag}\pi - \pi\pi^\top)$.** For a set $\iota$ of states, a
natural number $N$ and a vector $\pi \in \mathbb{R}^\iota$, the real $\iota \times \iota$ matrix
$C = N(\operatorname{diag}\pi - \pi\pi^\top)$, with entries $C_{ii} = N\pi_i(1 - \pi_i)$ and
$C_{ij} = -N\pi_i\pi_j$ for $i \neq j$.

Source: introduced here, for the stationary covariance matrix of [D. R. Schmidt, R. F. Galán and
P. J. Thomas, *Stochastic shielding and edge importance for Markov chains with timescale
separation* (Methods, Lyapunov equation)][schmidt2018stochastic], which is given there, for an
irreducible network satisfying detailed balance (Methods, Notation), as the covariance of the
multinomial stationary snapshots of a population of $N$ individuals with stationary distribution
$\pi$. -/
def stationaryCovariance [DecidableEq ι] (N : ℕ) (π : ι → ℝ) : Matrix ι ι ℝ :=
  (N : ℝ) • (diagonal π - vecMulVec π π)

/-! ### Entries and algebraic facts -/

private theorem transposedGenerator_apply [DecidableEq ι] [Fintype E] (src tgt : E → ι) (α : E → ℝ)
    (i j : ι) :
    transposedGenerator src tgt α i j =
      ∑ k, if src k = j then α k * stoichiometry src tgt k i else 0 := by
  simp only [transposedGenerator, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.single_apply, smul_eq_mul]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : src k = j
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem sum_stoichiometry [Fintype ι] [DecidableEq ι] (src tgt : E → ι) (k : E) :
    ∑ i, stoichiometry src tgt k i = 0 := by
  simp [stoichiometry, sum_sub_distrib]

private theorem transposedGenerator_mulVec_apply [Fintype ι] [DecidableEq ι] [Fintype E]
    (src tgt : E → ι) (α : E → ℝ) (x : ι → ℝ)
    (i : ι) :
    (transposedGenerator src tgt α *ᵥ x) i = ∑ k, α k * x (src k) * stoichiometry src tgt k i := by
  simp only [mulVec, dotProduct, transposedGenerator_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  ring

private theorem isRateMatrix_transpose_transposedGenerator [Fintype ι] [DecidableEq ι]
    [Fintype E] (src tgt : E → ι) {α : E → ℝ}
    (hα : ∀ k, 0 ≤ α k) : IsRateMatrix (transposedGenerator src tgt α)ᵀ where
  nonneg_of_ne := by
    intro i j hij
    rw [transpose_apply, transposedGenerator_apply]
    refine sum_nonneg fun k _ => ?_
    split_ifs with h
    · subst h
      simp only [stoichiometry, Pi.sub_apply, Pi.single_apply, Ne.symm hij, ite_false,
        sub_zero]
      split_ifs
      · simpa using hα k
      · simp
    · exact le_rfl
  sum_row := by
    intro i
    simp only [transpose_apply, transposedGenerator_apply]
    rw [sum_comm]
    refine sum_eq_zero fun k _ => ?_
    split_ifs
    · simp [← mul_sum, sum_stoichiometry]
    · simp

/-- The per-edge identity `ζ eₛᵀ + eₛ ζᵀ + ζ ζᵀ = diag ζ` for `ζ = e_t - e_s`, entrywise. -/
private theorem stoich_identity [DecidableEq ι] (s t i j : ι) :
    ((Pi.single t 1 : ι → ℝ) i - (Pi.single s 1 : ι → ℝ) i) * (Pi.single s 1 : ι → ℝ) j +
        (Pi.single s 1 : ι → ℝ) i * ((Pi.single t 1 : ι → ℝ) j - (Pi.single s 1 : ι → ℝ) j) +
        ((Pi.single t 1 : ι → ℝ) i - (Pi.single s 1 : ι → ℝ) i) *
          ((Pi.single t 1 : ι → ℝ) j - (Pi.single s 1 : ι → ℝ) j) =
      if i = j then (Pi.single t 1 : ι → ℝ) i - (Pi.single s 1 : ι → ℝ) i else 0 := by
  have h : ((Pi.single t 1 : ι → ℝ) i - (Pi.single s 1 : ι → ℝ) i) * (Pi.single s 1 : ι → ℝ) j +
        (Pi.single s 1 : ι → ℝ) i * ((Pi.single t 1 : ι → ℝ) j - (Pi.single s 1 : ι → ℝ) j) +
        ((Pi.single t 1 : ι → ℝ) i - (Pi.single s 1 : ι → ℝ) i) *
          ((Pi.single t 1 : ι → ℝ) j - (Pi.single s 1 : ι → ℝ) j) =
      (Pi.single t 1 : ι → ℝ) i * (Pi.single t 1 : ι → ℝ) j -
        (Pi.single s 1 : ι → ℝ) i * (Pi.single s 1 : ι → ℝ) j := by ring
  rw [h]
  simp only [Pi.single_apply]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    split_ifs <;> norm_num
  · simp only [hij, ite_false]
    by_cases hit : i = t <;> by_cases hjt : j = t <;> by_cases his : i = s <;>
      by_cases hjs : j = s <;> simp_all

private theorem noiseMatrix_mul_transpose [DecidableEq ι] [Fintype E] [DecidableEq E]
    (src tgt : E → ι) (α : E → ℝ) (N : ℕ) (π : ι → ℝ) (k : E) (hJ : 0 ≤ (N : ℝ) * α k * π (src k)) :
    noiseMatrix src tgt α N π k * (noiseMatrix src tgt α N π k)ᵀ =
      ((N : ℝ) * α k * π (src k)) •
        vecMulVec (stoichiometry src tgt k) (stoichiometry src tgt k) := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, noiseMatrix, of_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul]
  rw [sum_eq_single k (fun l _ hl => by simp [hl]) (fun h => absurd (mem_univ k) h)]
  simp only [ite_true]
  have hs : √((N : ℝ) * α k * π (src k)) * √((N : ℝ) * α k * π (src k)) =
      (N : ℝ) * α k * π (src k) := Real.mul_self_sqrt hJ
  calc √((N : ℝ) * α k * π (src k)) * stoichiometry src tgt k i *
        (√((N : ℝ) * α k * π (src k)) * stoichiometry src tgt k j)
      = (√((N : ℝ) * α k * π (src k)) * √((N : ℝ) * α k * π (src k))) *
          (stoichiometry src tgt k i * stoichiometry src tgt k j) := by ring
    _ = _ := by rw [hs]

private theorem sum_noiseMatrix_mul_transpose [DecidableEq ι] [Fintype E] [DecidableEq E]
    (src tgt : E → ι) (α : E → ℝ) (N : ℕ)
    (π : ι → ℝ) :
    (∑ k, noiseMatrix src tgt α N π k) * (∑ k, noiseMatrix src tgt α N π k)ᵀ =
      ∑ k, noiseMatrix src tgt α N π k * (noiseMatrix src tgt α N π k)ᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sum_apply, transpose_apply, noiseMatrix, of_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_mul_sum, sum_eq_single l, sum_eq_single l]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (mem_univ l) h
  · intro b _ hb
    refine sum_eq_zero fun c _ => ?_
    simp [Ne.symm hb]
  · intro h; exact absurd (mem_univ l) h

private theorem neg_noise_mem [Fintype ι] [DecidableEq ι] (src tgt : E → ι) (k : E) (J : ℝ) :
    -(J • vecMulVec (stoichiometry src tgt k) (stoichiometry src tgt k)) ∈ symmZeroColSum ι := by
  refine neg_mem ⟨?_, fun j => ?_⟩
  · rw [transpose_smul, transpose_vecMulVec]
  · simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, ← mul_sum, ← sum_mul,
      sum_stoichiometry, mul_zero, zero_mul]

private theorem stationaryCovariance_mem [Fintype ι] [DecidableEq ι] (N : ℕ) {π : ι → ℝ}
    (hπ1 : ∑ i, π i = 1) :
    stationaryCovariance N π ∈ symmZeroColSum ι := by
  refine ⟨?_, fun j => ?_⟩
  · rw [stationaryCovariance, transpose_smul, transpose_sub, diagonal_transpose,
      transpose_vecMulVec]
  · simp only [stationaryCovariance, Matrix.smul_apply, Matrix.sub_apply, diagonal_apply,
      vecMulVec_apply, smul_eq_mul, ← mul_sum, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true,
      ← sum_mul, hπ1, one_mul, sub_self, mul_zero]

private theorem lyapunov_stationaryCovariance [Fintype ι] [DecidableEq ι] [Fintype E]
    (src tgt : E → ι) (α : E → ℝ) (N : ℕ)
    {π : ι → ℝ} (hLπ : transposedGenerator src tgt α *ᵥ π = 0) :
    transposedGenerator src tgt α * stationaryCovariance N π +
        stationaryCovariance N π * (transposedGenerator src tgt α)ᵀ =
      -∑ k, ((N : ℝ) * α k * π (src k)) •
        vecMulVec (stoichiometry src tgt k) (stoichiometry src tgt k) := by
  set L := transposedGenerator src tgt α with hLdef
  have hrow : ∀ i, ∑ j, L i j * π j = 0 := fun i => by
    simpa [mulVec, dotProduct] using congrFun hLπ i
  have hLC : ∀ i j, (L * stationaryCovariance N π) i j = (N : ℝ) * (L i j * π j) := by
    intro i j
    simp only [Matrix.mul_apply, stationaryCovariance, Matrix.smul_apply, Matrix.sub_apply,
      diagonal_apply, vecMulVec_apply, smul_eq_mul]
    have e : ∀ k, L i k * ((N : ℝ) * ((if k = j then π k else 0) - π k * π j)) =
        (N : ℝ) * ((if k = j then L i k * π k else 0) - L i k * π k * π j) := by
      intro k; split_ifs <;> ring
    rw [sum_congr rfl fun k _ => e k, ← mul_sum, sum_sub_distrib, sum_ite_eq', ← sum_mul,
      hrow i]
    simp
  have hCL : ∀ i j, (stationaryCovariance N π * Lᵀ) i j = (N : ℝ) * (π i * L j i) := by
    intro i j
    simp only [Matrix.mul_apply, stationaryCovariance, Matrix.smul_apply, Matrix.sub_apply,
      diagonal_apply, vecMulVec_apply, smul_eq_mul, transpose_apply]
    have e : ∀ k, (N : ℝ) * ((if i = k then π i else 0) - π i * π k) * L j k =
        (N : ℝ) * ((if i = k then π i * L j k else 0) - π i * (L j k * π k)) := by
      intro k; split_ifs <;> ring
    rw [sum_congr rfl fun k _ => e k, ← mul_sum, sum_sub_distrib, sum_ite_eq, ← mul_sum,
      hrow j]
    simp
  ext i j
  rw [Matrix.add_apply, hLC, hCL, Matrix.neg_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  have hLπi : ∑ k, α k * π (src k) * stoichiometry src tgt k i = 0 := by
    rw [← transposedGenerator_mulVec_apply]; exact congrFun hLπ i
  set e : E → ι → ℝ := fun k x => (Pi.single (src k) 1 : ι → ℝ) x with hedef
  have hkey : ∀ k, α k * π (src k) *
      (stoichiometry src tgt k i * e k j + e k i * stoichiometry src tgt k j +
        stoichiometry src tgt k i * stoichiometry src tgt k j) =
      if i = j then α k * π (src k) * stoichiometry src tgt k i else 0 := by
    intro k
    simp only [hedef, stoichiometry, Pi.sub_apply]
    rw [stoich_identity (src k) (tgt k) i j]
    split_ifs <;> ring
  have hsum : ∑ k, α k * π (src k) *
      (stoichiometry src tgt k i * e k j + e k i * stoichiometry src tgt k j +
        stoichiometry src tgt k i * stoichiometry src tgt k j) = 0 := by
    rw [sum_congr rfl fun k _ => hkey k]
    split_ifs
    · exact hLπi
    · simp
  have hLij : L i j * π j = ∑ k, α k * π (src k) * (stoichiometry src tgt k i * e k j) := by
    rw [hLdef, transposedGenerator_apply, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rcases eq_or_ne (src k) j with h | h
    · subst h
      simp only [hedef, ite_true, Pi.single_eq_same]
      ring
    · simp only [hedef, h, ite_false, zero_mul, Pi.single_eq_of_ne (Ne.symm h), mul_zero]
  have hLji : π i * L j i = ∑ k, α k * π (src k) * (e k i * stoichiometry src tgt k j) := by
    rw [hLdef, transposedGenerator_apply, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rcases eq_or_ne (src k) i with h | h
    · subst h
      simp only [hedef, ite_true, Pi.single_eq_same]
      ring
    · simp only [hedef, h, ite_false, mul_zero, Pi.single_eq_of_ne (Ne.symm h), zero_mul]
  rw [hLij, hLji]
  have h3 : ∑ k, α k * π (src k) * (stoichiometry src tgt k i * e k j) +
      ∑ k, α k * π (src k) * (e k i * stoichiometry src tgt k j) =
      -∑ k, α k * π (src k) * (stoichiometry src tgt k i * stoichiometry src tgt k j) := by
    simp only [mul_add, sum_add_distrib] at hsum
    linarith
  rw [← mul_add, h3, mul_neg, mul_sum]
  exact congrArg Neg.neg (sum_congr rfl fun k _ => by ring)

/-! ### The edge decomposition -/

/-- **Lyapunov equation and edge decomposition for a first-order transition network.** Let $N$
individuals move among the states of a finite set $\iota$ along the edges $k$ of a finite set
$E$, edge $k$ going from state $i(k)$ to state $j(k)$ with rate $\alpha_k > 0$. Let $L$ be the
transposed generator ($L x = \sum_k \zeta_k \alpha_k x_{i(k)}$ with
$\zeta_k = e_{j(k)} - e_{i(k)}$, where $e_s$ is the standard basis vector of state $s$), let $\pi$
be a probability vector with $L\pi = 0$, let $B_k$ be the real $\iota \times E$ matrix whose
column $k$ is $\sqrt{J_k}\,\zeta_k$ with $J_k = N\alpha_k\pi_{i(k)}$ and whose other columns
vanish, $B = \sum_k B_k$, and $C = N(\operatorname{diag}\pi - \pi\pi^\top)$. Let $\mathcal{Y}$
be the space of symmetric real $\iota \times \iota$ matrices whose columns sum to $0$. Suppose
the kernel of $L$ is one-dimensional. Then:

1. $C \in \mathcal{Y}$ and $L C + C L^\top = -B B^\top$, and every $C' \in \mathcal{Y}$ with
   $L C' + C' L^\top = -B B^\top$ equals $C$;
2. for each edge $k$ there is exactly one $C_k \in \mathcal{Y}$ with
   $L C_k + C_k L^\top = -B_k B_k^\top$;
3. for every family of matrices $C_k \in \mathcal{Y}$ with
   $L C_k + C_k L^\top = -B_k B_k^\top$ for all $k$, $C = \sum_k C_k$, and
   $\sum_k M^\top C_k M = M^\top C M$ for every $M \in \mathbb{R}^\iota$.

Source: [D. R. Schmidt, R. F. Galán and P. J. Thomas, *Stochastic shielding and edge importance
for Markov chains with timescale separation* (Results, Theorem 1, Eqs. 28 and 30, and the
paragraph after its proof; Methods, Lyapunov equation, Eq. 46)][schmidt2018stochastic], which is
stated there for an irreducible network satisfying detailed balance whose $L$ has a real
biorthogonal eigenbasis (Methods, Notation, Eqs. 33–35), with $C$ the stationary covariance
matrix of the occupancies, given there as the covariance of the multinomial stationary snapshots
of the population (Methods, Lyapunov equation). -/
theorem stationaryCovariance_edge_decomposition [Fintype ι] [DecidableEq ι] [Fintype E]
    [DecidableEq E] (src tgt : E → ι) {α : E → ℝ}
    (hα : ∀ k, 0 < α k) (N : ℕ) {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i) (hπ1 : ∑ i, π i = 1)
    (hLπ : transposedGenerator src tgt α *ᵥ π = 0)
    (hker : Module.finrank ℝ (LinearMap.ker (transposedGenerator src tgt α).mulVecLin) = 1) :
    let L := transposedGenerator src tgt α
    let B := noiseMatrix src tgt α N π
    let C := stationaryCovariance N π
    (C ∈ symmZeroColSum ι ∧ L * C + C * Lᵀ = -((∑ k, B k) * (∑ k, B k)ᵀ) ∧
      ∀ C' ∈ symmZeroColSum ι, L * C' + C' * Lᵀ = -((∑ k, B k) * (∑ k, B k)ᵀ) → C' = C) ∧
    (∀ k, ∃! Ck, Ck ∈ symmZeroColSum ι ∧ L * Ck + Ck * Lᵀ = -(B k * (B k)ᵀ)) ∧
    ∀ Cs : E → Matrix ι ι ℝ,
      (∀ k, Cs k ∈ symmZeroColSum ι ∧ L * Cs k + Cs k * Lᵀ = -(B k * (B k)ᵀ)) →
      ∑ k, Cs k = C ∧ ∀ M : ι → ℝ, ∑ k, M ⬝ᵥ (Cs k *ᵥ M) = M ⬝ᵥ (C *ᵥ M) := by
  intro L B C
  have hα0 : ∀ k, 0 ≤ α k := fun k => (hα k).le
  have hL : IsRateMatrix Lᵀ := isRateMatrix_transpose_transposedGenerator src tgt hα0
  have hπ0 : π ≠ 0 := by
    intro h0
    simp [h0] at hπ1
  have hJ : ∀ k, 0 ≤ (N : ℝ) * α k * π (src k) := fun k =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (hα0 k)) (hπ (src k))
  have hBk : ∀ k, B k * (B k)ᵀ = ((N : ℝ) * α k * π (src k)) •
      vecMulVec (stoichiometry src tgt k) (stoichiometry src tgt k) := fun k =>
    noiseMatrix_mul_transpose src tgt α N π k (hJ k)
  have hBB : (∑ k, B k) * (∑ k, B k)ᵀ = ∑ k, ((N : ℝ) * α k * π (src k)) •
      vecMulVec (stoichiometry src tgt k) (stoichiometry src tgt k) := by
    rw [sum_noiseMatrix_mul_transpose]
    exact sum_congr rfl fun k _ => hBk k
  have hCmem : C ∈ symmZeroColSum ι := stationaryCovariance_mem N hπ1
  have hCeq : L * C + C * Lᵀ = -((∑ k, B k) * (∑ k, B k)ᵀ) := by
    rw [hBB]; exact lyapunov_stationaryCovariance src tgt α N hLπ
  have hFmem : -((∑ k, B k) * (∑ k, B k)ᵀ) ∈ symmZeroColSum ι := by
    rw [hBB, ← sum_neg_distrib]
    exact sum_mem fun k _ => neg_noise_mem src tgt k _
  have huniq := existsUnique_lyapunov_mem_symmZeroColSum hL hker hLπ hπ0 hπ hFmem
  have hCuniq : ∀ C' ∈ symmZeroColSum ι, L * C' + C' * Lᵀ = -((∑ k, B k) * (∑ k, B k)ᵀ) →
      C' = C := fun C' hC' hC'eq => huniq.unique ⟨hC', hC'eq⟩ ⟨hCmem, hCeq⟩
  refine ⟨⟨hCmem, hCeq, hCuniq⟩, fun k => ?_, fun Cs hCs => ?_⟩
  · have hFk : -(B k * (B k)ᵀ) ∈ symmZeroColSum ι := by
      rw [hBk]; exact neg_noise_mem src tgt k _
    exact existsUnique_lyapunov_mem_symmZeroColSum hL hker hLπ hπ0 hπ hFk
  · have hsum_mem : ∑ k, Cs k ∈ symmZeroColSum ι := sum_mem fun k _ => (hCs k).1
    have hsum_eq : L * (∑ k, Cs k) + (∑ k, Cs k) * Lᵀ = -((∑ k, B k) * (∑ k, B k)ᵀ) := by
      rw [Matrix.mul_sum, Matrix.sum_mul, ← sum_add_distrib, sum_noiseMatrix_mul_transpose,
        ← sum_neg_distrib]
      exact sum_congr rfl fun k _ => (hCs k).2
    have hCs_sum : ∑ k, Cs k = C := hCuniq _ hsum_mem hsum_eq
    refine ⟨hCs_sum, fun M => ?_⟩
    rw [← hCs_sum, sum_mulVec, dotProduct_sum]

-- Proof idea: with `D = diag(√π)`, the matrix `D⁻¹ L D` is symmetric, so the spectral theorem
-- diagonalizes it over `ℝ`.

/-- If a vector `π` with positive entries satisfies `π i * L j i = π j * L i j` for all `i, j`,
then `L = V diag(d) V⁻¹` for an invertible real matrix `V` and a real vector `d`. -/
private theorem exists_diagonalization_of_isDetailedBalance [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i) (hdb : IsDetailedBalance π Lᵀ) :
    ∃ (V : Matrix ι ι ℝ) (d : ι → ℝ), IsUnit V ∧ L = V * diagonal d * V⁻¹ := by
  set s : ι → ℝ := fun i => √(π i) with hsdef
  have hs : ∀ i, 0 < s i := fun i => Real.sqrt_pos.2 (hπ i)
  have hss : ∀ i, s i * s i = π i := fun i => Real.mul_self_sqrt (hπ i).le
  set Ds : Matrix ι ι ℝ := diagonal s with hDsdef
  set Di : Matrix ι ι ℝ := diagonal fun i => (s i)⁻¹ with hDidef
  have hDsDi : Ds * Di = 1 := by
    rw [hDsdef, hDidef, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    exact mul_inv_cancel₀ (hs i).ne'
  have hDiDs : Di * Ds = 1 := by
    rw [hDsdef, hDidef, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    exact inv_mul_cancel₀ (hs i).ne'
  set S : Matrix ι ι ℝ := Di * L * Ds with hSdef
  have hSentry : ∀ i j, S i j = (s i)⁻¹ * L i j * s j := by
    intro i j
    rw [hSdef, hDsdef, hDidef, mul_diagonal, diagonal_mul]
  have hS : S.IsHermitian := by
    change Sᴴ = S
    rw [conjTranspose_eq_transpose_of_trivial]
    ext i j
    rw [transpose_apply, hSentry, hSentry]
    have h := hdb i j
    simp only [transpose_apply, ← hss i, ← hss j] at h
    have hi := (hs i).ne'
    have hj := (hs j).ne'
    field_simp
    linear_combination h
  have hspec := hS.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set U : Matrix ι ι ℝ := (hS.eigenvectorUnitary : Matrix ι ι ℝ) with hUdef
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hUU' : star U * U = 1 := Unitary.coe_star_mul_self _
  have hVW : Ds * U * (star U * Di) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU, Matrix.one_mul, hDsDi]
  have hWV : star U * Di * (Ds * U) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Di, hDiDs, Matrix.one_mul, hUU']
  refine ⟨Ds * U, RCLike.ofReal ∘ hS.eigenvalues, ⟨⟨Ds * U, star U * Di, hVW, hWV⟩, rfl⟩, ?_⟩
  rw [Matrix.inv_eq_right_inv hVW]
  have hL : L = Ds * S * Di := by
    rw [hSdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hDsDi, Matrix.one_mul, Matrix.mul_assoc,
      hDsDi, Matrix.mul_one]
  conv_lhs => rw [hL, hspec]
  simp only [Matrix.mul_assoc]

/-- **Integral formula for the edge contributions of a first-order transition network.** Let $N$
individuals move among the states of a finite set $\iota$ along the edges $k$ of a finite set
$E$, edge $k$ going from state $i(k)$ to state $j(k)$ with rate $\alpha_k > 0$. Let $L$ be the
transposed generator ($L x = \sum_k \zeta_k \alpha_k x_{i(k)}$ with
$\zeta_k = e_{j(k)} - e_{i(k)}$, where $e_s$ is the standard basis vector of state $s$), let
$\pi$ be a vector with positive entries in detailed balance with $L$
($\pi_i L_{ji} = \pi_j L_{ij}$ for all states $i, j$), and let $B_k$ be the real $\iota \times E$
matrix whose column $k$ is $\sqrt{J_k}\,\zeta_k$ with $J_k = N\alpha_k\pi_{i(k)}$ and whose
other columns vanish. Suppose the kernel of $L$ is one-dimensional. If $C_k$ is a symmetric real
matrix whose columns sum to $0$ with
$L C_k + C_k L^\top = -B_k B_k^\top$, then for all states $i, j$ the function
$t \mapsto \bigl(e^{tL} B_k B_k^\top (e^{tL})^\top\bigr)_{ij}$ is integrable on $(0, \infty)$, and

$$(C_k)_{ij} = \int_0^\infty \bigl(e^{tL} B_k B_k^\top (e^{tL})^\top\bigr)_{ij}\,dt.$$

Source: [D. R. Schmidt, R. F. Galán and P. J. Thomas, *Stochastic shielding and edge importance
for Markov chains with timescale separation* (Results, Theorem 1, Eq. 29, and its
proof)][schmidt2018stochastic], which is stated there for an irreducible network satisfying
detailed balance whose $L$ has a real biorthogonal eigenbasis (Methods, Notation, Eqs. 33–35). -/
theorem edge_contribution_eq_integral [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]
    (src tgt : E → ι) {α : E → ℝ} (hα : ∀ k, 0 < α k) (N : ℕ) {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) (hdb : IsDetailedBalance π (transposedGenerator src tgt α)ᵀ)
    (hker : Module.finrank ℝ (LinearMap.ker (transposedGenerator src tgt α).mulVecLin) = 1)
    (k : E) {Ck : Matrix ι ι ℝ} (hCk : Ck ∈ symmZeroColSum ι)
    (hCkeq : transposedGenerator src tgt α * Ck + Ck * (transposedGenerator src tgt α)ᵀ =
      -(noiseMatrix src tgt α N π k * (noiseMatrix src tgt α N π k)ᵀ)) (i j : ι) :
    MeasureTheory.IntegrableOn (fun t : ℝ =>
        (NormedSpace.exp (t • transposedGenerator src tgt α) *
          (noiseMatrix src tgt α N π k * (noiseMatrix src tgt α N π k)ᵀ) *
          (NormedSpace.exp (t • transposedGenerator src tgt α))ᵀ) i j) (Set.Ioi 0) ∧
      Ck i j = ∫ t in Set.Ioi (0 : ℝ),
        (NormedSpace.exp (t • transposedGenerator src tgt α) *
          (noiseMatrix src tgt α N π k * (noiseMatrix src tgt α N π k)ᵀ) *
          (NormedSpace.exp (t • transposedGenerator src tgt α))ᵀ) i j := by
  set L := transposedGenerator src tgt α with hLdef
  have hL : IsRateMatrix Lᵀ := isRateMatrix_transpose_transposedGenerator src tgt fun k => (hα k).le
  have hLπ : L *ᵥ π = 0 := by
    ext a
    have hcol : ∑ b, L b a = 0 := by simpa [transpose_apply] using hL.sum_row a
    have h : ∀ b, L a b * π b = π a * L b a := fun b => by
      have := hdb a b
      simp only [transpose_apply] at this
      linarith
    simp only [mulVec, dotProduct, Pi.zero_apply]
    rw [sum_congr rfl fun b _ => h b, ← mul_sum, hcol, mul_zero]
  have hπ0 : π ≠ 0 := fun h0 => (hπ i).ne' (by simp [h0])
  obtain ⟨V, d, hV, hLV⟩ := exists_diagonalization_of_isDetailedBalance hπ hdb
  have hF : -(noiseMatrix src tgt α N π k * (noiseMatrix src tgt α N π k)ᵀ) ∈
      symmZeroColSum ι := by
    rw [noiseMatrix_mul_transpose src tgt α N π k
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (hα k).le) (hπ (src k)).le)]
    exact neg_noise_mem src tgt k _
  obtain ⟨hint, heq⟩ := lyapunov_solution_eq_neg_integral hL hker hLπ hπ0 (fun a => (hπ a).le)
    hV hLV hF hCk hCkeq i j
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply] at hint heq
  refine ⟨by simpa using hint.neg, ?_⟩
  rw [heq, MeasureTheory.integral_neg, neg_neg]

end Domains.Biology.Neuroscience.EdgeCovarianceDecomposition
