/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.HaplotypeAssemblyFixedCoverage
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.RingTheory.Ideal.Span

@[expose] public section

namespace WantedExt.Biology.HaplotypeAssemblyConvolutionalCoverageWanted

open MeasureTheory ProbabilityTheory Filter Finset
open Domains.Biology.ComputationalBiology.HaplotypeAssemblyCoverage

/-- The separation-`j` generator `1 + z + ⋯ + z^(j - 1)` over the binary field. -/
noncomputable def insertGenerator (j : ℕ) : Polynomial (ZMod 2) :=
  ∑ k ∈ Finset.range j, Polynomial.X ^ k

/-- Stream `j` of the rate-`1/w` encoder: the finite binary input `u` times
`insertGenerator (j.val + 1)`, with all its output coefficients, including the termination
tail. -/
noncomputable def encode (w : ℕ) (u : Polynomial (ZMod 2)) (j : Fin w) : Polynomial (ZMod 2) :=
  u * insertGenerator (j.val + 1)

/-- The Hamming weight of a finite binary polynomial. -/
def hammingWeight (u : Polynomial (ZMod 2)) : ℕ := u.support.card

/-- The free distance of the encoder, over nonzero finite inputs. -/
noncomputable def freeDistance (w : ℕ) : ℕ :=
  sInf {d | ∃ u : Polynomial (ZMod 2), u ≠ 0 ∧ d = ∑ j : Fin w, hammingWeight (encode w u j)}

/-- Nonnegative stream probabilities summing to one; stream `j` has separation `j.val + 1`. -/
def IsInsertDistribution {w : ℕ} (q : Fin w → ℝ) : Prop :=
  (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1

/-- Uniform separation on `1, …, w`. -/
noncomputable def uniformWeights (w : ℕ) : Fin w → ℝ := fun _ => (w : ℝ)⁻¹

/-- Probability-weighted output Hamming weight. -/
noncomputable def averagedWeight {w : ℕ} (q : Fin w → ℝ) (u : Polynomial (ZMod 2)) : ℝ :=
  ∑ j, q j * (hammingWeight (encode w u j) : ℝ)

/-- The averaged free distance: the infimum of `averagedWeight q u` over nonzero finite
inputs `u`. -/
noncomputable def averagedFreeDistance {w : ℕ} (q : Fin w → ℝ) : ℝ :=
  sInf {d | ∃ u : Polynomial (ZMod 2), u ≠ 0 ∧ d = averagedWeight q u}

/-- Expected separation. -/
noncomputable def expectedInsert {w : ℕ} (q : Fin w → ℝ) : ℝ :=
  ∑ j, q j * (j.val + 1 : ℕ)

/-- The supported generators have gcd `1`: over the binary polynomial ring this is
exactly the condition that they generate the unit ideal. -/
def NonCatastrophic {w : ℕ} (q : Fin w → ℝ) : Prop :=
  Ideal.span {g | ∃ j : Fin w, 0 < q j ∧ g = insertGenerator (j.val + 1)} = ⊤

/-- Largest separation having positive probability, ignoring zero-probability streams. -/
noncomputable def insertWidth {w : ℕ} (q : Fin w → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun j => 0 < q j).sup fun j => j.val + 1

/-- Parity reported by an error-free mate pair. All supported separations have valid
endpoints when the start lies among the first `n - insertWidth q` positions. The value
at an invalid endpoint is immaterial because that stream has zero probability. -/
def mateParity {w n : ℕ} (q : Fin w → ℝ) (S : Fin n → Bool)
    (i : Fin (n - insertWidth q)) (j : Fin w) : Bool :=
  if h : i.val + j.val + 1 < n then
    xor (S ⟨i.val, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_succ_lt h)⟩)
      (S ⟨i.val + j.val + 1, h⟩)
  else false

/-- Counts of reported parities, indexed by start, separation and reported bit. -/
abbrev InsertObservation {w : ℕ} (q : Fin w → ℝ) (n : ℕ) : Type :=
  Fin (n - insertWidth q) → Fin w → Bool → ℕ

/-- Independent Poisson counts of BSC parity reports: the count at start `i`, stream `j` and
reported bit `b` has mean `c n log n / (n - insertWidth q)` times `q j` times `1 - theta p`
when `b = mateParity q S i j` and `theta p` otherwise, clipped at `0`.
The start is uniform among the common valid positions and independent of separation,
whose law is `q`. The BSC crossover is the prerequisite's `theta p = 2 p (1 - p)`.
This common-start boundary convention keeps both endpoints on the chromosome. -/
noncomputable def insertObsLaw {w : ℕ} (q : Fin w → ℝ) (p c : ℝ) (n : ℕ)
    (S : Fin n → Bool) : Measure (InsertObservation q n) := by
  classical
  exact Measure.pi fun i => Measure.pi fun j => Measure.pi fun b =>
    poissonMeasure (Real.toNNReal
      (c * (n : ℝ) * Real.log n / ((n - insertWidth q : ℕ) : ℝ) * q j *
        (if b = mateParity q S i j then 1 - theta p else theta p)))

/-- Some single assembler reconstructs every haplotype on `n` SNPs up to swapping homologues
with probability at least `1 - ε` under `insertObsLaw q p c n`. -/
def InsertSuffices {w : ℕ} (q : Fin w → ℝ) (p c : ℝ) (n : ℕ) (ε : ℝ) : Prop :=
  ∃ est : InsertObservation q n → Fin n → Bool, ∀ S : Fin n → Bool,
    1 - ε ≤ (insertObsLaw q p c n S).real {ω | parity (est ω) = parity S}

/-- Optimal coverage `c` for the separation law `q` and allele-error probability `p`: for every
`0 < ε < 1`, for all large `n`, coverage `c - ε` does not suffice and coverage `c + ε`
suffices (`InsertSuffices`, success probability at least `1 - ε`). -/
def IsOptimalInsertCoverage {w : ℕ} (q : Fin w → ℝ) (p c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    (∀ᶠ n in atTop, ¬ InsertSuffices q p (c - ε) n ε) ∧
      ∀ᶠ n in atTop, InsertSuffices q p (c + ε) n ε

/-- `1 - exp (-D(1/2 ‖ theta p))`, with the extended-divergence convention at `theta p = 0`. -/
noncomputable def informationFactor (p : ℝ) : ℝ := by
  classical
  exact if theta p = 0 then 1 else 1 - Real.exp (-halfDivergence (theta p))

/-- **Optimal haplotype-assembly coverage via convolutional-code free distance.**
For a valid allele-error probability other than `1/2`, uniform separations `1, 2`
have threshold `(2/3) / (1 - exp (-D(theta)))`. For `w ≥ 3`, the encoder has free
distance `2w`, and uniform separations `1, …, w` have threshold
`w / (d_free (1 - exp (-D(theta)))) = (1/2) / (1 - exp (-D(theta)))`.
For any finite separation distribution with non-catastrophic supported generators,
the minimum averaged output weight is `min {E[W], 2}` and the coverage threshold is
its reciprocal times `1 / (1 - exp (-D(theta)))`. The minimum is attained.
The coverage lies between one half and one times `1 / informationFactor p`, the
adjacent-SNP threshold with the same endpoint convention, so the improvement is at
most a factor of two.

The probability restrictions and finite positive width make the sampling model valid.
The uninformative error rate `p = 1/2` is excluded; noiseless endpoints `p = 0, 1`
use `exp (-D(0)) = 0` through `informationFactor`. Finite inputs include their full
termination tails. Starts and separations are independent on the common valid-start
range; `insertWidth` uses the largest supported separation, allowing trailing zero weights.
The prerequisite supplies parity reconstruction and the error and divergence functions;
its unproved wanted statement is not assumed.

Source: G. M. Kamath, E. Şaşoğlu and D. Tse, *Optimal haplotype assembly from
high-throughput mate-pair reads*, arXiv:1502.01975 (2015),
https://doi.org/10.48550/arXiv.1502.01975, Section 4, Theorems 4.1, 4.3 and 4.5,
Lemmas 4.2 and 4.4, and Section 5. -/
theorem_wanted optimal_coverage_convolutional_code (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : p ≠ 1 / 2) :
    IsOptimalInsertCoverage (uniformWeights 2) p ((2 / 3) / informationFactor p) ∧
    (∀ (w : ℕ) (hw : 3 ≤ w),
      freeDistance w = 2 * w ∧
      IsOptimalInsertCoverage (uniformWeights w) p
        ((w : ℝ) / ((freeDistance w : ℝ) * informationFactor p)) ∧
      (w : ℝ) / ((freeDistance w : ℝ) * informationFactor p) =
        (1 / 2) / informationFactor p) ∧
    (∀ (w : ℕ) (q : Fin w → ℝ) (hw : 0 < w)
      (hq : IsInsertDistribution q) (hcode : NonCatastrophic q),
      IsLeast {d | ∃ u : Polynomial (ZMod 2), u ≠ 0 ∧ d = averagedWeight q u}
        (min (expectedInsert q) 2) ∧
      averagedFreeDistance q = min (expectedInsert q) 2 ∧
      IsOptimalInsertCoverage q p (1 / (averagedFreeDistance q * informationFactor p)) ∧
      1 / (averagedFreeDistance q * informationFactor p) =
        1 / (min (expectedInsert q) 2 * informationFactor p) ∧
      (1 / informationFactor p) / 2 ≤ 1 / (averagedFreeDistance q * informationFactor p) ∧
      1 / (averagedFreeDistance q * informationFactor p) ≤ 1 / informationFactor p)

end WantedExt.Biology.HaplotypeAssemblyConvolutionalCoverageWanted
