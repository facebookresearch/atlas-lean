/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/EntropyPhotonNumber.lean` (OpenAI, `openai/math` at `3344da59`):
The source file and the applicable license files name no copyright holder.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (no individual authors are named in the source).
Adapted portion: `NumberIndex`, `Fock`, `numberKet`, `entry`, `State`, `State.FiniteEnergy`,
`State.entropy`, `oneModeCoefficient`, `coefficient`, `outputBlock`, and `IsBeamSplitterOutput`.
-/

module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic

/-!
# Bosonic Fock states and the passive beam splitter

The number basis of the full `n`-mode space is indexed by `Fin n → ℕ`. A state is a bounded
positive operator whose real number-basis diagonal has sum one. Finite energy asks for summability
of a weighted version of that diagonal. Entropy is the totalized real diagonal sum of the
continuous functional calculus of the state with `z ↦ -Re z * log (Re z)`, extended by zero at zero.

For two independent input states, `IsBeamSplitterOutput` uses a genuinely convergent sum for
**every** retained matrix entry. Each term traces one discarded number sector, with two independent
finite sums over the input splits that conserve photon number in each mode. The amplitude comes
from the same signed beam-splitter substitution in each paired mode. The definitions allow every
real `η`, as in the source (`η ∈ [0,1]` is the physical range), and also allow zero modes.

## References

* OpenAI, [`EntropyPhotonNumber.lean`, lines 12–42 and 51–95][comparator-model].
  This module formalizes the definitions, not the entropy photon-number inequality.
* [S. Guha, B. I. Erkmen and J. H. Shapiro, *The Entropy Photon-Number Inequality and its
  Consequences* (arXiv:0710.5666v2, Section II.B, eqs. (10) and (12), note 8)][guha2007entropy],
  for the physical setting: the modes, their density operators and von Neumann entropies, the
  number states and the lossless beam splitter.
* [S. Guha, B. I. Erkmen and J. H. Shapiro, *The Entropy Photon-Number Inequality and its
  consequences* (2008 Information Theory and Applications Workshop, pp. 128–130) (not read;
  unverified)][guha2008entropy].

[comparator-model]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EntropyPhotonNumber.lean#L12-L95
-/

@[expose] public section

noncomputable section

open scoped BigOperators lp

namespace InformationTheory.BeamSplitterFock

/-- **Occupation indices.** Each of the `n` modes has an arbitrary natural occupation number.
For zero modes the index type consists of the unique empty occupation. -/
abbrev NumberIndex (n : ℕ) := Fin n → ℕ

/-- **Bosonic Fock space.** The full, untruncated Hilbert space `ℓ²(ℕⁿ; ℂ)` in number coordinates.
-/
abbrev Fock (n : ℕ) := ℓ²(NumberIndex n, ℂ)

/-- **Number ket.** The vector with coordinate `1` at `k` and `0` at every other occupation.

Source:
- [S. Guha, B. I. Erkmen and J. H. Shapiro, *The Entropy Photon-Number Inequality and its
  Consequences* (arXiv:0710.5666v2, Section II.B, after eq. (10))][guha2007entropy], for the
  $i$-photon state $|i\rangle$ of one mode, with $\hat N|i\rangle = i|i\rangle$ for the photon
  number operator $\hat N = \hat a^\dagger \hat a$. The multimode ket and its coordinates are this
  definition's convention.
- [S. Guha, B. I. Erkmen and J. H. Shapiro, *The Entropy Photon-Number Inequality and its
  consequences* (2008 Information Theory and Applications Workshop, pp. 128–130) (not read;
  unverified)][guha2008entropy]. -/
def numberKet {n : ℕ} (k : NumberIndex n) : Fock n := lp.single 2 k 1

/-- **Number-basis entry.** For a bounded complex-linear operator $T$ on the `n`-mode Fock space
`ℓ²(ℕⁿ; ℂ)` and occupations $k, l \in \mathbb N^n$, the row-$k$, column-$l$ entry of $T$ is
$T[k,l] = \langle k | T l \rangle$, the inner product of the number ket $|k\rangle$ with the image
$T|l\rangle$ of the number ket $|l\rangle$, conjugate-linear in the first vector and linear in the
second. -/
def entry {n : ℕ} (T : Fock n →L[ℂ] Fock n) (k l : NumberIndex n) : ℂ :=
  inner ℂ (numberKet k) (T (numberKet l))

/-- **Bosonic state.** A bounded positive operator on the full `n`-mode Fock space whose real
number-basis diagonal has sum `1`; `HasSum` requires summability as well as normalization.

Source:
- [S. Guha, B. I. Erkmen and J. H. Shapiro, *The Entropy Photon-Number Inequality and its
  Consequences* (arXiv:0710.5666v2, Section II.B, note 8)][guha2007entropy], for the density
  operator of a collection of modes, which is Hermitian with eigenvalues forming a probability
  distribution. The bounded positive operator with number-basis diagonal sum `1` is this
  definition's convention.
- [S. Guha, B. I. Erkmen and J. H. Shapiro, *The Entropy Photon-Number Inequality and its
  consequences* (2008 Information Theory and Applications Workshop, pp. 128–130) (not read;
  unverified)][guha2008entropy]. -/
structure State (n : ℕ) where
  /-- **State operator.** The bounded operator on the number-basis Hilbert space. -/
  op : Fock n →L[ℂ] Fock n
  /-- **Positivity.** The operator is positive in the Hilbert-space sense. -/
  positive : op.IsPositive
  /-- **Trace normalization.** The real number-basis diagonal genuinely sums to `1`. -/
  hasSum_diagonal : HasSum (fun k => (entry op k k).re) 1

/-- **Finite energy.** The real diagonal, weighted at `k` by the total occupation `∑ j, k j`, is
summable. With zero modes all the weights are zero.

Source:
- [S. Guha, B. I. Erkmen and J. H. Shapiro, *The Entropy Photon-Number Inequality and its
  Consequences* (arXiv:0710.5666v2, Section II.B, after eq. (10))][guha2007entropy], for the photon
  number operator $\hat N = \hat a^\dagger \hat a$ and the average photon number
  $N = \langle \hat a^\dagger \hat a\rangle$ of one mode. The source states no finite-energy
  condition; the summability condition is this definition's own.
- [S. Guha, B. I. Erkmen and J. H. Shapiro, *The Entropy Photon-Number Inequality and its
  consequences* (2008 Information Theory and Applications Workshop, pp. 128–130) (not read;
  unverified)][guha2008entropy]. -/
def State.FiniteEnergy {n : ℕ} (ρ : State n) : Prop :=
  Summable (fun k => (∑ j, (k j : ℝ)) * (entry ρ.op k k).re)

/-- **Spectral entropy.** For a state $\rho$ on the `n`-mode Fock space, with operator `ρ.op`,
apply the complex continuous functional calculus to `ρ.op` with the function
$f(z) = -\operatorname{Re} z \cdot \log(\operatorname{Re} z)$, viewed in `ℂ`, using the natural
logarithm and $0 \log 0 = 0$. The entropy is
$S(\rho) = \sum_{k \in \mathbb N^n} \operatorname{Re} f(\rho)[k,k]$, the sum over all occupations of
the real parts of the number-basis diagonal entries of the resulting operator $f(\rho)$, taken as
a totalized real sum (`0` if this diagonal is not summable). No finite-energy or summability
hypothesis is imposed.

Source:
- [S. Guha, B. I. Erkmen and J. H. Shapiro, *The Entropy Photon-Number Inequality and its
  Consequences* (arXiv:0710.5666v2, Section II.B, note 8)][guha2007entropy], for the von Neumann
  entropy $S(\hat\rho) = -\mathrm{tr}[\hat\rho \ln \hat\rho]$, the Shannon entropy of the
  eigenvalues of $\hat\rho$. The functional-calculus form and the totalized diagonal sum are this
  definition's convention.
- [S. Guha, B. I. Erkmen and J. H. Shapiro, *The Entropy Photon-Number Inequality and its
  consequences* (2008 Information Theory and Applications Workshop, pp. 128–130) (not read;
  unverified)][guha2008entropy]. -/
def State.entropy {n : ℕ} (ρ : State n) : ℝ :=
  ∑' k, (entry (cfc (fun z : ℂ => (Real.negMulLog z.re : ℂ)) ρ.op) k k).re

/-- **One-mode beam-splitter amplitude.** For input `(a,b)` and output `(k,e)`, this is the
coefficient of `c^k d^e` in `(√η c - √(1-η) d)^a (√(1-η) c + √η d)^b`, multiplied by
`√(k! e! / (a! b!))`. It is `0` unless `k + e = a + b`. The physical range is `0 ≤ η ≤ 1`;
for any other real `η` the same formula uses the real square root, which is zero on negative inputs.

Source:
- [S. Guha, B. I. Erkmen and J. H. Shapiro, *The Entropy Photon-Number Inequality and its
  Consequences* (arXiv:0710.5666v2, Section II.B, eq. (12))][guha2007entropy], for the output mode
  $\hat c = \sqrt\eta\,\hat a + \sqrt{1-\eta}\,\hat b$, $0 \le \eta \le 1$, of a lossless beam
  splitter with transmissivity $\eta$ and reflectivity $1-\eta$. The second output variable $d$ and
  the number-basis amplitude are this definition's convention.
- [S. Guha, B. I. Erkmen and J. H. Shapiro, *The Entropy Photon-Number Inequality and its
  consequences* (2008 Information Theory and Applications Workshop, pp. 128–130) (not read;
  unverified)][guha2008entropy]. -/
def oneModeCoefficient (η : ℝ) (k e a b : ℕ) : ℝ :=
  if k + e = a + b then
    let t := Real.sqrt η
    let r := Real.sqrt (1 - η)
    Real.sqrt (((k.factorial : ℝ) * e.factorial) / ((a.factorial : ℝ) * b.factorial)) *
      ∑ pq ∈ (Finset.antidiagonal k).filter (fun pq => pq.1 ≤ a ∧ pq.2 ≤ b),
        ((a.choose pq.1 : ℝ) * t ^ pq.1 * (-r) ^ (a - pq.1)) *
          ((b.choose pq.2 : ℝ) * r ^ pq.2 * t ^ (b - pq.2))
  else 0

/-- **Multimode beam-splitter amplitude.** For a real $\eta$ and occupations
$k, e, a, b \in \mathbb N^n$ (retained output $k$, discarded output $e$, first input $a$ and second
input $b$), the amplitude is
$\kappa_\eta(k, e; a, b) = \prod_{j} \kappa_\eta(k_j, e_j; a_j, b_j)$, the product over the `n`
modes of the one-mode amplitudes `oneModeCoefficient η (k j) (e j) (a j) (b j)`, with the same
$\eta$ in each mode. For zero modes the empty product is `1`.

Source:
- [S. Guha, B. I. Erkmen and J. H. Shapiro, *The Entropy Photon-Number Inequality and its
  Consequences* (arXiv:0710.5666v2, Section II.B, eq. (12))][guha2007entropy], for the mixing of
  each pair of modes $\hat a_i$, $\hat b_i$ into $\hat c_i$ with the same $\eta$ for every $i$.
- [S. Guha, B. I. Erkmen and J. H. Shapiro, *The Entropy Photon-Number Inequality and its
  consequences* (2008 Information Theory and Applications Workshop, pp. 128–130) (not read;
  unverified)][guha2008entropy]. -/
def coefficient {n : ℕ} (η : ℝ) (k e a b : NumberIndex n) : ℝ :=
  ∏ j, oneModeCoefficient η (k j) (e j) (a j) (b j)

/-- **Discarded-number block.** Let $\eta$ be real, let $A$ and $B$ be states on the `n`-mode Fock
space (the first and second input ports), let $k$ and $l$ be retained output occupations (a row
and a column) and let $e$ be a discarded occupation, all in $\mathbb N^n$. The block is

$$
\beta(k,l,e) = \sum_{a \le k+e} \sum_{a' \le l+e}
\kappa_\eta(k, e; a, k+e-a)\, A[a,a']\, B[k+e-a,\, l+e-a']\, \kappa_\eta(l, e; a', l+e-a'),
$$

where $a$ and $a'$ run over the first-input occupations bounded coordinatewise by $k + e$ and
$l + e$, the second-input occupations $k + e - a$ and $l + e - a'$ are the coordinatewise
complements, $\kappa_\eta$ is the multimode amplitude `coefficient η` (its arguments: retained
output, discarded output, first input, second input), cast from `ℝ` to `ℂ`, and $A[\cdot,\cdot]$ and
$B[\cdot,\cdot]$ are the number-basis entries of the operators of $A$ and $B$. Both sums are finite;
for zero modes each has the single empty term. -/
def outputBlock {n : ℕ} (η : ℝ) (A B : State n) (k l e : NumberIndex n) : ℂ :=
  ∑ a : (∀ j, Fin (k j + e j + 1)), ∑ b : (∀ j, Fin (l j + e j + 1)),
    let ak : NumberIndex n := fun j => a j
    let al : NumberIndex n := fun j => b j
    let bk := k + e - ak
    let bl := l + e - al
    (coefficient η k e ak bk : ℂ) * entry A.op ak al * entry B.op bk bl *
      (coefficient η l e al bl : ℂ)

/-- **Passive beam-splitter output condition.** For states `A`, `B` on independent input ports,
`C` is an output at transmissivity `η` if for every retained number-basis row `k` and column `l`
the series over every discarded occupation `e` of `outputBlock η A B k l e` has sum `C[k,l]`.
The two real amplitudes in each block multiply the complex product-input entry; there are no
restrictions on correlations between modes within a port. This condition requires `HasSum`, not
merely equality to a totalized sum. It imposes no energy condition, accepts `n = 0`, and accepts
all real `η` (physical mixing uses `η ∈ [0,1]`).

Source: OpenAI, [`EntropyPhotonNumber.lean`, lines 51–95][comparator-output].

Physical setting:
- [S. Guha, B. I. Erkmen and J. H. Shapiro, *The Entropy Photon-Number Inequality and its
  Consequences* (arXiv:0710.5666v2, Section II.B, eq. (12))][guha2007entropy], for the product input
  state $\hat\rho_{a} \otimes \hat\rho_{b}$ and the density operator $\hat\rho_{c}$ of the output
  modes $\hat c$. The entrywise series over the discarded occupations is this definition's
  convention.
- [S. Guha, B. I. Erkmen and J. H. Shapiro, *The Entropy Photon-Number Inequality and its
  consequences* (2008 Information Theory and Applications Workshop, pp. 128–130) (not read;
  unverified)][guha2008entropy].

[comparator-output]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EntropyPhotonNumber.lean#L51-L95
-/
def IsBeamSplitterOutput {n : ℕ} (η : ℝ) (A B C : State n) : Prop :=
  ∀ k l, HasSum (outputBlock η A B k l) (entry C.op k l)

/-- **Number ket orthogonality.** Distinct occupations give orthogonal kets, and each ket has
inner product `1` with itself. -/
lemma inner_numberKet {n : ℕ} (k l : NumberIndex n) :
    inner ℂ (numberKet k) (numberKet l) = if k = l then 1 else 0 := by
  rw [numberKet, lp.inner_single_left, numberKet, lp.single_apply, Pi.single_apply]
  split <;> simp

/-- **Number ket normalization.** Every number ket is a unit vector. -/
lemma norm_numberKet {n : ℕ} (k : NumberIndex n) : ‖numberKet k‖ = 1 := by
  rw [numberKet, lp.norm_single (by norm_num)]
  simp

/- Unpack the number-basis matrix entry as an inner product. -/
lemma entry_eq_inner {n : ℕ} (T : Fock n →L[ℂ] Fock n) (k l : NumberIndex n) :
    entry T k l = inner ℂ (numberKet k) (T (numberKet l)) := rfl

/- Unpack finite energy as summability of the number-weighted diagonal. -/
lemma State.finiteEnergy_iff {n : ℕ} (ρ : State n) :
    ρ.FiniteEnergy ↔ Summable (fun k => (∑ j, (k j : ℝ)) * (entry ρ.op k k).re) := Iff.rfl

/- Unpack spectral entropy as a totalized sum. -/
lemma State.entropy_eq_tsum {n : ℕ} (ρ : State n) :
    ρ.entropy = ∑' k, (entry (cfc (fun z : ℂ => (Real.negMulLog z.re : ℂ)) ρ.op) k k).re := rfl

/-- **Vanishing off the number-conserving sector.** The one-mode amplitude is zero if the total
input number `a + b` differs from the total output number `k + e`. -/
lemma oneModeCoefficient_of_add_ne (η : ℝ) {k e a b : ℕ} (h : k + e ≠ a + b) :
    oneModeCoefficient η k e a b = 0 := by
  simp [oneModeCoefficient, h]

/-- **Amplitude in a number-conserving sector.** When `k + e = a + b`, sum the normalized
binomial terms over splits `p + q = k` with `p ≤ a` and `q ≤ b`, using the minus sign for the
photons from port A going to the discarded port. -/
lemma oneModeCoefficient_of_add_eq (η : ℝ) {k e a b : ℕ} (h : k + e = a + b) :
    oneModeCoefficient η k e a b =
      let t := Real.sqrt η
      let r := Real.sqrt (1 - η)
      Real.sqrt (((k.factorial : ℝ) * e.factorial) / ((a.factorial : ℝ) * b.factorial)) *
        ∑ pq ∈ (Finset.antidiagonal k).filter (fun pq => pq.1 ≤ a ∧ pq.2 ≤ b),
          ((a.choose pq.1 : ℝ) * t ^ pq.1 * (-r) ^ (a - pq.1)) *
            ((b.choose pq.2 : ℝ) * r ^ pq.2 * t ^ (b - pq.2)) := by
  simp [oneModeCoefficient, h]

/- Unpack the amplitude as a product over modes. -/
lemma coefficient_eq_prod {n : ℕ} (η : ℝ) (k e a b : NumberIndex n) :
    coefficient η k e a b = ∏ j, oneModeCoefficient η (k j) (e j) (a j) (b j) := rfl

/- Unpack the two finite split sums at one discarded occupation. -/
lemma outputBlock_eq_sum {n : ℕ} (η : ℝ) (A B : State n) (k l e : NumberIndex n) :
    outputBlock η A B k l e =
      ∑ a : (∀ j, Fin (k j + e j + 1)), ∑ b : (∀ j, Fin (l j + e j + 1)),
        let ak : NumberIndex n := fun j => a j
        let al : NumberIndex n := fun j => b j
        let bk := k + e - ak
        let bl := l + e - al
        (coefficient η k e ak bk : ℂ) * entry A.op ak al * entry B.op bk bl *
          (coefficient η l e al bl : ℂ) := rfl

/- Introduce or eliminate the entrywise HasSum condition. -/
lemma isBeamSplitterOutput_iff {n : ℕ} (η : ℝ) (A B C : State n) :
    IsBeamSplitterOutput η A B C ↔
      ∀ k l, HasSum (outputBlock η A B k l) (entry C.op k l) := Iff.rfl

end InformationTheory.BeamSplitterFock
