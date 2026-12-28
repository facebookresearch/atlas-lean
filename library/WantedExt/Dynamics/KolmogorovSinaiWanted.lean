/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
public import MathlibExt.Dynamics.Ergodic.BernoulliNonisomorphism
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.NumberTheory.Real.Irrational
public import MathlibExt.Dynamics.KolmogorovSinaiKsEntropyAddCircleRotationEqZero

/-!
# Kolmogorov–Sinai entropy of Bernoulli shifts and the generator theorem: wanted results

The central theorems of Sinai's entropy theory, stated with the definitions of
`MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy`:

* `ksEntropy_eq_entropyRel_of_isGenerator`: Sinai's generator theorem (Sinai, Scholarpedia
  *Kolmogorov–Sinai entropy*, Theorem 1; Sarig, Theorem 4.4).
* `ksEntropy_eq_entropyRel_of_isStrongGenerator`: its noninvertible form for strong generators
  (Sarig, Theorem 4.4).
* `ksEntropy_bernoulliShift`: the entropy of the Bernoulli shift with probability vector `p` is
  `-∑ pᵢ log pᵢ` (Sarig, Proposition 4.6).
* `ksEntropy_addCircle_rotation_eq_zero`: circle rotations have entropy zero (Sarig,
  Proposition 4.7, for irrational rotations; the irrationality hypothesis is dropped because the
  proof does not use it); this theorem is now proved in
  `MathlibExt.Dynamics.KolmogorovSinaiKsEntropyAddCircleRotationEqZero`.
* `ornstein_isomorphism`: Bernoulli schemes with equal entropy are isomorphic modulo null sets
  (Ornstein).

The Bernoulli scheme on a finite alphabet `S` with probability vector `p` is the one-sided left
shift `MathlibExt.Dynamics.Ergodic.BernoulliShift.shift` on `ℕ → S` with the product measure
`Measure.infinitePi (fun _ ↦ p)` (Sarig, §1.5.3).
-/

@[expose] public section

namespace MathlibExt.Dynamics.KolmogorovSinaiWanted

open MeasureTheory
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy MathlibExt.Dynamics.Ergodic.BernoulliShift
open scoped ENNReal

/-- **Entropy of a Bernoulli shift.** The Bernoulli scheme on a finite alphabet `S` with
probability vector `p` has Kolmogorov–Sinai entropy `-∑_{s ∈ S} p(s) log p(s)`
(O. Sarig, *Lecture Notes on Ergodic Theory*, Proposition 4.6, where `log = log₂`; with the
natural logarithm of `partitionEntropy` both sides are rescaled by the same factor). The
computation goes through the generator theorem applied to the partition into 1-cylinders. -/
theorem_wanted ksEntropy_bernoulliShift {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (p : Measure S) [IsProbabilityMeasure p] :
    ksEntropy (Measure.infinitePi fun _ : ℕ => p) (shift : (ℕ → S) → ℕ → S) =
      ENNReal.ofReal (∑ s, Real.negMulLog (p {s}).toReal)

/-- **Ornstein's isomorphism theorem.** Two invertible Bernoulli schemes with the same
Kolmogorov–Sinai entropy are measure-theoretically isomorphic modulo null sets: if the two-sided
shifts on `ℤ → S` and `ℤ → S'` with product measures `p^ℤ` and `q^ℤ` have equal entropy, they
are `IsIsomorphicMod0` (isomorphism as in O. Sarig, *Lecture Notes on Ergodic Theory*,
Definition 1.3). With `ksEntropy_eq_of_isIsomorphicMod0`, entropy is a complete invariant of
Bernoulli schemes ("Two Bernoulli schemes are measure theoretically isomorphic iff their metric
entropies are equal", Sarig, introduction to Chapter 4 and its closing notes; D. Ornstein, 1970).
The isomorphism cannot in general be an everywhere conjugacy: the uniform scheme on 4 letters and
`(1/2, 1/8, 1/8, 1/8, 1/8)` have equal entropy but different numbers of fixed points. The schemes
are two-sided: for one-sided shifts equal entropy does not suffice. -/
theorem_wanted ornstein_isomorphism {S S' : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Fintype S'] [MeasurableSpace S'] [MeasurableSingletonClass S']
    (p : Measure S) [IsProbabilityMeasure p] (q : Measure S') [IsProbabilityMeasure q]
    (h : ksEntropy (Measure.infinitePi fun _ : ℤ => p) (twoSidedShift : (ℤ → S) → ℤ → S) =
      ksEntropy (Measure.infinitePi fun _ : ℤ => q) (twoSidedShift : (ℤ → S') → ℤ → S')) :
    IsIsomorphicMod0 (Measure.infinitePi fun _ : ℤ => p) (twoSidedShift : (ℤ → S) → ℤ → S)
      (Measure.infinitePi fun _ : ℤ => q) (twoSidedShift : (ℤ → S') → ℤ → S')

end MathlibExt.Dynamics.KolmogorovSinaiWanted
