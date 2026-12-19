/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Sketching.MinHash
public import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Locality-sensitive hash families

A probability measure on seeds for hashes into a finite type is locality-sensitive when all
collision events are measurable, and their probabilities have a lower bound on pairs at
distance at most `d₁` and an upper bound on pairs at distance at least `d₂`, with `d₁ < d₂`.
Both thresholds are inclusive; the definition imposes no probability bound between them.
The seed law need not be discrete and the input type need not be finite. The distance is a
supplied real-valued function, without metric axioms.

On the nonempty subsets of a finite linearly ordered universe, the hash obtained from a
uniform permutation is sensitive for Jaccard distance with bounds `1 - d₁` and `1 - d₂`
for any real cutoffs `d₁ < d₂` (in particular the usual unit-interval case `0 ≤ d₁ < d₂ ≤ 1`).
This follows from the existing MinHash collision law.

## References

* Jure Leskovec, Anand Rajaraman and Jeffrey D. Ullman, *Mining of Massive Datasets*,
  2nd ed., Cambridge University Press, 2014, §§3.6.1–3.6.2.
* Piotr Indyk and Rajeev Motwani, *Approximate Nearest Neighbors: Towards Removing the Curse of
  Dimensionality*, Proceedings of the 30th Annual ACM Symposium on Theory of Computing, 1998,
  604–613, §4.2, Definition 7, an original source for locality-sensitive hashing.
* The MinHash example uses `Cslib.Bioinformatics.Sketching.MinHash.uniformOn_minHash_collision`.
-/

public section

namespace Cslib.Algorithms.Lean.LocalitySensitiveHashing

open Finset MeasureTheory ProbabilityTheory
open Cslib.Bioinformatics.Sketching.MinHash (minHash uniformOn_minHash_collision)

variable {Ω X Y : Type*}

/-- **Locality-sensitive hash family.** Let `d` be a real-valued distance function on `X`,
`μ` a probability measure on a measurable seed space `Ω`, and `h : Ω → X → Y` a family of
hashes into a finite type `Y`. Sensitivity requires `d₁ < d₂` and the measurability of every
collision event `{ω | h ω x = h ω y}`. Its `μ`-probability, read as a real number, must be
at least `p₁` if `d x y ≤ d₁` and at most `p₂` if `d₂ ≤ d x y`. No bound is required in the
open gap. No metric axioms, discreteness of the seed law, or other parameter restrictions
are imposed. If `X` is empty only `d₁ < d₂` remains.
This is the hash-collision case of Leskovec, Rajaraman and Ullman, §3.6.1. -/
def IsLocalitySensitive [MeasurableSpace Ω] [Finite Y]
    (d : X → X → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Ω → X → Y)
    (d₁ d₂ p₁ p₂ : ℝ) : Prop :=
  d₁ < d₂ ∧ ∀ x y,
    let s := {ω | h ω x = h ω y}
    MeasurableSet s ∧ (d x y ≤ d₁ → p₁ ≤ (μ s).toReal) ∧ (d₂ ≤ d x y → (μ s).toReal ≤ p₂)

/-- **Separate criteria for locality sensitivity.** For a probability measure `μ` on a
measurable seed space and hashes `h` into a finite type, with real-valued distance `d`,
sensitivity is equivalent to the strict order of the cutoffs, measurability of all
collision events, and the two real-valued probability bounds tested separately on near
and far pairs, including the cutoff distances. -/
theorem isLocalitySensitive_iff [MeasurableSpace Ω] [Finite Y]
    (d : X → X → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Ω → X → Y)
    (d₁ d₂ p₁ p₂ : ℝ) :
    IsLocalitySensitive d μ h d₁ d₂ p₁ p₂ ↔ d₁ < d₂ ∧
      (∀ x y, MeasurableSet {ω | h ω x = h ω y}) ∧
      (∀ x y, d x y ≤ d₁ → p₁ ≤ (μ {ω | h ω x = h ω y}).toReal) ∧
      (∀ x y, d₂ ≤ d x y → (μ {ω | h ω x = h ω y}).toReal ≤ p₂) := by
  simp only [IsLocalitySensitive, forall_and]

private theorem collision_mass_eq_map_apply [DecidableEq Y] (H : PMF (X → Y)) (x y : X) :
    H.toOuterMeasure {h | h x = h y} = (H.map fun h => decide (h x = h y)) true := by
  rw [← (H.map fun h => decide (h x = h y)).toOuterMeasure_apply_singleton true,
    PMF.toOuterMeasure_map_apply]
  have he : (fun h : X → Y => decide (h x = h y)) ⁻¹' ({true} : Set Bool) =
      {h | h x = h y} := by ext h; simp
  rw [he]

/-- **Locality sensitivity for a probability mass function.** For a PMF `H` on hash
functions into a finite type with decidable equality, give the functions the discrete
measurable structure and use the sampled function itself as the hash. Every collision
event is then measurable. For the supplied real-valued distance, sensitivity is equivalent
to `d₁ < d₂` and the inclusive near and far bounds on the real mass at `true` in the
pushforward of `H` by the collision indicator. -/
theorem isLocalitySensitive_pmf_iff [Finite Y] [DecidableEq Y]
    (d : X → X → ℝ) (H : PMF (X → Y)) (d₁ d₂ p₁ p₂ : ℝ) :
    (letI : MeasurableSpace (X → Y) := ⊤
     IsLocalitySensitive d H.toMeasure id d₁ d₂ p₁ p₂) ↔ d₁ < d₂ ∧
      (∀ x y, d x y ≤ d₁ → p₁ ≤ ((H.map fun h => decide (h x = h y)) true).toReal) ∧
      (∀ x y, d₂ ≤ d x y → ((H.map fun h => decide (h x = h y)) true).toReal ≤ p₂) := by
  let _ : MeasurableSpace (X → Y) := ⊤
  let _ : MeasurableSingletonClass (X → Y) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  change IsLocalitySensitive d H.toMeasure id d₁ d₂ p₁ p₂ ↔ _
  have hc (x y : X) :
      H.toMeasure {h | h x = h y} = (H.map fun h => decide (h x = h y)) true := by
    rw [PMF.toMeasure_apply_eq_toOuterMeasure, collision_mass_eq_map_apply]
  simp only [isLocalitySensitive_iff, id_eq, MeasurableSpace.measurableSet_top, forall_true_iff,
    true_and, hc]

/-- **MinHash is locality-sensitive for Jaccard distance.** On the nonempty subsets of a
finite linearly ordered universe `U`, draw a permutation uniformly and hash each subset
by the minimum of its permuted image, represented in `WithTop U`. For Jaccard distance
`1 - |A ∩ B| / |A ∪ B|` and any real cutoffs `d₁ < d₂`, this law is
`(d₁, d₂, 1 - d₁, 1 - d₂)`-sensitive (for unit-interval cutoffs `0 ≤ d₁ < d₂ ≤ 1`, the
probability bounds `1 - d₁` and `1 - d₂` lie in `[0, 1]`; outside `[0, 1]` the corresponding
distance tests may be vacuous and the bounds need not lie in `[0, 1]`). The union is nonempty, so
the denominator is never zero. The permutation seed space has the discrete measurable structure;
no probability assumption on the input subsets is needed.
This is the example in Leskovec, Rajaraman and Ullman, §3.6.2; the arbitrary real cutoff version
follows directly here from the uniform-permutation MinHash collision law. -/
theorem isLocalitySensitive_minHash {U : Type*} [Finite U] [LinearOrder U] {d₁ d₂ : ℝ}
    (h₁₂ : d₁ < d₂) :
    letI : MeasurableSpace (Equiv.Perm U) := ⊤
    IsLocalitySensitive (X := {A : Finset U // A.Nonempty})
      (fun A B => 1 - ((A.val ∩ B.val).card : ℝ) / (A.val ∪ B.val).card)
      (uniformOn (Set.univ : Set (Equiv.Perm U))) (fun π A => minHash π A.val)
      d₁ d₂ (1 - d₁) (1 - d₂) := by
  let _ : MeasurableSpace (Equiv.Perm U) := ⊤
  let _ : MeasurableSingletonClass (Equiv.Perm U) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  refine ⟨h₁₂, fun A B => ⟨MeasurableSpace.measurableSet_top, ?_⟩⟩
  dsimp only
  rw [uniformOn_minHash_collision A.val B.val (A.property.mono subset_union_left)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
  exact ⟨fun h => by linarith only [h], fun h => by linarith only [h]⟩

end Cslib.Algorithms.Lean.LocalitySensitiveHashing
