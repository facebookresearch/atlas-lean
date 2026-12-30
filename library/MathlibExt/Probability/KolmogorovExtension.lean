/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Polish
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

@[expose] public section

section
open MeasureTheory

namespace MathlibExt.Probability.KolmogorovExtensionWanted

/-!
# Daniell–Kolmogorov extension theorem

Extending a projective family of Borel probability measures on
Polish factors to a measure on the arbitrary product.
-/

/--
**Kolmogorov extension theorem.** Let $(\alpha_i)_{i \in \iota}$ be a family of Polish spaces, each
with its Borel σ-algebra, indexed by an arbitrary type $\iota$. For each finite set
$J \subseteq \iota$ let $P_J$ be a probability measure on $\prod_{j \in J} \alpha_j$, and suppose
the family is projective: whenever $J \subseteq I$ are finite, the image of $P_I$ under the
restriction map $\prod_{i \in I} \alpha_i \to \prod_{j \in J} \alpha_j$ is $P_J$. Then there is a
measure $\mu$ on $\prod_{i \in \iota} \alpha_i$ whose image under the restriction map to
$\prod_{j \in J} \alpha_j$ is $P_J$ for every finite $J \subseteq \iota$.

Proves `Wanted` entry `kolmogorov_extension`.

Source: A. N. Kolmogorov, Grundbegriffe der
Wahrscheinlichkeitsrechnung, 1933; P. J. Daniell 1918 precursor; textbook in Kallenberg,
Foundations of Modern Probability, 3rd ed. (Kolmogorov extension) and Tao, Introduction to Measure
Theory Lean Polish Borel projective-limit version; full general version handles standard Borel
factors.
-/
theorem kolmogorov_extension
    {ι : Type*} {α : ι → Type*}
    [∀ i, TopologicalSpace (α i)] [∀ i, PolishSpace (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, BorelSpace (α i)]
    (P : ∀ J : Finset ι, Measure (∀ j : J, α j))
    [∀ J, IsProbabilityMeasure (P J)]
    (hP : IsProjectiveMeasureFamily P) :
    ∃ μ : Measure (∀ i, α i), IsProjectiveLimit μ P :=
  ⟨projectiveLimit P hP, isProjectiveLimit_projectiveLimit hP⟩

end MathlibExt.Probability.KolmogorovExtensionWanted
end
