/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Group.WordMetric
public import MathlibExt.Topology.MetricSpace.QuasiIsometry

/-!
# Quasi-isometry type of a finitely generated group

A group is quasi-isometric to a pseudometric space when some finite generating family gives a
word metric quasi-isometric to that space. Using the word metric of a finite generating family
of a second finitely generated group gives the two-group notion. No choice of word metric is
installed globally.

## References

* Clara Löh, *Geometric Group Theory*, Universität Regensburg lecture notes, 29 July 2022,
  Definition 4.2.3, Proposition 4.2.5, and Definition 4.2.7 (pp. 93–94).
-/

@[expose] public section

namespace MathlibExt.GroupTheory

open Group (Generators)

/-- **Quasi-isometry of a finitely generated group to a space.** (Clara Löh, Definition 4.2.7,
p. 94.) `WordMetricQuasiIsometricTo G X` holds if some finite generating family of `G` makes
its word metric quasi-isometric to the given pseudometric on `X`. A family indexed by `Fin n`
enumerates its finite generating set. Repeated generators are allowed, and letters can be used
with either sign. The distance between `g` and `h` is the minimum signed word length of `g⁻¹ * h`
(equivalently the undirected Cayley graph distance). The empty family is allowed for the trivial
group. There is no global metric choice on `G`; a non-finitely generated group has no witness.
For a second finitely generated group `H`, take `X := H` with the word metric of any finite
generating family of `H`. The corresponding universal characterizations are independent of the
finite generating families on either side. -/
def WordMetricQuasiIsometricTo (G X : Type*) [Group G] [PseudoMetricSpace X] : Prop :=
  ∃ (n : ℕ) (P : Generators G (Fin n)),
    @Metric.QuasiIsometric G X P.normedGroup.toPseudoMetricSpace _

/-- **Finite generation from a word-metric quasi-isometry.** If a finite generating family of
`G` gives a word metric quasi-isometric to the pseudometric space `X`, then `G` is finitely
generated. -/
theorem WordMetricQuasiIsometricTo.fg {G X : Type*} [Group G] [PseudoMetricSpace X]
    (h : WordMetricQuasiIsometricTo G X) : Group.FG G := by
  obtain ⟨_, P, _⟩ := h
  exact P.fg

end MathlibExt.GroupTheory
