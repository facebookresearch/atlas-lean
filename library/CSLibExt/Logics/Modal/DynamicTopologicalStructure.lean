/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Homeomorph.Defs

/-!
# Dynamic topological structures

A dynamic topological structure is a topology on a type together with a continuous self-map,
whose iterates move the points of the space in discrete time. The map may be required to be a
homeomorphism of the space onto itself.

## Sources

- B. Konev, R. Kontchakov, F. Wolter and M. Zakharyaschev, *On dynamic topological and metric
  logics*, Studia Logica 84 (2006), 129–160,
  [doi:10.1007/s11225-006-9005-x](https://doi.org/10.1007/s11225-006-9005-x), §2, p. 3 of the
  version submitted on 10 February 2005 (not read; unverified).
- D. Gabelaia, A. Kurucz, F. Wolter and M. Zakharyaschev, *Non-primitive recursive decidability
  of products of modal logics with expanding domains*, Ann. Pure Appl. Logic 142 (2006), 245–268,
  [doi:10.1016/j.apal.2006.01.001](https://doi.org/10.1016/j.apal.2006.01.001), §4, p. 24 of the
  revised preprint of 19 November 2005.
-/

@[expose] public section

open scoped Topology

namespace Cslib.Modal

universe u

/-- **Dynamic topological structures.** A *dynamic topological structure* `(𝔗, f)` on a type `T`
is a pair of a topology `𝔗` on `T` (`topology`) and a map `f : T → T` (`map`) that is continuous
for `𝔗` (`continuous_map`). Whether `f` is a homeomorphism of `𝔗` onto itself is
`DynamicTopologicalStructure.HasHomeomorphism`.

Source: D. Gabelaia, A. Kurucz, F. Wolter and M. Zakharyaschev, *Non-primitive recursive
decidability of products of modal logics with expanding domains*, Ann. Pure Appl. Logic 142
(2006), 245–268, doi:10.1016/j.apal.2006.01.001, §4, p. 24 of the revised preprint of 19 November
2005: a topological space with a continuous function on it. B. Konev, R. Kontchakov, F. Wolter and
M. Zakharyaschev, *On dynamic topological and metric logics*, Studia Logica 84 (2006), 129–160,
doi:10.1007/s11225-006-9005-x, §2, p. 3 of the version submitted on 10 February 2005, footnote 1 (not read; unverified):
"In a more general setting, f can be a continuous mapping." -/
structure DynamicTopologicalStructure (T : Type u) where
  /-- The topology `𝔗` on `T`. -/
  topology : TopologicalSpace T
  /-- The map `f : T → T`. -/
  map : T → T
  /-- The map is continuous for the topology. -/
  continuous_map : Continuous[topology, topology] map

namespace DynamicTopologicalStructure

variable {T : Type u}

/-- A dynamic topological structure `(𝔗, f)` is one *with a homeomorphism* when `f` is a
homeomorphism of `𝔗` onto itself: `f` is the underlying map of a homeomorphism `T ≃ₜ T` for the
topology `𝔗`.

Source: B. Konev, R. Kontchakov, F. Wolter and M. Zakharyaschev, *On dynamic topological and
metric logics*, Studia Logica 84 (2006), 129–160, doi:10.1007/s11225-006-9005-x, §2, p. 3 of the
version submitted on 10 February 2005 (not read; unverified): a pair of a topology and a homeomorphism, "a bijective
continuous and open mapping". -/
def HasHomeomorphism (F : DynamicTopologicalStructure T) : Prop :=
  letI := F.topology
  ∃ e : T ≃ₜ T, ⇑e = F.map

end DynamicTopologicalStructure

end Cslib.Modal
