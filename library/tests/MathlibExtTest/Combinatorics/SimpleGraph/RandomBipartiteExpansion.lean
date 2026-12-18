/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.RandomBipartiteExpansion

/-! # Nonvacuous simultaneous expansion and a collision obstruction -/

namespace RandomBipartiteExpansionTests

open MathlibExt.Combinatorics.RandomBipartite Finset

-- The candidate uniform table has 256 independently sampled entries. With probability ≥1/2,
-- all four-vertex left sets have at least eight neighbors, along with every smaller-set bound.
example : (1 / 2 : ℝ) ≤ ((PMF.uniformFintype (Fin 64 → Fin 4 → Fin 64)).toOuterMeasure
    {G | ∀ S : Finset (Fin 64), S.card ≤ 4 → 2 * S.card ≤ (neighbors G S).card}).toReal :=
  half_expansion 64 4 4 (by decide) (by decide) (by decide +kernel)

-- The lowest permitted degree also gives a simultaneous guarantee for a genuine range of sizes.
example : (1 / 2 : ℝ) ≤ ((PMF.uniformFintype (Fin 16 → Fin 3 → Fin 16)).toOuterMeasure
    {G | ∀ S : Finset (Fin 16), S.card ≤ 4 → S.card ≤ (neighbors G S).card}).toReal := by
  simpa using half_expansion 16 3 4 (by decide) (by decide) (by decide +kernel)

-- Independent choices allow the same endpoint repeatedly. Here both singletons have the
-- two neighbors required for D=4, but their pair fails simultaneous expansion.
private def shared : Fin 16 → Fin 4 → Fin 16 := fun _ a ↦ if a.val < 2 then 0 else 1

example : ∀ v, (neighbors shared {v}).card = 2 := by decide +kernel
example : (neighbors shared {0, 1}).card < 2 * ({0, 1} : Finset (Fin 16)).card := by decide +kernel

-- Four labels of a single vertex can all point to zero, which is impossible with four
-- distinct neighbors chosen without replacement. Even the singleton expansion bound fails.
example : let G : Fin 16 → Fin 4 → Fin 16 := fun _ _ ↦ 0
    (neighbors G {0}).card = 1 ∧ (neighbors G {0}).card < 2 * ({0} : Finset (Fin 16)).card := by
  decide +kernel

-- At D=4 the uniform-in-N theorem covers every set up to size two already at N=18432;
-- this is a statement about one simultaneous event, not separate success for each pair.
example : (1 / 2 : ℝ) ≤ ((PMF.uniformFintype (Fin 18432 → Fin 4 → Fin 18432)).toOuterMeasure
    {G | ∀ S : Finset (Fin 18432), S.card ≤ 2 → 2 * S.card ≤ (neighbors G S).card}).toReal :=
  uniform_density 18432 4 (by decide)

end RandomBipartiteExpansionTests
