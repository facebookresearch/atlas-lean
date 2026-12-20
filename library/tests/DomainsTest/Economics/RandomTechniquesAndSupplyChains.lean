/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.RandomTechniquesAndSupplyChains

/-!
# Tests for random techniques and supply chains

* Every environment in the class supplies a nonnegative amount of labor, has an elasticity of
  substitution above `1` and an intermediate-input share in `[0, 1)`.
* An environment whose elasticity of substitution is `1` is not in the class.
* A technique whose supplier is its own buyer gives a supply chain that repeats it forever.
* The edges of the technique graph from a buyer to a supplier are the buyer's slots drawn with
  that supplier.
-/

namespace MathlibExt.Economics.RandomTechniquesAndSupplyChainsWanted

open MeasureTheory ProbabilityTheory unitInterval

-- Every environment in the class has `0 ≤ L`, `1 < ε` and `0 ≤ α < 1`.
example (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : EnvironmentData Ω) (h : (randomTechniquesAndSupplyChains Ω P).1 E) :
    0 ≤ E.L ∧ 1 < E.ε ∧ 0 ≤ E.α ∧ E.α < 1 := by
  obtain ⟨hL, hε, hα0, hα1, -⟩ := ((randomTechniquesAndSupplyChains Ω P).2 E).1 h
  exact ⟨hL, hε, hα0, hα1⟩

-- An environment whose elasticity of substitution is `1` is not in the class.
example (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : EnvironmentData Ω) (hε : E.ε = 1) : ¬ (randomTechniquesAndSupplyChains Ω P).1 E := by
  intro h
  have h1 := (((randomTechniquesAndSupplyChains Ω P).2 E).1 h).2.1
  rw [hε] at h1
  exact lt_irrefl _ h1

-- A technique whose supplier is its own buyer gives a supply chain that repeats it forever.
example {Ω : Type*} (E : EnvironmentData Ω) (ω : Ω) (j : I) (n : Fin (E.count ω j))
    (hn : E.supplier ω j n = j) : IsSupplyChain E ω j fun _ => ⟨j, n⟩ :=
  ⟨rfl, fun _ => hn⟩

-- The edges from a buyer to a supplier are the buyer's slots drawn with that supplier.
example {Ω : Type*} (E : EnvironmentData Ω) (ω : Ω) (b s : I) :
    (techniqueGraph E ω).Hom b s = {n : Fin (E.count ω b) // E.supplier ω b n = s} :=
  rfl

end MathlibExt.Economics.RandomTechniquesAndSupplyChainsWanted
