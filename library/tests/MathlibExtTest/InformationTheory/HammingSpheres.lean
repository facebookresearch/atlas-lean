/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.HammingSpheres

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MathlibExtTest.InformationTheory.HammingSpheres

/-- The Hamming sphere is the set of words at the given distance. -/
example {ι F : Type*} [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F] (x y : ι → F)
    (k : ℕ) : y ∈ Hamming.sphere x k ↔ hammingDist x y = k := by
  simp

/-- A binary word of length three has three neighbours at distance two. -/
example (x : Fin 3 → Bool) : (Hamming.sphere x 2).card = 3 := by
  rw [Hamming.card_sphere]
  simp

/-- With `a = 000` and `c = 110` over the alphabet `{0, 1}` (`n = 2`), the words at distance one
from both are `100` and `010`; only the triple `(r₊, r₋, r₀) = (1, 0, 0)` contributes, with
`2 * 1 * 1 * 1 * 1 = 2`. -/
example :
    (Hamming.sphere (![0, 0, 0] : Fin 3 → Fin 2) 1 ∩ Hamming.sphere ![1, 1, 0] 1).card = 2 := by
  rw [Hamming.card_sphere_inter_sphere _ _ (n := 2) (by decide)]
  simp only [Fintype.card_fin]
  decide

/-- The count computed directly agrees with the formula. -/
example :
    (Hamming.sphere (![0, 0, 0] : Fin 3 → Fin 2) 1 ∩ Hamming.sphere ![1, 1, 0] 1).card = 2 := by
  decide

/-- A case with `r > m`: the only word at distance two from `000` and zero from `110` is `110`
itself, and the formula, with the constraints `r₊ + r₋ + r₀ = 2` and `r₊ - r₋ = 2`, gives `1`. -/
example :
    (Hamming.sphere (![0, 0, 0] : Fin 3 → Fin 2) 2 ∩ Hamming.sphere ![1, 1, 0] 0).card = 1 := by
  rw [Hamming.card_sphere_inter_sphere _ _ (n := 2) (by decide)]
  simp only [Fintype.card_fin]
  decide

/-- Over a three-letter alphabet neutral substitutions occur: with `a = 00`, `c = 12` (`n = 2`),
`r = 1` and `m = 2`, the words `20` and `01` are counted through the triple `(0, 0, 1)`. -/
example :
    (Hamming.sphere (![0, 0] : Fin 2 → Fin 3) 1 ∩ Hamming.sphere ![1, 2] 2).card = 2 := by
  rw [Hamming.card_sphere_inter_sphere _ _ (n := 2) (by decide)]
  simp only [Fintype.card_fin]
  decide

/-- The same count computed directly. -/
example :
    (Hamming.sphere (![0, 0] : Fin 2 → Fin 3) 1 ∩ Hamming.sphere ![1, 2] 2).card = 2 := by
  decide

/-- A uniform point of the sphere of radius one about `000` lies at distance one from `110` with
probability `2 / 3`. -/
example :
    Measure.uniformOfFinset (Hamming.sphere (![false, false, false] : Fin 3 → Bool) 1)
      (Hamming.sphere ![true, true, false] 1 : Set (Fin 3 → Bool)) = 2 / 3 := by
  rw [Hamming.uniformOfFinset_sphere_apply_sphere]
  have h : (Hamming.sphere (![false, false, false] : Fin 3 → Bool) 1 ∩
      Hamming.sphere ![true, true, false] 1).card = 2 := by
    decide
  rw [h]
  simp

end MathlibExtTest.InformationTheory.HammingSpheres
