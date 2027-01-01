/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-! Tests for `fun_prop` on raw polynomial-time maps: list programs with a shared context, and loops
over a fixed list. -/

open MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding

-- The distinct elements of a list that are below a bound and occur in a second list.
example : PolyRaw fun p : ℕ × List ℕ × List ℕ =>
    (p.2.1.filter fun n => decide (n < p.1) && decide (n ∈ p.2.2)).dedup := by fun_prop

-- Each element with its first position and with the entry of a second list there.
example : PolyRaw fun p : List (List Bool) × List ℕ =>
    p.1.map fun v => (v, p.1.idxOf v, p.2.getD (p.1.idxOf v) 0) := by fun_prop

-- A case distinction on nested bounded quantifiers over a prefix and a suffix.
example : PolyRaw fun p : List ℕ × ℕ =>
    if (p.1.take p.2).all fun n => (p.1.drop p.2).any fun m => decide (n = m ∧ m < p.2) then
      p.1.headD 0
    else p.1.length := by fun_prop

-- The positions of the empty lists in a list of lists.
example : PolyRaw fun L : List (List Bool) =>
    (L.zipIdx.filter fun p => p.1.isEmpty || !decide (p.2 < L.flatten.length)).map Prod.snd := by
  fun_prop

-- A loop over a fixed list needs a polynomial-time body only for each index of the list.
example (f : ℕ → List Bool → List Bool) (hf : ∀ i < 3, PolyRaw (f i)) :
    PolyRaw fun x => (List.range 3).map fun i => f i x :=
  PolyRaw.map_const _ fun i hi => hf i (List.mem_range.mp hi)

example (f : ℕ → List Bool → List Bool) (hf : ∀ i < 3, PolyRaw (f i)) :
    PolyRaw fun x => (List.range 3).flatMap fun i => f i x :=
  PolyRaw.flatMap_const _ fun i hi => hf i (List.mem_range.mp hi)

example (g : List Bool × List Bool → List Bool) (hg : IsPolyTime g) : PolyRaw g :=
  PolyRaw.of_bitsPair hg
