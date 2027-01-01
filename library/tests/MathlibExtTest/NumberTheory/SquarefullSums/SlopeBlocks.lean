/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefullSums.SlopeBlocks

/-!
# Tests for disjoint block exchanges
-/

open MathlibExt.NumberTheory.SquarefullSums

open NumberField Finset

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (E : Imaginary p K)

example {l : List (ℕ × Bool)} {s : Finset (ℕ × Bool)}
    (hl : idealClass p (𝓞 K) (l.map E.side).prod = 1)
    (h₁ : slope E.coord (l.map E.side).prod = 1)
    (hs : ∀ i ∈ s, Split p i.1) (h : E.supply l s l.length)
    (hc : idealClass p (𝓞 K) (∏ i ∈ s, E.side i) = 1)
    (h₂ : slope E.coord (∏ i ∈ s, E.side i) = 2) :
    ∃ I : away p (𝓞 K), idealClass p (𝓞 K) I = 1 ∧
      Ideal.absNorm (I : Ideal (𝓞 K)) = ∏ i ∈ s, i.1 ∧ slope E.coord I = 0 := by
  simpa only [one_mul, h₂, E.norm_sides hs, Nat.cast_one, sub_self] using
    E.flip_many hl h₁ 1 1 hs (by simpa using h) (by simpa using hc)

example {q : ℕ} (hq : Split p q) :
    Ideal.absNorm ((∏ i ∈ ({(q, true), (q, false)} : Finset (ℕ × Bool)), E.side i :
      away p (𝓞 K)) : Ideal (𝓞 K)) = q ^ 2 := by
  rw [E.norm_sides (by simp [hq])]
  simp [sq]
