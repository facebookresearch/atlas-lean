/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.DynamicExchange

/-! # Tests for dynamic exchange pools

The defining equivalence of `dynamicallyEfficient` for any model; a linear order of types is
nearly total; and, on pair types over `ℕ`, a two-pair exchange in which each object type is at
most the other agent's requirement is individually rational, one in which an object does not fit
the other agent is not, and a single pair is no exchange.
-/

namespace MathlibExtTest.GameTheory.Matching.DynamicExchange

open MeasureTheory
open scoped NNReal
open MathlibExt.GameTheory.DynamicExchangeWanted

/-! ### The efficiency predicate -/

example (T Ω : Type*) [Fintype T] [Nonempty T] [PartialOrder T]
    [MeasurableSpace T] [MeasurableSingletonClass T] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hcompatibility : NearlyTotal T) (p : PairType T → ℝ≥0)
    (hp : ∑ q, p q = 1) (rate : ℝ≥0) (hRate : 0 < rate)
    (A : ArrivalFlow T Ω P p rate) (c ρ : ℝ) (hc : 0 < c) (hρ : 0 < ρ) (φ : Mechanism Ω) :
    (dynamicallyEfficient T Ω P hcompatibility p hp rate hRate A c ρ hc hρ).1 φ ↔
      IsAdmissible A c ρ φ ∧ ∀ ψ, IsAdmissible A c ρ ψ →
        ∀ t : ℝ≥0, ∀ᵐ ω ∂P, SamePast φ ψ t ω →
          exchangeSurplus A c ρ ψ t ω ≤ exchangeSurplus A c ρ φ t ω :=
  (dynamicallyEfficient T Ω P hcompatibility p hp rate hRate A c ρ hc hρ).2 φ

/-! ### Compatibility -/

-- Any two types of a linear order are comparable, so no type has an incomparable one.
example (T : Type*) [LinearOrder T] : NearlyTotal T :=
  fun X Y _ hXY _ => absurd (le_total X Y) (by tauto)

/-! ### Exchanges on two pairs -/

-- Pair `0` requires type `2` and brings type `1`; pair `1` requires type `1` and brings type `2`;
-- pair `2` requires type `0`.
def pairs : ℕ → PairType ℕ
  | 0 => (2, 1)
  | 1 => (1, 2)
  | _ => (0, 3)

-- Pairs `0` and `1` can exchange: each object fits the other agent's requirement.
example : IsExchange pairs [0, 1] := by
  unfold IsExchange
  decide

-- Pair `2` requires type `0`, which pair `0`'s object (type `1`) does not fit.
example : ¬ IsExchange pairs [0, 2] := by
  unfold IsExchange
  decide

-- A single pair is no exchange.
example : ¬ IsExchange pairs [0] := by
  unfold IsExchange
  decide

end MathlibExtTest.GameTheory.Matching.DynamicExchange
