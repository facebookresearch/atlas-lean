/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Instances.Real.Lemmas
public import MathlibExt.Topology.Algebra.ProperAction.CompactAndSequential

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace MathlibExtTest.Topology.Algebra.ProperAction.CompactAndSequential

/-! ### Compact groups -/

-- The circle acts properly on `ℂ` by multiplication, since it is compact.
example : ProperSMul Circle ℂ := inferInstance

-- Its orbit maps are proper and its stabilizers compact, e.g. that of `0`, which is everything.
example (z : ℂ) : IsProperMap fun g : Circle => g • z := ProperSMul.isProperMap_orbitMap z

example : IsCompact (MulAction.stabilizer Circle (0 : ℂ) : Set Circle) :=
  ProperSMul.isCompact_stabilizer 0

-- No proper action is inferred for a non-compact group without a proper instance: the action of
-- `ℝˣ` on `ℝ` by multiplication is not proper (the stabilizer of `0` is all of `ℝˣ`).
example : True := by
  fail_if_success have : ProperSMul ℝˣ ℝ := inferInstance
  trivial

-- A finite discrete group acting continuously on a Hausdorff space acts properly.
example {G X : Type*} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    [MulAction G X] [TopologicalSpace X] [T2Space X] [ContinuousSMul G X] : ProperSMul G X :=
  inferInstance

/-! ### Translations of `ℝ` -/

-- `ℝ` acts properly on itself by translation; the sequence criterion gives convergent subsequences.
example {g x : ℕ → ℝ} {x₀ y : ℝ} (hx : Tendsto x atTop (𝓝 x₀))
    (hgx : Tendsto (fun i => g i +ᵥ x i) atTop (𝓝 y)) :
    ∃ g₀ : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (g ∘ φ) atTop (𝓝 g₀) :=
  ProperVAdd.exists_subseq_tendsto hx hgx

-- The three characterisations of properness for this action.
example : List.TFAE [ProperVAdd ℝ ℝ,
    ∀ (g : ℕ → ℝ) (x : ℕ → ℝ) (x₀ y : ℝ), Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun i => g i +ᵥ x i) atTop (𝓝 y) →
      ∃ g₀ : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (g ∘ φ) atTop (𝓝 g₀),
    ∀ {K : Set ℝ}, IsCompact K → IsCompact {g : ℝ | ((g +ᵥ K) ∩ K).Nonempty}] :=
  AddAction.tfae_properVAdd

-- For a compact set `K`, the translations `g` such that `g + K` meets `K` form a compact set (for
-- `K = {0, 1}`, the translation by `1` is one of them, although it does not map `K` onto itself).
example {K : Set ℝ} (hK : IsCompact K) : IsCompact {g : ℝ | ((g +ᵥ K) ∩ K).Nonempty} :=
  (AddAction.properVAdd_iff_isCompact_setOfPred_vadd_inter_self_nonempty.mp inferInstance) hK

-- Edge case: the stabilizer of a point under translation is the trivial subgroup, compact.
example (x : ℝ) : IsCompact (AddAction.stabilizer ℝ x : Set ℝ) :=
  ProperVAdd.isCompact_stabilizer x

end MathlibExtTest.Topology.Algebra.ProperAction.CompactAndSequential
