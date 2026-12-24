/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ContinuousMap.CompactNorming.Interval
import Mathlib.Tactic

/-!
# Escaping compact controls without escaping the sup metric
-/

public noncomputable section
open Set Function Topology Filter Metric BoundedContinuousFunction
open scoped unitInterval BoundedContinuousFunction
namespace ContinuousMap.CompactNorming

variable {X : Type*} [TopologicalSpace X]

/-- **A net can vanish eventually on each compact set and stay at sup distance one.**
If no compact subset meets every Stone–Čech fiber over the source, there is a net indexed by
compact sets ordered by inclusion. Each interval-valued map vanishes on its own index set,
attains one, and has sup distance one from zero. The net converges compact-open to zero. No
countability or hemicompactness is required.

Source: Derived in connection with the counterexample posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, 25.Lx, printed p. 137. -/
theorem escape_net (fail : ¬ ∃ K : Set X, IsCompact K ∧ Covers K) :
    ∃ f : TopologicalSpace.Compacts X → C(X, I),
      (∀ K, (∀ x ∈ K, f K x = 0) ∧ (∃ x, f K x = 1) ∧
        dist (pack X (f K)) (pack X (const X 0)) = 1) ∧
      Tendsto f atTop (𝓝 (const X 0)) := by
  classical
  have escape (K : TopologicalSpace.Compacts X) :
      ∃ f : C(X, I), (∀ x ∈ K, f x = 0) ∧ ∃ x, f x = 1 := by
    have nc : ¬ Covers (K : Set X) := fun h => fail ⟨_,K.isCompact,h⟩
    obtain ⟨x,hx⟩ := not_forall.mp nc
    obtain ⟨g,z,d⟩ := bump K.isCompact hx; exact ⟨g,z,x,d⟩
  choose f hf using escape; refine ⟨f,fun K => ?_,?_⟩
  · obtain ⟨x,hx⟩ := (hf K).2
    exact ⟨(hf K).1,⟨x,hx⟩,packed_zero_dist hx⟩
  · apply tendsto_nhds_compactOpen.mpr; intro L cl U _ z
    filter_upwards [eventually_ge_atTop (⟨L,cl⟩ : TopologicalSpace.Compacts X)] with K hK
    intro x hx; rw [(hf K).1 x (hK hx)]; exact z hx

end ContinuousMap.CompactNorming
