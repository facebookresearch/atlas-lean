/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ChannelOutputOrbitPartition
import MathlibExt.InformationTheory.SymmetricChannelCapacity

open scoped ENNReal
open InformationTheory

namespace ChannelOutputOrbitPartitionTest

-- Relabel a visible bit by g and leave the erasure symbol fixed.
local instance : MulAction (Equiv.Perm Bool) (Option Bool) where
  smul g := Option.map g
  one_smul y := by cases y <;> rfl
  mul_smul g h y := by cases y <;> rfl

example (ε : ℝ≥0∞) (hε : ε ≤ 1) (hpos : ε ≠ 0) :
    let W := erasureChannel (α := Bool) ε hε
    (∃ p : Equiv.Perm Bool, ∀ x, W (p x) (some true) = W x (some false)) ∧
    ¬ (∃ p : Equiv.Perm Bool, ∀ x, W (p x) (some true) = W x none) := by
  classical
  let W := erasureChannel (α := Bool) ε hε
  let _ : MulAction.IsPretransitive (Equiv.Perm Bool) Bool :=
    ⟨fun x x' => ⟨Equiv.swap x x', Equiv.swap_apply_left x x'⟩⟩
  have hs (g : Equiv.Perm Bool) (x : Bool) (y : Option Bool) :
      W (g • x) (g • y) = W x y := by
    cases y with
    | none =>
      change W (g x) none = W x none
      simp only [W, erasureChannel_none]
    | some b =>
      change W (g x) (some (g b)) = W x (some b)
      simp only [W, erasureChannel_some, g.injective.eq_iff]
  have hf : some false ∈ MulAction.orbit (Equiv.Perm Bool) (some false) :=
    MulAction.mem_orbit_iff.mpr ⟨1, one_smul _ _⟩
  have ht : some true ∈ MulAction.orbit (Equiv.Perm Bool) (some false) := by
    refine MulAction.mem_orbit_iff.mpr ⟨Equiv.swap false true, ?_⟩
    change some ((Equiv.swap false true) false) = some true
    rw [Equiv.swap_apply_left]
  have H := channel_output_orbit_partition (Equiv.Perm Bool) W hs (some false)
  constructor
  · exact H.2.1 ⟨some false, hf⟩ ⟨some true, ht⟩
  · rintro ⟨p, hp⟩
    have bad := hp (p.symm false)
    have hz : (0 : ℝ≥0∞) = ε := by
      simpa [W, erasureChannel_some, erasureChannel_none] using bad
    exact hpos hz.symm

end ChannelOutputOrbitPartitionTest
