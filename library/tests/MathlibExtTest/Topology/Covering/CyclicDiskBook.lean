/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.CyclicDiskBook

noncomputable section
open Set Function Topology CyclicDiskBook
namespace CyclicDiskBookTest
local notation "Disk" => (Metric.closedBall (0 : ℂ) 1)
local notation "rotate" =>
  @SMul.smul Circle Disk (inferInstance : SMul (Metric.sphere (0 : ℂ) 1) Disk)

variable (n d k : ℕ) [NeZero n] [NeZero d] [NeZero k]

example : SimplyConnectedSpace (Space n 1) := bookSC n
example : IsCoveringMap (projection n) := (regular n).isCoveringMap
example (x : Space 1 n) : Nat.card ((projection n) ⁻¹' {x}) = n := (universal n).2.2 x
example (x : Space 1 n) : FundamentalGroup (Space 1 n) x ≃* Multiplicative (ZMod n) :=
  fundamental n x
example (i : ZMod n) : IsEmbedding (disk n 1 i) := book_page_embedding n i
example (i j : ZMod n) (z w : Disk) : disk n 1 i z = disk n 1 j w ↔
    z = w ∧ (i = j ∨ ‖z.val‖ = 1) := book_contact n i j z w
example (i : ZMod d) (z : Circle) : disk d k i (edge z) = rim d k (z ^ k) := disk_rim d k i z
example (z : Circle) : projection n (rim n 1 z) = rim 1 n (z ^ n) := projection_rim n z
example (g j : ZMod n) (z : Disk) : deckGroup n (Multiplicative.ofAdd g) • disk n 1 j z =
    disk n 1 (g + j) (rotate (ZMod.toCircle g) z) := permute n g j z
example (g : Circle) (z : Disk) : (rotate g z).val = g.val * z.val := rfl
example (g : ZMod n) (z : Circle) : deckGroup n (Multiplicative.ofAdd g) • rim n 1 z =
    rim n 1 (ZMod.toCircle g * z) := universal_rim_action n g z
example : orderOf (deckGroup n (Multiplicative.ofAdd (1 : ZMod n))) = n := generator_order n
example : (lower d k).comp (upper d k) = projection (d * k) := tower d k
example (x : Space 2 3) : Nat.card ((upper 2 3) ⁻¹' {x}) = 3 := (intermediate 2 3).2.2.1 x
example (x : Space 1 6) : Nat.card ((lower 2 3) ⁻¹' {x}) = 2 := (intermediate 2 3).2.2.2 x
example (x : Space 2 3) : FundamentalGroup (Space 2 3) x ≃* Multiplicative (ZMod 3) :=
  intermediateGroup 2 3 x
example : Multiplicative (ZMod 2) ≃* deck (lower 2 3) := lowerDeck 2 3
example : Multiplicative (ZMod 3) ≃* deck (upper 2 3) := upperDeck 2 3
example (z : Circle) : upper 2 3 (rim 6 1 z) = rim 2 3 (z ^ 3) ∧
    lower 2 3 (rim 2 3 z) = rim 1 6 (z ^ 2) := rim_tower 2 3 z
example (p : Space 1 1) : Nat.card ((projection 1) ⁻¹' {p}) = 1 := (universal 1).2.2 p
example {Y : Type*} [TopologicalSpace Y] (f : C(Circle, Y)) (g : C(Disk, Y))
    (h : ∀ z : Circle, g (edge z) = f (z ^ n)) : ∃! F : C(Space 1 n, Y),
    (∀ z : Disk, F (disk 1 n 0 z) = g z) ∧ ∀ z, F (rim 1 n z) = f z := attachment n f g h

end CyclicDiskBookTest
