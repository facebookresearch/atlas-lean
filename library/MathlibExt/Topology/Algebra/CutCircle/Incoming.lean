/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.CutCircle.Representatives
public import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic

/-!
# Continuous homomorphisms into the cut topology
-/

public noncomputable section
open Set Function Filter Topology
open Topology.IrrationalTorus (turn)
namespace Topology.CutCircle

private lemma tiny_pair {z : UnitAddCircle} (h : coord z < 1 / 2) (hn : coord (-z) < 1 / 2) :
    z = 0 := by
  have e : turn (coord z + coord (-z)) = 0 := by
    change turn (coord z) + turn (coord (-z)) = 0; rw [turn_coord, turn_coord, add_neg_cancel]
  have pos := (coord_mem z).1; have other := (coord_mem (-z)).1
  have zero := congrArg coord e
  rw [read_inside (by exact ⟨add_nonneg pos other, by linarith⟩), read_zero] at zero
  have c : coord z = 0 := by linarith
  rw [← turn_coord z, c]; rfl

variable {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]

lemma kernel_at_zero (f : G →+ UnitAddCircle) (h : ContinuousAt (fun t => coord (f t)) 0) :
    IsOpen (f.ker : Set G) := by
  have pos : ∀ᶠ x in 𝓝 (0 : G), coord (f x) < 1 / 2 := h (Iio_mem_nhds (by simp [read_zero]))
  have rev : Tendsto (fun x : G => -x) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:G)
  have neg := rev pos; apply f.ker.isOpen_of_mem_nhds (g := (0 : G))
  filter_upwards [pos, neg] with x hx hn
  apply tiny_pair hx; simpa [map_neg] using hn

lemma locally_fixed {D : Type*} [AddGroup D] (f : G →+ D) (h : IsOpen (f.ker : Set G)) (x : G) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  have c : Continuous (fun y : G => y - x) := continuous_id.sub continuous_const
  have o := h.preimage c; have hx : x ∈ (fun y : G => y - x) ⁻¹' (f.ker : Set G) := by simp
  filter_upwards [o.mem_nhds hx] with y hy
  change f (y - x) = 0 at hy; rwa [map_sub, sub_eq_zero] at hy

/-- **Incoming additive homomorphisms are cut-continuous exactly when their kernel is open.**
Let the source be a topological additive group and the target be the period-one circle read in
$[0,1)$. Continuity of the representative at the source identity, continuity everywhere into
the cut topology, and openness of the kernel are equivalent. No separation or countability
assumption on the source is needed.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§27x, Problem 27.9x, printed p. 147, for the half-open interval model and its question about
the group topology. The result here is derived. -/
theorem incoming (f : G →+ UnitAddCircle) :
    (Continuous[_, cut] f ↔ IsOpen (f.ker : Set G)) ∧
      (ContinuousAt (fun x => coord (f x)) 0 ↔ IsOpen (f.ker : Set G)) := by
  have enough (h : IsOpen (f.ker : Set G)) : Continuous[_, cut] f := by
    let := cut
    exact ((IsLocallyConstant.iff_eventually_eq _).mpr (locally_fixed f h)).continuous
  have atZero (h : Continuous[_, cut] f) : ContinuousAt (fun x => coord (f x)) 0 :=
    (@Continuous.comp _ _ _ _ cut _ f coord coord_cont h).continuousAt
  exact ⟨⟨fun h => kernel_at_zero f (atZero h), enough⟩,
    ⟨kernel_at_zero f, fun h => atZero (enough h)⟩⟩

/-- **The only additive group topology finer than the cut interval topology is discrete.**
On the fixed period-one additive circle, any group topology containing the ordinary open sets
in half-open coordinates is discrete. Conversely the discrete topology has this property.
This describes refinements of the cut, not group topologies coarser than the cut.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§27x, Problem 27.9x, printed p. 147, for the half-open interval model and its question about
the group topology. The result here is derived. -/
theorem finer_iff (T : TopologicalSpace UnitAddCircle)
    (grp : @IsTopologicalAddGroup UnitAddCircle T _) :
    T ≤ cut ↔ T = ⊥ := by
  let := T; constructor
  · intro le
    have c : Continuous[T, cut] (AddMonoidHom.id UnitAddCircle) := continuous_id_iff_le.mpr le
    have h := (incoming (AddMonoidHom.id UnitAddCircle)).1.mp c
    have d : DiscreteTopology UnitAddCircle :=
      discreteTopology_iff_isOpen_singleton_zero.mpr (by simpa using h)
    exact d.eq_bot
  · rintro rfl; exact bot_le

end Topology.CutCircle
