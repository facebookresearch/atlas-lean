/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.FixedPoints
public import Mathlib.Order.Iterate
public import Mathlib.Order.OmegaCompletePartialOrder

/-!
# Fuse circuits

And gates, or gates and fuse circuits on a set of wires, the one-step map of a circuit, and its
final state from an initial condition: the smallest set of wires that contains the initial
condition and that the one-step map sends to itself. The final state is the union of the iterates
of the one-step map applied to the initial condition.

## References

- [H. Cairns, *Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension
  Three*][cairns2018sandpiles] (not read; unverified); read in arXiv:1508.00161v2 (§2.1)
-/

public section

namespace Cslib.AbelianSandpileWanted

/-- **And gates.** An and gate on a set of wires `W` has a finite set of input wires and a set
of output wires.

Source: [H. Cairns, *Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension
Three*][cairns2018sandpiles] (not read; unverified); read in arXiv:1508.00161v2 (§2.1, p. 7). -/
structure AndGate (W : Type*) where
  /-- The input wires of the and gate. -/
  input : Finset W
  /-- The output wires of the and gate. -/
  output : Set W

/-- **Or gates.** An or gate on a set of wires `W` has a set of input wires and a set of output
wires; both may be infinite.

Source: [H. Cairns, *Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension
Three*][cairns2018sandpiles] (not read; unverified); read in arXiv:1508.00161v2 (§2.1, p. 7). -/
structure OrGate (W : Type*) where
  /-- The input wires of the or gate. -/
  input : Set W
  /-- The output wires of the or gate. -/
  output : Set W

/-- **Fuse circuits.** A fuse circuit on a set of wires `W` is a set of and gates on `W` together
with a set of or gates on `W`.

Source: [H. Cairns, *Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension
Three*][cairns2018sandpiles] (not read; unverified); read in arXiv:1508.00161v2 (§2.1, p. 7,
where the set of wires is finite or countable). -/
structure FuseCircuit (W : Type*) where
  /-- The and gates of the circuit. -/
  andGates : Set (AndGate W)
  /-- The or gates of the circuit. -/
  orGates : Set (OrGate W)

namespace FuseCircuit

variable {W : Type*} (C : FuseCircuit W)

/-- **One step of a fuse circuit.** The set of wires made of the wires of `S`, the output wires
of the and gates of `C` all of whose input wires lie in `S`, and the output wires of the or gates
of `C` with at least one input wire in `S`.

Source: [H. Cairns, *Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension
Three*][cairns2018sandpiles] (not read; unverified); read in arXiv:1508.00161v2 (§2.1, p. 8). -/
def step (S : Set W) : Set W :=
  S ∪ {w | ∃ a ∈ C.andGates, (a.input : Set W) ⊆ S ∧ w ∈ a.output} ∪
    {w | ∃ o ∈ C.orGates, (o.input ∩ S).Nonempty ∧ w ∈ o.output}

/-- A wire lies in one step from `S` exactly when it lies in `S`, is an output wire of an and gate
of `C` all of whose input wires lie in `S`, or is an output wire of an or gate of `C` with an
input wire in `S`. -/
theorem mem_step {S : Set W} {w : W} :
    w ∈ C.step S ↔ w ∈ S ∨ (∃ a ∈ C.andGates, (a.input : Set W) ⊆ S ∧ w ∈ a.output) ∨
      ∃ o ∈ C.orGates, (o.input ∩ S).Nonempty ∧ w ∈ o.output := by
  simp only [step, Set.mem_union, Set.mem_ofPred_eq, or_assoc]

/-- The one-step map of a fuse circuit is monotone.

Source: [H. Cairns, *Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension
Three*][cairns2018sandpiles] (not read; unverified); read in arXiv:1508.00161v2 (§2.1, p. 8). -/
theorem step_mono : Monotone C.step := by
  intro S T hST w hw
  rcases C.mem_step.1 hw with hw | ⟨a, ha, hin, hw⟩ | ⟨o, ho, ⟨x, hxo, hxS⟩, hw⟩
  · exact C.mem_step.2 (Or.inl (hST hw))
  · exact C.mem_step.2 (Or.inr (Or.inl ⟨a, ha, hin.trans hST, hw⟩))
  · exact C.mem_step.2 (Or.inr (Or.inr ⟨o, ho, ⟨x, hxo, hST hxS⟩, hw⟩))

/-- Every set of wires is contained in its image under the one-step map.

Source: [H. Cairns, *Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension
Three*][cairns2018sandpiles] (not read; unverified); read in arXiv:1508.00161v2 (§2.1, p. 8). -/
theorem subset_step (S : Set W) : S ⊆ C.step S :=
  fun _ hw => C.mem_step.2 (Or.inl hw)

/-- **Final state of a fuse circuit.** The final state of `C` from the initial condition `S₀` is
the smallest set of wires that contains `S₀` and that the one-step map sends to itself.

Source: [H. Cairns, *Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension
Three*][cairns2018sandpiles] (not read; unverified); read in arXiv:1508.00161v2 (§2.1, p. 8). -/
def finalState (S₀ : Set W) : Set W :=
  OrderHom.nextFixed ⟨C.step, C.step_mono⟩ S₀ (C.subset_step S₀)

/-- **Wires on in the final state.** A wire is on in the final state of `C` from the initial
condition `S₀` when it belongs to that final state.

Source: [H. Cairns, *Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension
Three*][cairns2018sandpiles] (not read; unverified); read in arXiv:1508.00161v2 (§2.1, p. 8). -/
def IsOn (S₀ : Set W) (w : W) : Prop :=
  w ∈ C.finalState S₀

/-- A wire is on in the final state exactly when it belongs to the final state. -/
theorem isOn_iff {S₀ : Set W} {w : W} : C.IsOn S₀ w ↔ w ∈ C.finalState S₀ :=
  Iff.rfl

-- The one-step map preserves unions of increasing sequences: the input wires of an and gate are
-- finitely many. Adapted from `Cslib.LogicProgramming.ωScottContinuous_immediateConsequence`
-- (`CSLibExt/Languages/LogicProgramming/LeastHerbrandModel.lean`).
private theorem ωScottContinuous_step : OmegaCompletePartialOrder.ωScottContinuous C.step := by
  refine OmegaCompletePartialOrder.ωScottContinuous.of_map_ωSup_of_orderHom
    (f := ⟨C.step, C.step_mono⟩) fun c => le_antisymm ?_ <|
      OmegaCompletePartialOrder.ωSup_le _ _ fun i =>
        C.step_mono (OmegaCompletePartialOrder.le_ωSup c i)
  intro w hw
  rcases C.mem_step.1 hw with hw | ⟨a, ha, hin, hw⟩ | ⟨o, ho, ⟨x, hxo, hx⟩, hw⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (show w ∈ ⋃ i, c i from hw)
    exact OmegaCompletePartialOrder.le_ωSup (c.map ⟨C.step, C.step_mono⟩) i (C.subset_step _ hi)
  · obtain ⟨i, hi⟩ := c.monotone.directed_le.exists_mem_subset_of_finset_subset_biUnion hin
    exact OmegaCompletePartialOrder.le_ωSup (c.map ⟨C.step, C.step_mono⟩) i
      (C.mem_step.2 (Or.inr (Or.inl ⟨a, ha, hi, hw⟩)))
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (show x ∈ ⋃ i, c i from hx)
    exact OmegaCompletePartialOrder.le_ωSup (c.map ⟨C.step, C.step_mono⟩) i
      (C.mem_step.2 (Or.inr (Or.inr ⟨o, ho, ⟨x, hxo, hi⟩, hw⟩)))

/-- The final state of `C` from `S₀` contains `S₀`, is sent to itself by the one-step map, and is
contained in every set of wires with these two properties.

Source: [H. Cairns, *Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension
Three*][cairns2018sandpiles] (not read; unverified); read in arXiv:1508.00161v2 (§2.1, p. 8). -/
theorem isLeast_finalState (S₀ : Set W) :
    IsLeast {S | S₀ ⊆ S ∧ C.step S = S} (C.finalState S₀) := by
  let f : Set W →o Set W := ⟨C.step, C.step_mono⟩
  refine ⟨⟨f.le_nextFixed (C.subset_step S₀), (f.nextFixed S₀ (C.subset_step S₀)).2⟩,
    fun S hS => ?_⟩
  exact f.nextFixed_le (C.subset_step S₀) (y := (⟨S, hS.2⟩ : Function.fixedPoints f)) hS.1

/-- The final state of `C` from `S₀` is the union over `i ≥ 0` of the `i`-th iterates of the
one-step map applied to `S₀`. This is Kleene's fixed-point theorem, Mathlib's
`OmegaCompletePartialOrder.fixedPoints.ωSup_iterate_mem_fixedPoint` and
`OmegaCompletePartialOrder.fixedPoints.ωSup_iterate_le_fixedPoint`, for the one-step map.

Source: [H. Cairns, *Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension
Three*][cairns2018sandpiles] (not read; unverified); read in arXiv:1508.00161v2 (§2.1, p. 8). -/
theorem finalState_eq_iUnion (S₀ : Set W) : C.finalState S₀ = ⋃ i, C.step^[i] S₀ := by
  let F := OmegaCompletePartialOrder.ContinuousHom.ofFun C.step C.ωScottContinuous_step
  let c := OmegaCompletePartialOrder.fixedPoints.iterateChain F S₀ (C.subset_step S₀)
  have h : IsLeast {S | S₀ ⊆ S ∧ C.step S = S} (OmegaCompletePartialOrder.ωSup c) :=
    ⟨⟨OmegaCompletePartialOrder.le_ωSup c 0,
        OmegaCompletePartialOrder.fixedPoints.ωSup_iterate_mem_fixedPoint F S₀ (C.subset_step S₀)⟩,
      fun S hS => OmegaCompletePartialOrder.fixedPoints.ωSup_iterate_le_fixedPoint F S₀
        (C.subset_step S₀) hS.2 hS.1⟩
  exact (C.isLeast_finalState S₀).unique h

/-- Every output wire of an and gate of `C` with no input wires is on in the final state of `C`
from every initial condition.

Source: the ATLAS roadmap page *Fuse circuits*, in its remark on gates with no input wires; the
proof is derived here. -/
theorem output_subset_finalState_of_input_eq_empty {a : AndGate W} (ha : a ∈ C.andGates)
    (h : a.input = ∅) (S₀ : Set W) : a.output ⊆ C.finalState S₀ := by
  intro w hw
  rw [← (C.isLeast_finalState S₀).1.2]
  exact C.mem_step.2 (Or.inr (Or.inl ⟨a, ha, by simp [h], hw⟩))

/-- An or gate with no input wires never acts: removing it from the or gates of `C` leaves the
one-step map unchanged.

Source: the ATLAS roadmap page *Fuse circuits*, in its remark on gates with no input wires; the
proof is derived here. -/
theorem step_removeOrGate_of_input_eq_empty {o : OrGate W} (h : o.input = ∅) :
    (⟨C.andGates, C.orGates \ {o}⟩ : FuseCircuit W).step = C.step := by
  funext S
  ext w
  rw [mem_step, mem_step]
  constructor
  · rintro (hw | hw | ⟨o', ho', hne, hw⟩)
    · exact Or.inl hw
    · exact Or.inr (Or.inl hw)
    · exact Or.inr (Or.inr ⟨o', ((Set.mem_sdiff _).1 ho').1, hne, hw⟩)
  · rintro (hw | hw | ⟨o', ho', hne, hw⟩)
    · exact Or.inl hw
    · exact Or.inr (Or.inl hw)
    · refine Or.inr (Or.inr ⟨o', (Set.mem_sdiff _).2 ⟨ho', fun hmem => ?_⟩, hne, hw⟩)
      rw [Set.mem_singleton_iff] at hmem
      subst hmem
      simp [h] at hne

end FuseCircuit

end Cslib.AbelianSandpileWanted
