/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Sort
import Mathlib.Order.Extension.Linear

/-!
# Numbering the strong components of a finite relation

The set of predecessors in the reachability preorder determines a strong component. A linear
extension of inclusion on these sets numbers the components compatibly with reachability.
-/

namespace StanleyStembridge.Levels

/-- A finite relation admits a numbering constant exactly on mutual reachability classes and
nondecreasing along every directed path. -/
public theorem exists_component_number {V : Type*} [Finite V] (R : V → V → Prop) :
    ∃ p : V → ℕ, (∀ x y, p x = p y ↔ Relation.ReflTransGen R x y ∧ Relation.ReflTransGen R y x) ∧
    ∀ x y, Relation.ReflTransGen R x y → p x ≤ p y := by
  classical
  let enumeration : Fintype V := Fintype.ofFinite V
  let pred (x : V) := Finset.univ.filter fun u => Relation.ReflTransGen R u x
  have hmem {u x : V} : u ∈ pred x ↔ Relation.ReflTransGen R u x := by simp [pred]
  have hle {x y : V} (h : Relation.ReflTransGen R x y) : pred x ⊆ pred y :=
    fun _ hu => hmem.mpr ((hmem.mp hu).trans h)
  let extFinite : Fintype (LinearExtension (Finset V)) := inferInstanceAs (Fintype (Finset V))
  let i := (Fintype.orderIsoFinOfCardEq (LinearExtension (Finset V)) rfl).symm
  let p (x : V) := (i (toLinearExtension (pred x))).val
  refine ⟨p, fun x y => ⟨fun he => ?_, fun ⟨h₁, h₂⟩ => ?_⟩, fun x y h => ?_⟩
  · have hp : pred x = pred y := i.injective (Fin.ext he)
    exact ⟨hmem.mp (hp ▸ hmem.mpr (.refl : Relation.ReflTransGen R x x)),
      hmem.mp (hp ▸ hmem.mpr (.refl : Relation.ReflTransGen R y y))⟩
  · exact congrArg (fun s : Finset V => (i (toLinearExtension s)).val)
      (Finset.Subset.antisymm (hle h₁) (hle h₂))
  · exact i.monotone (toLinearExtension.monotone (hle h))

end StanleyStembridge.Levels
