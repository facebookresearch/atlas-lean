/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.CombinatorialClass
public import Mathlib.Data.Set.Image
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Set.Finite.Basic

/-! # Disjoint sums of combinatorial classes -/

@[expose] public section

open MetaMathlibExt Set

namespace TaggedSizes

universe u v

variable (X : CombinatorialClass.{u}) (Y : CombinatorialClass.{v})

/-- **Disjoint sum of combinatorial classes.** Take a left copy of the objects of $X$ and
a right copy of the objects of $Y$, keeping the copies distinct even if $X=Y$. Each object
retains its size in the class it came from. `Set.finite_preimage_inl_and_inr` gives
finiteness of each layer from the two original layers.

Source: [Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics* (1st ed., §I.2.1,
p. 25)][flajolet2009analytic] (not read; unverified). -/
def tagged : CombinatorialClass.{max u v} where
  Obj := X.Obj ⊕ Y.Obj
  countable_obj := by
    have := X.countable_obj
    have := Y.countable_obj
    infer_instance
  size := Sum.elim X.size Y.size
  finite_layer n := by
    change {z : X.Obj ⊕ Y.Obj | Sum.elim X.size Y.size z = n}.Finite
    exact finite_preimage_inl_and_inr.mp ⟨X.finite_layer n, Y.finite_layer n⟩

/-- The two copies inherit their sizes by `Sum.elim_inl` and `Sum.elim_inr`, and their
objects are distinct by `Sum.inl_ne_inr`. The size-$n$ layer is the union of the two
tagged images of the original size-$n$ layers by `Set.preimage_sumElim`. -/
lemma rules :
    (∀ x, (tagged X Y).size (Sum.inl x) = X.size x) ∧
    (∀ y, (tagged X Y).size (Sum.inr y) = Y.size y) ∧
    (∀ (x : X.Obj) (y : Y.Obj), (Sum.inl x : X.Obj ⊕ Y.Obj) ≠ Sum.inr y) ∧
    (∀ n, {z : X.Obj ⊕ Y.Obj | (tagged X Y).size z = n} =
      Sum.inl '' {x | X.size x = n} ∪ Sum.inr '' {y | Y.size y = n}) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ Sum.inl_ne_inr,
    fun n ↦ preimage_sumElim {n} X.size Y.size⟩

end TaggedSizes
