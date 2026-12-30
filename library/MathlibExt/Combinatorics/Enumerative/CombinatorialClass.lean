/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.PNat.Notation

/-! # Combinatorial classes with finite size layers, and their parameters -/

namespace MetaMathlibExt

universe u

/-- **Combinatorial class.** The objects form an at most countable type `Obj`, and `size` assigns
an object a natural number. For every natural number `n`, the size-`n` layer, consisting of
those objects `x` with `size x = n`, is finite.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University
Press, 2009, Definition I.1, p. 16. -/
public structure CombinatorialClass where
  Obj : Type u
  countable_obj : Countable Obj
  size : Obj → ℕ
  finite_layer : ∀ n : ℕ, Finite {x : Obj // size x = n}

/-- **Vector of parameters on a combinatorial class.** Let `X` be a combinatorial class: an at most
countable type of objects, each with a natural-number size, and finitely many objects of each size.
Let `d` be a positive integer. A vector of `d` parameters on `X` is a map `ξ` that sends each object
`x` of `X` to a `d`-tuple of natural numbers; its coordinate `ξ x i`, for `i : Fin d`, is the value
at `x` of the `i`-th parameter. Every such map is allowed: the size map of `X` is separate data, and
`ξ` need not be related to it. A vector with `d = 1` is a scalar parameter.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (Definition III.2, p. 156, and
Definition III.3, p. 163)][flajolet2009analytic] (not read; unverified). -/
public abbrev CombinatorialClass.ParameterVector (X : CombinatorialClass.{u}) (d : ℕ+) : Type u :=
  X.Obj → Fin d → ℕ

end MetaMathlibExt
