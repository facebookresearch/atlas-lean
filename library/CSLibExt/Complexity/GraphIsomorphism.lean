/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphIsomorphismWithRestrictionsDefs

/-! # Graph isomorphism as the case with no forbidden pairs -/

@[expose] public section

namespace Cslib.Complexity

open MetaMathlibExt.BitstringEncoding (bitDecode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.GraphIsomorphismWithRestrictions

/-- **Graph isomorphism (GI).** A bitstring must decode to a vertex count `n` and two edge
lists for simple undirected graphs on `Fin n`. Each edge occurs once, in either orientation;
loops and out-of-range endpoints are invalid. Accept precisely when the graphs are isomorphic,
with no restriction on the vertex bijection. -/
noncomputable def simpleGraphIsoDec : DecisionProblem := fun x =>
  match bitDecode (α := ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) x with
  | some (n, E, F) =>
    graphIsomorphismWithRestrictionsDec (bitEncode (n, E, F, ([] : List (ℕ × ℕ))))
  | none => false

end Cslib.Complexity
