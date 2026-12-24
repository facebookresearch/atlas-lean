/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.CayleyExpander.SymmFamily

@[expose] public section

/-!
# Tests for symmetric families of group elements

The adjacency operator on constants, inverse pairs of a non-identity element, and the trivial
bound `HasBound |ι|`.
-/

open MathlibExt.Combinatorics.CayleyExpander

namespace MathlibExtTest.Combinatorics.SimpleGraph.CayleyExpander.SymmFamily

/-- Without the mean-zero hypothesis no bound below `|ι|` can hold, since `op` maps the constant
function `1` to the constant `|ι|`. -/
example {G ι : Type} [Group G] [Fintype ι] (S : SymmFamily G ι) :
    S.op (fun _ => (1 : ℝ)) = fun _ => (Fintype.card ι : ℝ) := by
  funext g
  simp [SymmFamily.op]

/-- Inverse pairs of a non-identity element carry no identity label. -/
example (n : ℕ) : (pairFamily (Equiv.swap (0 : Fin 3) 1) n).NeOne :=
  pairFamily_neOne (by decide) n

/-- Every family satisfies the trivial bound `HasBound |ι|`. -/
example (n : ℕ) : (pairFamily (Equiv.swap (0 : Fin 3) 1) n).HasBound (n * 2) := by
  simpa using (pairFamily (Equiv.swap (0 : Fin 3) 1) n).hasBound_card

end MathlibExtTest.Combinatorics.SimpleGraph.CayleyExpander.SymmFamily

end
