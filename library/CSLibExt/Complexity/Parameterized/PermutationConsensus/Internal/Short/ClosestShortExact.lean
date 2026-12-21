/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortComplete
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortOuterEnvelope

@[expose] public section

/-! # The exact short-block case on raw input -/

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.ClosestShortRoot

noncomputable def completeShort : OuterReturn Outer.Workspace Outer.Labels :=
  Outer.returnContract _ 4 fun x xs d =>
    Cslib.Complexity.ClosestShortOuter.concrete_root_time_le x xs d

/- The short-block closest-permutation language has the required finite multitape machine,
with a polynomial input factor and the parameter-dependent running time. -/
theorem closest_shortBlock_time :
    ∃ (k states c : ℕ) (p : Polynomial ℕ) (tm : _root_.Turing.MultiTapeTM k Bool (Fin states)),
      ∀ w, let d := ((bitDecode (α := Instance) w).map Prod.snd).getD 0
        tm.Computes w [language (.moves .shortBlock) .closest none w] ∧
          tm.RunsInTime w (p.eval w.length * (d+2)^(c*(d+1))) :=
  Cslib.Complexity.ClosestAssembly.closest_time_of_search .shortBlock (namedSearch
    completeShort).toSearch

end Cslib.Complexity.PermutationConsensus.ClosestSearch
