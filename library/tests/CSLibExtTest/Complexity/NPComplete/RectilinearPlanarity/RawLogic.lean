/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.RawLogic

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open Cslib.Complexity.PolynomialEncoding

example {p : ℕ → Prop} (h : RawTest p) : RawTest (fun n => ¬ p n ∨ p n) :=
  h.neg.either h

example {p : List ℕ → ℕ → Prop} (h : RawTest (fun x : List ℕ × ℕ => p x.1 x.2)) :
    RawTest (fun l => ∃ n ∈ l, p l n) :=
  RawTest.some (R := p) PolyRaw.id h

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
