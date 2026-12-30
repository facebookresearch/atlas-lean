/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.RawArithmetic

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open Cslib.Complexity.PolynomialEncoding

example : RawTest (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1 ⊓ q.2 = q.1) :=
  RawTest.eqPair (RawTest.lower PolyRaw.fst PolyRaw.snd) PolyRaw.fst

example : RawTest (fun n : ℕ => n ≤ 7) :=
  RawTest.leNat PolyRaw.id (PolyRaw.const _)

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
