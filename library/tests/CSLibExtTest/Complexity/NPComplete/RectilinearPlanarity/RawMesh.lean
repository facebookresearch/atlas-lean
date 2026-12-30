/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.RawMesh

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open Cslib.Complexity.PolynomialEncoding

example (m : Mesh) : PolyRaw (fun _ : ℕ => m.linkList) :=
  rawLinks (m := fun _ => m) (PolyRaw.const _) (PolyRaw.const _)
    (Polynomial.C (m.w + m.h + 1)) (by simp only [Polynomial.eval_C]; intro; omega)

example : PolyRaw (fun k : ℕ => (Mesh.mk 1 1 (by decide) (by decide)).emit (fun _ => k)) :=
  rawEmit (m := fun _ => ⟨1,1,by decide,by decide⟩) (k := fun k _ => k)
    (PolyRaw.const _) (PolyRaw.const _) (PolyRaw.const _) PolyRaw.fst

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
