/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Transduction.Sites

/-!
# Port counts for translated sites
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Transduction

example (v w x : Z) (b : ℕ) :
    ((points b (place x ⟨v, w, .terminal⟩)).map code).length = 2 := rfl

example (v w x y : Z) (b : ℕ) :
    ((points b (place x ⟨v, w, .bend y⟩)).map code).length = 4 := rfl

example (v w x y z : Z) (b : ℕ) :
    ((points b (place x ⟨v, w, .corner y z⟩)).map code).length = 6 := rfl

example (v : Z) : Cslib.Complexity.PolynomialEncoding.PolyRaw
    (fun b : ℕ => (points b (place ((b : ℤ), 0) ⟨v, v, .terminal⟩)).map code) :=
  siteTime (x := fun b : ℕ => ((b : ℤ), 0)) .id ⟨.cast .id, .const _⟩ _

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Transduction
