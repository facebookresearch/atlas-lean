/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.ShortWeierstrassTraceFamilies

open MetaMathlibExt WeierstrassCurve.Affine

local instance swtfInst2 : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance swtfInst3 : Fact (Nat.Prime 7) := ⟨by decide⟩

-- In particular a nonsingular short model with ten points exists.
example : ∃ q : ZMod 5 × ZMod 5, -4*q.1^3-27*q.2^2≠0 ∧
    Nat.card (Point (⟨0,0,0,q.1,q.2⟩ : WeierstrassCurve (ZMod 5)))=10 := by
  have h := short_weierstrass_point_spectrum_five.2.1
  have hh : 10 ∈ Finset.Icc (2:ℕ) 10 := by decide
  rw [← h] at hh
  obtain ⟨q,hq,hn⟩ := Finset.mem_image.mp hh
  exact ⟨q,(Finset.mem_filter.mp hq).2,hn⟩

-- The fixed-discriminant trace sum vanishes in the fiber D = 2 over F₇.
example : let S := {q : ZMod 7 × ZMod 7 // -4*q.1^3-27*q.2^2=2}
    ∑ q : S, frobeniusTrace (⟨0,0,0,q.val.1,q.val.2⟩ : WeierstrassCurve (ZMod 7)) = 0 :=
  short_weierstrass_fixed_discriminant_trace_cancellation (by decide) (by decide) 2 (by decide)
