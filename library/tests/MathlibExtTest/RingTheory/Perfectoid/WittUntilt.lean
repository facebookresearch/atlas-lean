/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Perfectoid.WittUntilt

/-!
# Tests for the quotient of Witt vectors by a distinguished element

The quotient of the Witt vectors by `p` kills `p` and, over a perfect ring of characteristic `p`,
divisibility by a Teichmüller representative in it is divisibility of the zeroth coefficient.
-/

public section

namespace MathlibExtTest.RingTheory.Perfectoid.WittUntilt

open WittVector MathlibExt.RingTheory.Perfectoid.WittUntilt.Internal

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]

example : Untilt.mk (p : WittVector p A) p = 0 :=
  Untilt.mk_eq_zero_iff.mpr dvd_rfl

example [CharP A p] [PerfectRing A p] (ϖ : A) (x : WittVector p A) :
    Untilt.mk (p : WittVector p A) (teichmuller p ϖ) ∣ Untilt.mk (p : WittVector p A) x ↔
      ϖ ∣ x.coeff 0 :=
  mk_teichmuller_dvd_mk_iff (z := 0) (by rw [mul_zero, add_zero]) x

end MathlibExtTest.RingTheory.Perfectoid.WittUntilt
