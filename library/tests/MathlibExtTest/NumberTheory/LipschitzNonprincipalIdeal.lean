/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LipschitzNonprincipalIdeal

#print axioms Quaternion.lipschitz_same_parity_nonprincipal

example (q : Quaternion ℤ) (hi : q.imI % 2 = 1) (hr : q.re % 2 = 0) :
    ¬ ∃ u v : Quaternion ℤ, q = 2*u + (⟨1,1,1,1⟩ : Quaternion ℤ)*v := by
  intro h
  have hh := (Quaternion.lipschitz_same_parity_nonprincipal.1 q).2 h
  exact (by omega : q.imI % 2 ≠ q.re % 2) hh.1
