/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import PhyslibExt.FluidDynamics.ToyVesselLoading

/-! # Prefix sums for the mass and vertical moment of a loaded vessel -/

namespace WantedExt.Physics

/-- Let the hull have mass `M_h > 0` at height `z_h`. Write `n` for the length of the list
`payloads` of pairs `(m, z)` with `m ≥ 0`. All heights are signed and use the same datum.

For `k : Fin (n + 1)`, the accumulator `(M_k, S_k)` of `loading_record_mass_and_moment`
is a left fold over `payloads.take k.val`. It starts with the hull's mass and first vertical
moment `(M_h, M_h * z_h)`. In list order, each payload `(m, z)` adds `m` to the mass and
`m * z` to the moment.

After these `k` steps, `M_k` equals `M_h` plus the sum of the first `k` payload masses, and
`S_k` equals `M_h * z_h` plus the sum of the products `m * z` for those same entries.
Both `M_h ≤ M_k` and `0 < M_k` hold, including for the empty prefix `k = 0`.

Source: [W. Moebs, S. J. Ling and J. Sanny, *University Physics Volume 1*
(§9.6, Eqs. (9.19) and (9.32))][moebs2016universityPhysics1] for total mass and the numerator
of the vertical center-of-mass coordinate. The source does not prove the list-fold invariant. -/
public theorem_wanted loading_record_prefix_invariant (M_h z_h : ℝ) (hHull : 0 < M_h)
    (payloads : List (ℝ × ℝ)) (hPayloads : ∀ p ∈ payloads, 0 ≤ p.1)
    (k : Fin (payloads.length + 1)) :
    let acc := (loading_record_mass_and_moment M_h z_h hHull payloads hPayloads).val.1 k
    let entries := payloads.take k.val
    acc = (M_h + (entries.map Prod.fst).sum,
      M_h * z_h + (entries.map fun p => p.1 * p.2).sum) ∧
    M_h ≤ acc.1 ∧ 0 < acc.1

end WantedExt.Physics
