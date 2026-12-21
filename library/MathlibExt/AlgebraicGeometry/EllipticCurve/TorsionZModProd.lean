/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.TorsionCardinality
public import MathlibExt.GroupTheory.FiniteAbelian.TorsionBySquare

/-!
# Prime-to-characteristic torsion of an elliptic curve over an algebraically closed field

Let `W` be an elliptic curve over a field `F`, let `K` be an algebraically closed field over `F`
and let `n` be a natural number with `n ≠ 0` in `K`. The `n`-torsion subgroup `W(K)[n]` is
isomorphic to `ℤ/n × ℤ/n` (`WeierstrassCurve.nonempty_zmod_prod_addEquiv_torsionBy`).

This follows from `#W(K)[d] = d²` for every `d ∣ n`
(`WeierstrassCurve.card_torsion_of_isAlgClosed`, as `d ≠ 0` in `K`) and the group-theoretic
`AddCommGroup.nonempty_zmod_prod_addEquiv_torsionBy_of_card_torsionBy_eq_sq`.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009,
  Corollary III.6.4(b) (cited as stated).
-/

@[expose] public section

namespace WeierstrassCurve

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [IsAlgClosed K] [DecidableEq K]
  (W : WeierstrassCurve F) [W.IsElliptic]

/-- **Prime-to-characteristic torsion over an algebraically closed field.** Let `W` be an
elliptic curve over a field `F`, `K` an algebraically closed field over `F` and `n` a natural number
with `n ≠ 0` in `K`. Then the `n`-torsion subgroup `W(K)[n]` of the group of `K`-points of `W` is
isomorphic to `ℤ/n × ℤ/n`. -/
theorem nonempty_zmod_prod_addEquiv_torsionBy {n : ℕ} (hn : (n : K) ≠ 0) :
    Nonempty (ZMod n × ZMod n ≃+
      Submodule.torsionBy ℤ (Affine.baseChange W K).Point (n : ℤ)) := by
  refine AddCommGroup.nonempty_zmod_prod_addEquiv_torsionBy_of_card_torsionBy_eq_sq
    (fun h => hn (by rw [h, Nat.cast_zero])) fun d hd => ?_
  exact card_torsion_of_isAlgClosed W (ne_zero_of_dvd_ne_zero hn (Nat.cast_dvd_cast hd))

end WeierstrassCurve
