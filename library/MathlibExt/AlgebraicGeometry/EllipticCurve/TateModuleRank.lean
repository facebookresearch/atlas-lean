/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.TorsionCardinality
public import MathlibExt.NumberTheory.Padics.TateModule

/-!
# The ℓ-adic Tate module of an elliptic curve away from the characteristic

Let `W` be an elliptic curve over a field `F`, let `K` be an algebraically closed field over `F`
and let `ℓ` be a prime with `ℓ ≠ 0` in `K`. The `ℓ`-adic Tate module `TateModule ℓ W(K)` of the
group of `K`-points of `W` is a free `ℤ_[ℓ]`-module of rank `2`
(`WeierstrassCurve.nonempty_basis_tateModule`, `WeierstrassCurve.free_tateModule`,
`WeierstrassCurve.finite_tateModule`, `WeierstrassCurve.finrank_tateModule`), and the rational
Tate module `ℚ_[ℓ] ⊗[ℤ_[ℓ]] TateModule ℓ W(K)` has dimension `2` over `ℚ_[ℓ]`
(`WeierstrassCurve.finrank_rationalTateModule`).

These follow from `#W(K)[ℓ ^ n] = (ℓ ^ n) ^ 2` for every `n`
(`WeierstrassCurve.card_torsion_of_isAlgClosed`, as `ℓ ^ n ≠ 0` in `K`) and the structure of
Tate modules with these torsion counts
(`TateModule.nonempty_basis_of_natCard_torsionBy_pow_eq`,
`TateModule.finite_free_finrank_eq_of_natCard_torsionBy_pow_eq`).

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009,
  Proposition III.7.1(a) (cited as stated).
-/

@[expose] public section

namespace WeierstrassCurve

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [IsAlgClosed K] [DecidableEq K]
  (W : WeierstrassCurve F) [W.IsElliptic] (ℓ : ℕ)

/-- For an elliptic curve `W` over a field `F`, an algebraically closed field `K` over `F` (with
decidable equality) and a natural number `ℓ` with `ℓ ≠ 0` in `K`, the `ℓ ^ n`-torsion subgroup of
the group of `K`-points of `W` has `(ℓ ^ n) ^ 2` elements for every `n`. -/
private theorem natCard_torsionBy_pow (hℓ : (ℓ : K) ≠ 0) (n : ℕ) :
    Nat.card (Submodule.torsionBy ℤ (Affine.baseChange W K).Point ((ℓ ^ n : ℕ) : ℤ)) =
      (ℓ ^ n) ^ 2 :=
  card_torsion_of_isAlgClosed W (by rw [Nat.cast_pow]; exact pow_ne_zero n hℓ)

variable [Fact ℓ.Prime]

/-- **The Tate module of an elliptic curve away from the characteristic is ℤ_ℓ × ℤ_ℓ.** Let `W`
be an elliptic curve over a field `F` (`W.IsElliptic`), `K` an algebraically closed field over `F`
(with decidable equality) and `ℓ` a prime (`Fact ℓ.Prime`) with `ℓ ≠ 0` in `K`. Then the `ℓ`-adic
Tate module of the group of `K`-points of `W` has a `ℤ_[ℓ]`-basis indexed by `Fin 2`.

Source: J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009,
Proposition III.7.1(a). -/
theorem nonempty_basis_tateModule (hℓ : (ℓ : K) ≠ 0) :
    Nonempty (Module.Basis (Fin 2) ℤ_[ℓ] (TateModule ℓ (Affine.baseChange W K).Point)) :=
  TateModule.nonempty_basis_of_natCard_torsionBy_pow_eq ℓ _ 2 (natCard_torsionBy_pow W ℓ hℓ)

/-- Let `W` be an elliptic curve over a field `F` (`W.IsElliptic`), `K` an algebraically closed
field over `F` (with decidable equality) and `ℓ` a prime (`Fact ℓ.Prime`) with `ℓ ≠ 0` in `K`.
Then the `ℓ`-adic Tate module of the group of `K`-points of `W` is a free `ℤ_[ℓ]`-module. -/
theorem free_tateModule (hℓ : (ℓ : K) ≠ 0) :
    Module.Free ℤ_[ℓ] (TateModule ℓ (Affine.baseChange W K).Point) :=
  (TateModule.finite_free_finrank_eq_of_natCard_torsionBy_pow_eq ℓ _ 2
    (natCard_torsionBy_pow W ℓ hℓ)).2.1

/-- Let `W` be an elliptic curve over a field `F` (`W.IsElliptic`), `K` an algebraically closed
field over `F` (with decidable equality) and `ℓ` a prime (`Fact ℓ.Prime`) with `ℓ ≠ 0` in `K`.
Then the `ℓ`-adic Tate module of the group of `K`-points of `W` is a finitely generated
`ℤ_[ℓ]`-module. -/
theorem finite_tateModule (hℓ : (ℓ : K) ≠ 0) :
    Module.Finite ℤ_[ℓ] (TateModule ℓ (Affine.baseChange W K).Point) :=
  (TateModule.finite_free_finrank_eq_of_natCard_torsionBy_pow_eq ℓ _ 2
    (natCard_torsionBy_pow W ℓ hℓ)).1

/-- Let `W` be an elliptic curve over a field `F` (`W.IsElliptic`), `K` an algebraically closed
field over `F` (with decidable equality) and `ℓ` a prime (`Fact ℓ.Prime`) with `ℓ ≠ 0` in `K`.
Then the `ℓ`-adic Tate module of the group of `K`-points of `W` has rank `2` over `ℤ_[ℓ]`. -/
theorem finrank_tateModule (hℓ : (ℓ : K) ≠ 0) :
    Module.finrank ℤ_[ℓ] (TateModule ℓ (Affine.baseChange W K).Point) = 2 :=
  (TateModule.finite_free_finrank_eq_of_natCard_torsionBy_pow_eq ℓ _ 2
    (natCard_torsionBy_pow W ℓ hℓ)).2.2.1

/-- Let `W` be an elliptic curve over a field `F` (`W.IsElliptic`), `K` an algebraically closed
field over `F` (with decidable equality) and `ℓ` a prime (`Fact ℓ.Prime`) with `ℓ ≠ 0` in `K`.
Then the rational Tate module `ℚ_[ℓ] ⊗[ℤ_[ℓ]] TateModule ℓ W(K)` of the group of `K`-points of
`W` has dimension `2` over `ℚ_[ℓ]`. -/
theorem finrank_rationalTateModule (hℓ : (ℓ : K) ≠ 0) :
    Module.finrank ℚ_[ℓ] (TateModule.RationalTateModule ℓ (Affine.baseChange W K).Point) = 2 :=
  (TateModule.finite_free_finrank_eq_of_natCard_torsionBy_pow_eq ℓ _ 2
    (natCard_torsionBy_pow W ℓ hℓ)).2.2.2

end WeierstrassCurve
