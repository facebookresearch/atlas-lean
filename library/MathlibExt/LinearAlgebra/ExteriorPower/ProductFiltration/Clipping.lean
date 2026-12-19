/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.ProductFiltration
public import Mathlib.Algebra.DirectSum.Module

/-!
# Clipping the actual mixed exterior-power coordinates

The native exterior-product decomposition is a direct sum of complementary
weights. Clipping at q retains the summands with first weight at least q
and sends all other summands to zero. The resulting linear map fixes exactly
the existing filtration stage, giving the original triangular-map proof its
missing reconstruction operation.
-/

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

universe u v w

namespace exteriorPower.ProductFiltration

variable (R : Type u) [CommRing R]
  (M : Type v) [AddCommGroup M] [Module R M]
  (N : Type w) [AddCommGroup N] [Module R N]

/-- **The actual mixed-weight clipping map retains first weights at least the stage.**
Let \(R\) be a commutative ring, \(M,N\) be \(R\)-modules in independent
universes, and \(m,q\in\mathbb N\). On the native product-piece direct sum
\[
 \bigoplus_{i+j=m}\Lambda_R^i M\otimes_R\Lambda_R^j N,
\]
the linear endomorphism \(C_q\) is identity on the summand of first weight
\(i\ge q\) and zero on the summands of first weight \(i<q\). Native
DirectSum.lmap constructs the map from these actual summand coefficients.

Source: derived here.
-/
def clip (m q : ℕ) :
    exteriorPower.productPieces R M N m →ₗ[R] exteriorPower.productPieces R M N m :=
  DirectSum.lmap (fun p : Index m =>
    if q ≤ p.val.1 then LinearMap.id (R := R) (M := Piece R M N m p) else 0)

/-- **Clipping an actual mixed summand is its retained-or-zero generator.**
Let \(R\) be a commutative ring, \(M,N\) be \(R\)-modules,
\(m,q\in\mathbb N\), \(p=(i,j)\) with \(i+j=m\), and
\(t\in\Lambda_R^i M\otimes_R\Lambda_R^j N\). The actual clipping map satisfies
\[
 C_q(\operatorname{lof}_p t)=
 \begin{cases}\operatorname{lof}_p t,&q\le i,\\0,&i<q.\end{cases}
\]
The native direct-sum generator law applies to the selected identity or
zero coefficient, preserving the original summand and its order.

Source: derived here.
-/
theorem clip_of (m q : ℕ) (p : Index m) (t : Piece R M N m p) :
    clip R M N m q (DirectSum.lof R (Index m) (Piece R M N m) p t) =
      if q ≤ p.val.1 then DirectSum.lof R (Index m) (Piece R M N m) p t else 0 := by
  classical
  unfold clip
  rw [DirectSum.lmap_lof]
  split_ifs <;> simp only [LinearMap.id_apply, LinearMap.zero_apply, map_zero]

/-- **Clipping fixes the original coordinates of every filtration-stage element.**
Let \(R\) be a commutative ring, \(M,N\) be \(R\)-modules,
\(m,q\in\mathbb N\), and \(z\in F_m^q(M,N)\), where the existing stage is
defined by zero coordinates at all first weights below \(q\).
For the native exterior-product equivalence \(e_m\),
\[
 C_q(e_m(z))=e_m(z).
\]
Each retained coordinate is unchanged, and every discarded coordinate is
already zero by the original stage condition. Native direct-sum component
extensionality therefore recovers the actual product decomposition.

Source: derived here.
-/
theorem clip_equiv_of_mem (m q : ℕ) (z : ⋀[R]^m (M × N))
    (hz : z ∈ filtration R M N m q) :
    clip R M N m q (exteriorPower.productEquiv R M N m z) =
      exteriorPower.productEquiv R M N m z := by
  classical
  apply DirectSum.ext_component R
  intro p
  change (if q ≤ p.val.1 then LinearMap.id (R := R) (M := Piece R M N m p) else 0)
      ((exteriorPower.productEquiv R M N m z) p) =
    (exteriorPower.productEquiv R M N m z) p
  by_cases hp : q ≤ p.val.1
  · simp only [if_pos hp, LinearMap.id_apply]
  · have hp' : p.val.1 < q := Nat.lt_of_not_ge hp
    have hzero := hz p hp'
    change (exteriorPower.productEquiv R M N m z) p = 0 at hzero
    simp only [if_neg hp, LinearMap.zero_apply, hzero]

end exteriorPower.ProductFiltration

