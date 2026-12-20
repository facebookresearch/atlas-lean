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
`DFinsupp.filterLinearMap` retains precisely the coordinates satisfying
`q ≤ p.val.1`.
-/
abbrev clip (m q : ℕ) :
    exteriorPower.productPieces R M N m →ₗ[R] exteriorPower.productPieces R M N m :=
  DFinsupp.filterLinearMap R (Piece R M N m)
    (fun p : Index m => q ≤ p.val.1)

/-- **Clipping an actual mixed summand is its retained-or-zero generator.**
Let \(R\) be a commutative ring, \(M,N\) be \(R\)-modules,
\(m,q\in\mathbb N\), \(p=(i,j)\) with \(i+j=m\), and
\(t\in\Lambda_R^i M\otimes_R\Lambda_R^j N\). The actual clipping map satisfies
\[
 C_q(\operatorname{lof}_p t)=
 \begin{cases}\operatorname{lof}_p t,&q\le i,\\0,&i<q.\end{cases}
\]
This is the generator rule `DFinsupp.filter_single` for the condition
`q ≤ p.val.1`.
-/
theorem clip_of (m q : ℕ) (p : Index m) (t : Piece R M N m p) :
    clip R M N m q (DirectSum.lof R (Index m) (Piece R M N m) p t) =
      if q ≤ p.val.1 then DirectSum.lof R (Index m) (Piece R M N m) p t else 0 := by
  classical
  change (DFinsupp.single p t).filter (fun p : Index m => q ≤ p.val.1) =
    if q ≤ p.val.1 then DFinsupp.single p t else 0
  exact DFinsupp.filter_single (fun p : Index m => q ≤ p.val.1) p t


end exteriorPower.ProductFiltration

