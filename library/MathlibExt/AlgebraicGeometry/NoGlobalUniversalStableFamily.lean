/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Int.GCD
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.UniversalBundleObstructionPencil

@[expose] public section

/-!
# The noncoprime universal stable-bundle obstruction

The first proofs of this nonexistence theorem are due to P. E. Newstead (1973),
*A non-existence theorem for families of stable bundles*, and S. Ramanan (1973),
*The moduli spaces of vector bundles over an algebraic curve*. This formalisation makes no claim
of independence or priority.

Authors: P. E. Newstead; S. Ramanan; I. Biswas, L. Brambila-Paz,
P. E. Newstead.

Sources: Newstead, *A non-existence theorem for families of stable
bundles*, J. London Math. Soc. 6 (1973), 259--266; Ramanan, *The moduli
spaces of vector bundles over an algebraic curve*, Math. Ann. 200
(1973), 69--84.
The obstruction and the projective universal replacement are stated
explicitly in the Introduction and §2 of Biswas--Brambila-Paz--Newstead,
arXiv:0805.4131v3.
-/

open _root_.MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal

namespace WantedExt.AlgebraicGeometry.UniversalBundleObstruction

open CategoryTheory _root_.AlgebraicGeometry
open _root_.MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open _root_.MathlibExt.AlgebraicGeometry.UniversalBundleObstruction

/-- **No universal stable family when rank and degree are not coprime.** Let $C$ be a smooth proper
integral curve over $\mathbb{C}$ of genus at least $3$, and let $r > 0$ and $d$ be integers with
$\gcd(r, d) > 1$. Then there is no global universal stable family of rank $r$ and degree $d$
(`GlobalUniversalStableFamily`): no separated $\mathbb{C}$-scheme $M$ with a stable family
$\mathcal{U}$ on $C \times M$ such that every stable family of rank $r$ and degree $d$ over a base
$T$ of finite type over $\mathbb{C}$ is, up to twisting by a line bundle pulled back from $T$, the
pullback of $\mathcal{U}$ along a unique map $T \to M$. -/
public theorem noGlobalUniversalStableFamily
    (C : Over (Spec (.of ℂ))) [IsProperCurve C.hom]
    [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left]
    (hgenus : 3 ≤ genus C.hom) (r : ℕ) (hr : 0 < r) (d : ℤ)
    (noncoprime : 1 < Nat.gcd r d.natAbs) :
    ¬ Nonempty (GlobalUniversalStableFamily C r hr d) := by
  obtain ⟨F⟩ := nonempty_cyclic_of_gcd C hgenus r hr d noncoprime
  exact F.not_nonempty_globalUniversalStableFamily

end WantedExt.AlgebraicGeometry.UniversalBundleObstruction
