/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

@[expose] public section

namespace WantedExt.AlgebraicGeometry.WeierstrassOrderFourNormalFormWanted

open Polynomial

open Classical in
/-- **Weierstrass normal form at a point of order four.**
Let $E$ be an elliptic curve over a field $k$ in Weierstrass form, with identity at
infinity. Ellipticity ensures the cubic is nonsingular. The assumption
$\operatorname{char}(k)\ne 2$ permits completing the square by setting
$v=y+(a_1x+a_3)/2$. If $P\in E(k)$ has exact order $4$, its double is a nonidentity
point of order $2$. There is a translation $u=x-r$ that puts $[2]P$ at $(0,0)$
in the coordinates $(u,v)$. Writing $P=(u_4,v_4)$ in these coordinates, one has
$u_4v_4\ne 0$, and the equation is
$$v^2=u^3+\left(\frac{v_4^2}{u_4^2}-2u_4\right)u^2+u_4^2u.$$

Source: D. J. Bernstein and T. Lange, “Faster Addition and Doubling on Elliptic
Curves,” ASIACRYPT 2007, LNCS 4833, pp. 29–50. -/
theorem_wanted exists_normal_form_of_addOrderOf_eq_four
    {k : Type*} [_field : Field k] (_hchar : (2 : k) ≠ 0)
    (E : WeierstrassCurve k) [_elliptic : E.IsElliptic]
    (P : E.toAffine.Point) (_horder : addOrderOf P = 4) :
    ∃ r u₄ v₄ : k,
      let oldY := fun u v : k => v - (E.a₁ * (u + r) + E.a₃) / 2
      let z : Polynomial k := X + C r
      ∃ (h₂ : E.toAffine.Nonsingular r (oldY 0 0))
        (h₄ : E.toAffine.Nonsingular (u₄ + r) (oldY u₄ v₄)),
        (2 : ℕ) • P = .some (x := r) (y := oldY 0 0) h₂ ∧
        P = .some (x := u₄ + r) (y := oldY u₄ v₄) h₄ ∧
        u₄ * v₄ ≠ 0 ∧
        z ^ 3 + C E.a₂ * z ^ 2 + C E.a₄ * z + C E.a₆ +
            (C ((2 : k)⁻¹) * (C E.a₁ * z + C E.a₃)) ^ 2 =
          X ^ 3 + C (v₄ ^ 2 / u₄ ^ 2 - 2 * u₄) * X ^ 2 + C (u₄ ^ 2) * X

end WantedExt.AlgebraicGeometry.WeierstrassOrderFourNormalFormWanted
