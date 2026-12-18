/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.IsogenyComp

/-!
# Isogenies on points: the point map, the kernel, separability and the dual

Let `W₁` and `W₂` be elliptic curves over a field `F` and let `φ : W₁ → W₂` be an isogeny in the
sense of `WeierstrassCurve.Isogeny`: a point `(f, g)` of `W₂` over the function field `F(W₁)` that
sends the origin `O` of `W₁` to the origin of `W₂`, or `0` for the zero isogeny, the constant map
with value `O`. A nonzero `WeierstrassCurve.Isogeny` is a non-constant one: a constant affine
point fails the pole condition at `O`. This file defines:

* `WeierstrassCurve.Affine.HasValueAt`: `(a, b)` is a point of `W` and a function `h ∈ F(W)` is
  regular there with value `c`, that is, `h = u / v` for polynomials `u` and `v` with
  `v(a, b) ≠ 0` and `u(a, b) = c v(a, b)` (the class of `v` in `F(W)` is nonzero, as `v` does not
  vanish at the point `(a, b)` of `W`).
* `WeierstrassCurve.Isogeny.MapsPoint` and `WeierstrassCurve.Isogeny.pointMap`: the map
  `W₁(F) → W₂(F)` of `φ`. It sends `O` to `O` and, when `φ = 0`, every point to `O`; for `φ ≠ 0`
  it sends an affine point `P` to `(f(P), g(P))` when `f` and `g` are regular at `P`, and to `O`
  otherwise.
* `WeierstrassCurve.Isogeny.kernel`: `ker φ = {P ∈ W₁(F) | φ(P) = O}`.
* `WeierstrassCurve.Isogeny.IsSeparable`: `φ ≠ 0` and `F(W₁)` is separable over the image
  `φ^* F(W₂)` of the pullback `WeierstrassCurve.Isogeny.pullback`.
* `WeierstrassCurve.Isogeny.IsDual`: `ψ ∘ φ = [deg φ]` as rational maps, for `ψ : W₂ → W₁`, with
  the composite `WeierstrassCurve.Isogeny.comp` and the rational map
  `WeierstrassCurve.Isogeny.zsmulPoint` of multiplication by an integer.

The relation `MapsPoint` is meant as the map on points of the morphism that the rational map
`(f, g)` defines: a rational map between elliptic curves is a morphism (Steven D. Galbraith,
*Mathematics of Public Key Cryptography*, extended and corrected version 2.0 of Chapter 9,
author's copy, proof of Corollary 9.2.3, p. 168, which refers to its Lemma 7.3.6). Its reading
of that morphism as `P ↦ (f(P), g(P))` where `f` and `g` are regular, and as `O` elsewhere, is
this file's encoding; this file does not prove that it agrees with the morphism.

## Main results

* `WeierstrassCurve.Affine.HasValueAt.unique`: at a point of the curve, a function has at most one
  value.
* `WeierstrassCurve.Isogeny.exists_mapsPoint` and `WeierstrassCurve.Isogeny.MapsPoint.unique`:
  every point has exactly one image under an isogeny, which `pointMap` returns
  (`WeierstrassCurve.Isogeny.pointMap_eq_iff`).
* `WeierstrassCurve.Isogeny.pointMap_id` and `WeierstrassCurve.Isogeny.zero_pointMap`: the identity
  isogeny is the identity on points, and the zero isogeny sends every point to `O`.

## Proof

If `h [v] = [u]` and `h [v'] = [u']` in `F(W)`, then `u v' - u' v` vanishes in the coordinate ring,
so it is a multiple of the Weierstrass polynomial and vanishes at every point of the curve: the
values `u(a, b) / v(a, b)` and `u'(a, b) / v'(a, b)` agree. The same evaluation, applied to the
equation of `W₂` satisfied by `(f, g)` after clearing the denominators of `f` and `g`, shows that
`(f(P), g(P))` satisfies the equation of `W₂`, hence is a nonsingular point of the elliptic curve
`W₂`.
-/

@[expose] public noncomputable section

namespace WeierstrassCurve

open Polynomial
open scoped Polynomial.Bivariate

variable {F : Type*} [Field F]

namespace Affine

/-- **The value of a function at an affine point.** Let $W$ be a Weierstrass curve over a field
$F$, let $h$ be an element of its function field $F(W)$, and let $a, b, c \in F$. The function
$h$ has value $c$ at $(a, b)$ when $(a, b)$ is a point of $W$ and $h$ is regular at $(a, b)$ with
value $c$: $(a, b)$ satisfies the Weierstrass equation $W(a, b) = 0$, and there are
polynomials $u, v \in F[X][Y]$ with
$$v(a, b) \ne 0, \qquad h \cdot [v] = [u], \qquad u(a, b) = c \cdot v(a, b),$$
where $[u]$ is the image in $F(W)$ of the class of $u$ in the coordinate ring
$F[X, Y] / (W(X, Y))$ of $W$. For $(a, b)$ off the curve it is false.

Source: derived here. -/
def HasValueAt (W : Affine F) (h : W.FunctionField) (a b c : F) : Prop :=
  W.Equation a b ∧ ∃ u v : F[X][Y], v.evalEval a b ≠ 0 ∧
    h * algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W v) =
      algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W u) ∧
    u.evalEval a b = c * v.evalEval a b

/-- Let $W$ be a Weierstrass curve over a field $F$. A polynomial in $F[X][Y]$ whose class
vanishes in the function field of $W$ vanishes at every point $(a, b)$ of $W$.

Source: derived here. -/
theorem evalEval_eq_zero_of_algebraMap_mk_eq_zero {W : Affine F} {a b : F} (hab : W.Equation a b)
    {T : F[X][Y]}
    (hT : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W T) = 0) :
    T.evalEval a b = 0 := by
  have h0 : CoordinateRing.mk W T = 0 :=
    IsFractionRing.injective W.CoordinateRing W.FunctionField (by rw [hT, map_zero])
  rw [← AdjoinRoot.evalEval_mk (p := W.polynomial) hab T]
  change AdjoinRoot.evalEval hab (CoordinateRing.mk W T) = 0
  rw [h0, map_zero]

/-- **A function has at most one value at a point of the curve.** Let $W$ be a Weierstrass curve
over a field $F$ and $h$ an element of its function field. If $h$ is regular at a point $(a, b)$
of $W$ with values $c$ and $c'$, then $c = c'$.

Source: derived here. -/
theorem HasValueAt.unique {W : Affine F} {h : W.FunctionField} {a b c c' : F}
    (hc : W.HasValueAt h a b c) (hc' : W.HasValueAt h a b c') : c = c' := by
  obtain ⟨hab, u, v, hv, hh, huv⟩ := hc
  obtain ⟨-, u', v', hv', hh', huv'⟩ := hc'
  have hT : algebraMap W.CoordinateRing W.FunctionField
      (CoordinateRing.mk W (u * v' - u' * v)) = 0 := by
    rw [map_sub, map_mul, map_mul, map_sub, map_mul, map_mul, ← hh, ← hh']
    ring
  have h0 := evalEval_eq_zero_of_algebraMap_mk_eq_zero hab hT
  rw [evalEval_sub, evalEval_mul, evalEval_mul, huv, huv'] at h0
  refine mul_right_cancel₀ (mul_ne_zero hv hv') ?_
  linear_combination h0

end Affine

namespace Isogeny

variable {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]

/-- **The image of a point under an isogeny.** Let $\varphi : W_1 \to W_2$ be an isogeny of
elliptic curves over a field $F$, given by the point $(f, g)$ of $W_2$ over the function field
$F(W_1)$, or by $0$ for the zero isogeny. The relation saying that $\varphi$ sends
$P \in W_1(F)$ to $Q \in W_2(F)$ is defined by cases:

* $P = O$: $Q = O$;
* $P = (a, b)$ affine and $Q = O$: $\varphi = 0$, or there are no $c, d \in F$ such that $f$ is
  regular at $P$ with value $c$ and $g$ is regular at $P$ with value $d$, in the sense of the
  value of a function at an affine point defined above;
* $P = (a, b)$ and $Q = (c, d)$ affine: $\varphi \ne 0$, $f$ is regular at $P$ with value
  $f(P) = c$, and $g$ is regular at $P$ with value $g(P) = d$.

Source: derived here, as an encoding of the map on points of an isogeny in Steven D. Galbraith,
*Mathematics of Public Key Cryptography*, Cambridge University Press (2012); extended and corrected
version 2.0 of Chapter 9, author's copy (numbering of the extended version), Definition 9.6.1. -/
def MapsPoint (φ : Isogeny W₁ W₂) : W₁.toAffine.Point → W₂.toAffine.Point → Prop
  | 0, Q => Q = 0
  | .some a b _, 0 =>
    φ = 0 ∨ ¬∃ c d : F, (Affine.baseChange W₁ F).HasValueAt φ.point.xc a b c ∧
      (Affine.baseChange W₁ F).HasValueAt φ.point.yc a b d
  | .some a b _, .some c d _ =>
    φ ≠ 0 ∧ (Affine.baseChange W₁ F).HasValueAt φ.point.xc a b c ∧
      (Affine.baseChange W₁ F).HasValueAt φ.point.yc a b d

/-- If the coordinates $(f, g)$ of a nonzero isogeny $\varphi : W_1 \to W_2$ of elliptic curves
over a field are regular at an affine point of $W_1$ with values $c$ and $d$, then $(c, d)$ is a
nonsingular point of $W_2$.

Source: derived here. -/
theorem nonsingular_of_hasValueAt {φ : Isogeny W₁ W₂} (hφ : φ ≠ 0) {a b c d : F}
    (hc : (Affine.baseChange W₁ F).HasValueAt φ.point.xc a b c)
    (hd : (Affine.baseChange W₁ F).HasValueAt φ.point.yc a b d) :
    W₂.toAffine.Nonsingular c d := by
  rw [← Affine.equation_iff_nonsingular, Affine.equation_iff]
  obtain ⟨hab', u₁, v₁, hv₁, hf, huv₁⟩ := hc
  obtain ⟨-, u₂, v₂, hv₂, hg, huv₂⟩ := hd
  set ι : F[X][Y] →+* (Affine.baseChange W₁ F).FunctionField :=
    (algebraMap (Affine.baseChange W₁ F).CoordinateRing (Affine.baseChange W₁ F).FunctionField).comp
      (Affine.CoordinateRing.mk (Affine.baseChange W₁ F)) with hι
  have hconst : ∀ e : F, algebraMap F (Affine.baseChange W₁ F).FunctionField e = ι (C (C e)) :=
    fun e => by
      rw [hι, RingHom.comp_apply, IsScalarTower.algebraMap_apply F
        (Affine.baseChange W₁ F).CoordinateRing (Affine.baseChange W₁ F).FunctionField]
      rfl
  have heq := (Affine.equation_iff _ _).mp
    (Affine.Point.nonsingular_xc_yc (point_ne_zero hφ)).left
  simp only [Affine.baseChange_a₁, Affine.baseChange_a₂, Affine.baseChange_a₃,
    Affine.baseChange_a₄, Affine.baseChange_a₆, hconst] at heq
  -- clear the denominators of `f` and `g` in the equation of `W₂`
  set T : F[X][Y] := u₂ ^ 2 * v₁ ^ 3 + C (C W₂.a₁) * u₁ * u₂ * v₁ ^ 2 * v₂ +
    C (C W₂.a₃) * u₂ * v₁ ^ 3 * v₂ - (u₁ ^ 3 * v₂ ^ 2 + C (C W₂.a₂) * u₁ ^ 2 * v₁ * v₂ ^ 2 +
      C (C W₂.a₄) * u₁ * v₁ ^ 2 * v₂ ^ 2 + C (C W₂.a₆) * v₁ ^ 3 * v₂ ^ 2) with hT
  have hιT : ι T = 0 := by
    have hf' : ι u₁ = φ.point.xc * ι v₁ := hf.symm
    have hg' : ι u₂ = φ.point.yc * ι v₂ := hg.symm
    rw [hT]
    simp only [map_add, map_sub, map_mul, map_pow, hf', hg']
    linear_combination (ι v₁ ^ 3 * ι v₂ ^ 2) * heq
  have h0 := Affine.evalEval_eq_zero_of_algebraMap_mk_eq_zero hab' hιT
  rw [hT] at h0
  simp only [evalEval_add, evalEval_sub, evalEval_mul, evalEval_pow, evalEval_C, eval_C, huv₁,
    huv₂] at h0
  have hvv : v₁.evalEval a b ^ 3 * v₂.evalEval a b ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 hv₁) (pow_ne_zero 2 hv₂)
  refine mul_left_cancel₀ hvv ?_
  linear_combination h0

/-- **Every point has an image under an isogeny.** For every isogeny $\varphi : W_1 \to W_2$ of
elliptic curves over a field $F$ and every point $P$ of $W_1$ over $F$, there is a point $Q$ of
$W_2$ over $F$ such that $\varphi$ sends $P$ to $Q$, in the sense of the image of a point defined
above.

Source: derived here. -/
theorem exists_mapsPoint (φ : Isogeny W₁ W₂) (P : W₁.toAffine.Point) : ∃ Q, φ.MapsPoint P Q := by
  rcases P with _ | ⟨a, b, _⟩
  · exact ⟨0, rfl⟩
  · by_cases hφ : φ = 0
    · exact ⟨0, Or.inl hφ⟩
    · by_cases hv : ∃ c d : F, (Affine.baseChange W₁ F).HasValueAt φ.point.xc a b c ∧
          (Affine.baseChange W₁ F).HasValueAt φ.point.yc a b d
      · obtain ⟨c, d, hc, hd⟩ := hv
        exact ⟨.some c d (nonsingular_of_hasValueAt hφ hc hd), hφ, hc, hd⟩
      · exact ⟨0, Or.inr hv⟩

/-- **A point has at most one image under an isogeny.** Let $\varphi : W_1 \to W_2$ be an isogeny
of elliptic curves over a field $F$ and $P$ a point of $W_1$ over $F$. If $\varphi$ sends $P$ both
to $Q$ and to $Q'$, in the sense of the image of a point defined above, then $Q = Q'$.

Source: derived here. -/
theorem MapsPoint.unique {φ : Isogeny W₁ W₂} {P : W₁.toAffine.Point} {Q Q' : W₂.toAffine.Point}
    (hQ : φ.MapsPoint P Q) (hQ' : φ.MapsPoint P Q') : Q = Q' := by
  rcases P with _ | ⟨a, b, _⟩
  · exact hQ.trans hQ'.symm
  rcases Q with _ | ⟨c, d, hcd⟩ <;> rcases Q' with _ | ⟨c', d', hcd'⟩
  · rfl
  · obtain ⟨hφ, hc, hd⟩ := hQ'
    rcases hQ with h0 | hn
    · exact absurd h0 hφ
    · exact absurd ⟨c', d', hc, hd⟩ hn
  · obtain ⟨hφ, hc, hd⟩ := hQ
    rcases hQ' with h0 | hn
    · exact absurd h0 hφ
    · exact absurd ⟨c, d, hc, hd⟩ hn
  · obtain ⟨-, hc, hd⟩ := hQ
    obtain ⟨-, hc', hd'⟩ := hQ'
    obtain rfl := Affine.HasValueAt.unique hc hc'
    obtain rfl := Affine.HasValueAt.unique hd hd'
    rfl

/-- **The map on points of an isogeny.** For an isogeny $\varphi : W_1 \to W_2$ of elliptic curves
over a field $F$ and a point $P \in W_1(F)$, the point $\varphi(P)$ is a point $Q \in W_2(F)$ to
which $\varphi$ sends $P$, in the sense of the image of a point defined above, chosen by the axiom
of choice among such points.

Source: derived here, as an encoding of the map on points of an isogeny in Steven D. Galbraith,
*Mathematics of Public Key Cryptography*, Cambridge University Press (2012); extended and corrected
version 2.0 of Chapter 9, author's copy (numbering of the extended version), Definition 9.6.1. -/
def pointMap (φ : Isogeny W₁ W₂) (P : W₁.toAffine.Point) : W₂.toAffine.Point :=
  Classical.choose (φ.exists_mapsPoint P)

theorem mapsPoint_pointMap (φ : Isogeny W₁ W₂) (P : W₁.toAffine.Point) :
    φ.MapsPoint P (φ.pointMap P) :=
  Classical.choose_spec (φ.exists_mapsPoint P)

/-- **The map on points of an isogeny is its image relation.** Let $\varphi : W_1 \to W_2$ be an
isogeny of elliptic curves over a field $F$, let $P \in W_1(F)$ and $Q \in W_2(F)$. Then
$\varphi(P) = Q$ exactly when $\varphi$ sends $P$ to $Q$, in the sense of the image of a point
defined above; that is, for $\varphi$ given by the point $(f, g)$ of $W_2$ over $F(W_1)$:
$\varphi(O) = O$; if $\varphi = 0$, $\varphi(P) = O$; if
$\varphi \ne 0$ and $P = (a, b)$, then $\varphi(P) = (f(P), g(P))$ when $f$ and $g$ are regular
at $P$ with values $f(P)$ and $g(P)$, and $\varphi(P) = O$ otherwise.

Source: derived here. -/
theorem pointMap_eq_iff {φ : Isogeny W₁ W₂} {P : W₁.toAffine.Point} {Q : W₂.toAffine.Point} :
    φ.pointMap P = Q ↔ φ.MapsPoint P Q :=
  ⟨fun h => h ▸ φ.mapsPoint_pointMap P, (φ.mapsPoint_pointMap P).unique⟩

/-- An isogeny sends the origin to the origin.

Source: derived here. -/
@[simp]
theorem pointMap_zero (φ : Isogeny W₁ W₂) : φ.pointMap 0 = 0 :=
  pointMap_eq_iff.mpr rfl

/-- The zero isogeny sends every point to the origin.

Source: derived here. -/
@[simp]
theorem zero_pointMap (P : W₁.toAffine.Point) : (0 : Isogeny W₁ W₂).pointMap P = 0 := by
  refine pointMap_eq_iff.mpr ?_
  rcases P with _ | ⟨a, b, _⟩
  · rfl
  · exact Or.inl rfl

/-- **The identity isogeny is the identity on points.**

Source: derived here. -/
@[simp]
theorem pointMap_id (W : WeierstrassCurve F) [W.IsElliptic] (P : W.toAffine.Point) :
    (id W).pointMap P = P := by
  refine pointMap_eq_iff.mpr ?_
  rcases P with _ | ⟨a, b, hab⟩
  · rfl
  · refine ⟨id_ne_zero W, ⟨hab.left, C X, 1, ?_, ?_, ?_⟩, ⟨hab.left, X, 1, ?_, ?_, ?_⟩⟩
    · simp
    · rw [id_point, Affine.genericPoint, Affine.Point.xc_some, map_one, map_one, mul_one]
      rfl
    · rw [evalEval_C, eval_X, evalEval_one, mul_one]
    · simp
    · rw [id_point, Affine.genericPoint, Affine.Point.yc_some, map_one, map_one, mul_one]
      rfl
    · simp

/-- **The kernel of an isogeny.** For an isogeny $\varphi : W_1 \to W_2$ of elliptic curves over
a field $F$,
$$\ker \varphi = \{P \in W_1(F) \mid \varphi(P) = O\},$$
with $\varphi(P)$ the image of $P$ under the map on points defined above.

Source: Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press
(2012); extended and corrected version 2.0 of Chapter 9, author's copy (numbering of the extended
version), Definition 9.6.1, with the map on points defined above. -/
def kernel (φ : Isogeny W₁ W₂) : Set W₁.toAffine.Point :=
  {P | φ.pointMap P = 0}

theorem mem_kernel {φ : Isogeny W₁ W₂} {P : W₁.toAffine.Point} :
    P ∈ φ.kernel ↔ φ.pointMap P = 0 :=
  Iff.rfl

theorem zero_mem_kernel (φ : Isogeny W₁ W₂) : (0 : W₁.toAffine.Point) ∈ φ.kernel :=
  φ.pointMap_zero

/-- **Separable isogeny.** An isogeny $\varphi : W_1 \to W_2$ of elliptic curves over a field $F$
is separable when $\varphi \ne 0$ and the function field $F(W_1)$ is a separable algebraic
extension of the image $\varphi^* F(W_2)$ of the pullback $\varphi^* : F(W_2) \to F(W_1)$, which
is defined for $\varphi \ne 0$.

Source: Luca De Feo, *Mathematics of Isogeny Based Cryptography*, lecture notes, arXiv:1711.04062v1
(2017), Definition 24, item 2, for separability as separability of the extension of function fields;
Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012);
extended and corrected version 2.0 of Chapter 9, author's copy (numbering of the extended version),
Definition 9.6.1, which defines separability for nonzero isogenies. -/
def IsSeparable (φ : Isogeny W₁ W₂) : Prop :=
  ∃ hφ : φ ≠ 0,
    Algebra.IsSeparable (φ.pullback hφ).fieldRange (Affine.baseChange W₁ F).FunctionField

theorem IsSeparable.ne_zero {φ : Isogeny W₁ W₂} (h : φ.IsSeparable) : φ ≠ 0 :=
  h.fst

/-- **Dual isogeny.** For isogenies $\varphi : W_1 \to W_2$ and $\hat\varphi : W_2 \to W_1$ of
elliptic curves over a field $F$, $\hat\varphi$ is a dual of $\varphi$ when
$$\hat\varphi \circ \varphi = [\deg \varphi]$$
as rational maps $W_1 \to W_1$: the point of $W_1$ over its function field $F(W_1)$ that gives
the composite $\hat\varphi \circ \varphi$ (the point giving $\hat\varphi$, pulled back along
$\varphi^*$, and $0$ when $\varphi = 0$) is the multiple $(\deg \varphi) \cdot (x, y)$ of the
generic point $(x, y)$ of $W_1$ in the group of points of $W_1$ over $F(W_1)$, where
$\deg \varphi$ is the degree of $\varphi$: the dimension of $F(W_1)$ over $\varphi^* F(W_2)$,
taken as $0$ for the zero isogeny and for an infinite extension. In the degenerate case
$\varphi = 0$, every $\hat\varphi$ is a dual of $\varphi$ in this sense.

Source: Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press
(2012); extended and corrected version 2.0 of Chapter 9, author's copy (numbering of the extended
version), Theorem 9.6.21 and Definition 9.6.23, for a nonzero isogeny $\varphi$ and its unique dual;
the relation for an arbitrary $\hat\varphi$, its form as an identity of points over $F(W_1)$ and the
case $\varphi = 0$ are derived here. -/
def IsDual [DecidableEq F] (φ : Isogeny W₁ W₂) (ψ : Isogeny W₂ W₁) : Prop :=
  (ψ.comp φ).point = zsmulPoint W₁ φ.degree

end Isogeny

end WeierstrassCurve
