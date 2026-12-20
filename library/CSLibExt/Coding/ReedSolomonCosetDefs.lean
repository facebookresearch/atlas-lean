/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Reed–Solomon folding over multiplicative cosets: definitions

The coset points, the powered coset points, the components of a word on the coset and its fold,
used by `Cslib.CodingTheory.ReedSolomon.coset_folding`.
-/

public section

namespace Cslib.CodingTheory.ReedSolomon

/-- The points `g * ω ^ i` for `i < a * N`. When `g ≠ 0` and `ω` is a primitive `(a * N)`-th
root of unity, they enumerate the multiplicative coset `g⟨ω⟩` of size `a * N`. -/
def cosetPoints {F : Type*} [Field F] (a N : ℕ) (g ω : F) (i : Fin (a * N)) : F :=
  g * ω ^ i.val

/-- The points `(g * ω ^ i) ^ a` for `i < N`. When `g ≠ 0` and `ω` is a primitive `(a * N)`-th
root of unity, they enumerate the powered coset `(g⟨ω⟩)ᵃ`, with one point for each fiber. -/
def poweredCosetPoints {F : Type*} [Field F] (a N : ℕ) (g ω : F) (i : Fin N) : F :=
  (g * ω ^ i.val) ^ a

/-- The residue components of the interpolating polynomial: component `r` has coefficient
`m` equal to the original coefficient at `a * m + r`. -/
noncomputable def cosetComponents {F : Type*} [Field F] (a N : ℕ) (g ω : F)
    (f : Fin (a * N) → F) (r : Fin a) : Polynomial F :=
  Polynomial.contract a
    (Lagrange.interpolate Finset.univ (cosetPoints a N g ω) f /ₘ Polynomial.X ^ r.val)

/-- Fold a word by evaluating its component polynomials on the powered coset and combining
component `r` with the challenge coefficient `z ^ r`. -/
noncomputable def cosetFold {F : Type*} [Field F] (a N : ℕ) (g ω : F)
    (f : Fin (a * N) → F) (z : F) : Fin N → F :=
  fun i ↦ ∑ r : Fin a, z ^ r.val * (cosetComponents a N g ω f r).eval
    (poweredCosetPoints a N g ω i)

/-- **Coset points, unfolded.** For a field $F$, natural numbers $a$ and $N$, elements
$g, \omega \in F$ and an index $i < aN$, the coset point with index $i$ is $g \omega^i$.

Source: derived here. -/
theorem cosetPoints_apply {F : Type*} [Field F] (a N : ℕ) (g ω : F) (i : Fin (a * N)) :
    cosetPoints a N g ω i = g * ω ^ i.val := by
  unfold cosetPoints
  rfl

/-- **Powered coset points, unfolded.** For a field $F$, natural numbers $a$ and $N$, elements
$g, \omega \in F$ and an index $i < N$, the powered coset point with index $i$ is
$(g \omega^i)^a$.

Source: derived here. -/
theorem poweredCosetPoints_apply {F : Type*} [Field F] (a N : ℕ) (g ω : F) (i : Fin N) :
    poweredCosetPoints a N g ω i = (g * ω ^ i.val) ^ a := by
  unfold poweredCosetPoints
  rfl

/-- **Coset components, unfolded.** For a word $f$ on the coset points
$g, g\omega, \dots, g\omega^{aN - 1}$ and $r < a$, component $r$ is obtained from the Lagrange
interpolation polynomial $P$ of $f$ at the coset points (`Lagrange.interpolate`): divide $P$ by
$X^r$ and keep the coefficients at the multiples of $a$, so that coefficient $m$ of the component
is the coefficient of $P$ at $am + r$.

Source: derived here. -/
theorem cosetComponents_eq {F : Type*} [Field F] (a N : ℕ) (g ω : F) (f : Fin (a * N) → F)
    (r : Fin a) :
    cosetComponents a N g ω f r = Polynomial.contract a
      (Lagrange.interpolate Finset.univ (cosetPoints a N g ω) f /ₘ Polynomial.X ^ r.val) := by
  unfold cosetComponents
  rfl

/-- **Coset folds, unfolded.** For a word $f$ on the coset points, a challenge $z$ and $i < N$,
the fold of $f$ with challenge $z$ at the powered coset point $\beta_i = (g\omega^i)^a$ is
$\sum_{r < a} z^r f_r(\beta_i)$, where $f_r$ is component $r$ of $f$.

Source: derived here. -/
theorem cosetFold_apply {F : Type*} [Field F] (a N : ℕ) (g ω : F) (f : Fin (a * N) → F) (z : F)
    (i : Fin N) :
    cosetFold a N g ω f z i = ∑ r : Fin a, z ^ r.val * (cosetComponents a N g ω f r).eval
      (poweredCosetPoints a N g ω i) := by
  unfold cosetFold
  rfl

end Cslib.CodingTheory.ReedSolomon
