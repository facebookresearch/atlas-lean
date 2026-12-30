/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
public import Mathlib.Topology.Covering.Basic
public import MathlibExt.Analysis.QuaternionRotationAxisAngle

open scoped ContDiff Quaternion RealInnerProductSpace

namespace QuaternionRotation

/-- **The Hopf map on Listing's sphere.** The ATLAS formulation of Alekseevsky's claim
uses the primary direction $i$ and the map $\chi(a) = a i \bar a$ from unit quaternions
to unit imaginary quaternions. Listing's sphere consists of unit quaternions with zero
$i$-coordinate. Its equator consists of the imaginary ones and its upper hemisphere
of those with positive real part. Away from the poles $\pm 1$, each point has a unique
representation $e^{tp}$ with $p$ on the equator and $0 < t < \pi$.

* Both poles map to $i$ and the equator collapses to $-i$. Off the equator the map is
  a double cover of the gaze sphere punctured at $-i$.
* For each equatorial $p$, the meridian $e^{tp} = \cos t + p\sin t$ maps by rotation
  of $i$ about $p$ through $2t$ to $i\cos(2t) + q\sin(2t)$, with $q = p i$ as on
  the ATLAS page. This is a double cover of the meridian through $q$; the upper half
  maps diffeomorphically onto that meridian minus $-i$.
* The great circle through two distinct upper points has the form
  $\gamma(t) = p\cos t + m\sin t$ with $p$ equatorial and $m$ upper and orthogonal to $p$.
  For every such pair, $m$ has maximal latitude (real part) on the circle.
  With unit imaginary axis $v = m\bar p$, $\gamma(t) = e^{tv}p$ and $\chi$ takes it to the
  rotation of $-i$ about $v$ through $2t$, tracing the whole rotation orbit.
* The upper hemisphere maps diffeomorphically onto the punctured gaze sphere.

Rotations use axis-angle conjugation. Double covers have two sheets over each evenly
covered neighbourhood; smoothness of a bijection and its inverse is taken on the
indicated subsets of the ambient quaternion space.

Source: [D. Alekseevsky, *Microsaccades, Drifts, Hopf Bundle and Neurogeometry*
(Lemmas 1–2, canonical parametrization of geodesics of Listing's sphere and Theorem 1,
§3.3) (not read; unverified)][alekseevsky2022microsaccades]. -/
public theorem_wanted hopfMap_listingSphere :
    let i := imBasis 0
    let χ (a : ℍ) := a * i * star a
    let unit := Metric.sphere (0 : ℍ) 1
    let gaze := {a ∈ unit | a ∈ pureIm}
    let listing := {a ∈ unit | a.imI = 0}
    let equator := listing ∩ gaze
    let upper := {a ∈ listing | 0 < a.re}
    let circle (p m : ℍ) (t : ℝ) := Real.cos t • p + Real.sin t • m
    let rotate (v : ℍ) (θ : ℝ) (x : ℍ) :=
      let a := axisAngle (imCoords v) θ
      a * x * star a
    let doubleCover (s t : Set ℍ) := ∃ h : Set.MapsTo χ s t,
      ∀ y : t, IsEvenlyCovered (Set.MapsTo.restrict χ s t h) y (Fin 2)
    let diffeo (s t : Set ℍ) := Set.BijOn χ s t ∧ ContDiffOn ℝ ∞ χ s ∧
      ContDiffOn ℝ ∞ (Function.invFunOn χ s) t
    Set.MapsTo χ unit gaze ∧
    (∀ a ∈ listing \ {1, -1}, ∃! z : ℍ × ℝ,
      z.1 ∈ equator ∧ z.2 ∈ Set.Ioo 0 Real.pi ∧ a = NormedSpace.exp (z.2 • z.1)) ∧
    χ 1 = i ∧ χ (-1) = i ∧ χ '' equator = {-i} ∧
    doubleCover (listing \ equator) (gaze \ {-i}) ∧
    (∀ p ∈ equator,
      let q := p * i
      let source := Set.range (circle 1 p)
      let target := Set.range (circle i q)
      (∀ t : ℝ, NormedSpace.exp (t • p) = circle 1 p t ∧
        χ (NormedSpace.exp (t • p)) = rotate p (2 * t) i ∧
        rotate p (2 * t) i = circle i q (2 * t)) ∧
      doubleCover source target ∧ diffeo (source ∩ upper) (target \ {-i})) ∧
    (∀ a ∈ upper, ∀ b ∈ upper, a ≠ b →
      ∃ p ∈ equator, ∃ m ∈ upper, ⟪p, m⟫ = 0 ∧
        Set.range (circle p m) = {x ∈ listing | x ∈ Submodule.span ℝ {a, b}}) ∧
    (∀ p ∈ equator, ∀ m ∈ upper, ⟪p, m⟫ = 0 →
      let v := m * star p
      v ∈ gaze ∧
      (∀ t : ℝ, (circle p m t).re ≤ m.re ∧ circle p m t = NormedSpace.exp (t • v) * p ∧
        χ (circle p m t) = rotate v (2 * t) (-i)) ∧
      χ '' Set.range (circle p m) = Set.range (fun θ => rotate v θ (-i))) ∧
    diffeo upper (gaze \ {-i})

end QuaternionRotation
