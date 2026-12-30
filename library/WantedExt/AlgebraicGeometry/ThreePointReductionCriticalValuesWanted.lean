/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import MathlibExt.AlgebraicGeometry.ProjectiveSpace
public import MathlibExt.Topology.Compactification.OnePoint.ThreePointReduction

/-!
# Critical values of the three-point reduction

The three-point reduction with a bound on the geometric branch locus of the same composite.
-/

namespace WantedExt.AlgebraicGeometry.ThreePointReductionCriticalValues

open CategoryTheory OnePoint _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ProjectiveSpace

local notation "K" => AlgebraicClosure ℚ

/-- **Critical values of the three-point reduction.** Let $T$ be a finite subset of
$\mathbb{P}^1(\mathbb{Q})$ and let $K = \overline{\mathbb{Q}}$. Then there is a rational
function $q \in \mathbb{Q}(z)$ such that:

1. $q(T) \subseteq \{0,1,\infty\}$.
2. $q$ is a composite of fractional linear transformations with rational coefficients and nonzero
   determinant and the polynomials $q_1(z) = \frac{(m+n)^{m+n}}{m^m n^n} z^m(1-z)^n$, with
   positive integers $m,n$.
3. The same $q$ induces a finite endomorphism of $\mathbb{P}^1_K$ that is unramified off
   $\{0,1,\infty\}$.

Köck states clauses 1 and 3 for a finite subset of $\mathbb{Q}$ and a morphism of
$\mathbb{P}^1_{\mathbb{C}}$ in Lemma 3.6. His proof constructs that morphism as in clause 2.

The rational function is recorded by its action `q` on `OnePoint ℚ`, with the allowed factors
specified by `OnePoint.IsThreePointComposite`. The affine coordinate is an open immersion `j`
over $K$ with image the complement of `infinity`. A finite rational point `r` is represented in
this chart by the kernel of evaluation at the image of `r` in $K$. The scheme endomorphism must
agree with `q` at all rational points, including infinity. Unramifiedness is expressed as formal
unramifiedness of the restriction over the image of $D(z(z-1))$ under `j`, since the map is finite.

Source: [B. Köck, *Belyi's theorem revisited*, Beitr. Algebra Geom. 45 (2004), no. 1, 253–265
(Lemma 3.6 and its proof, p. 263)][kock2004belyi] (not read; unverified). -/
public theorem_wanted exists_threePointComposite_unramified (T : Finset (OnePoint ℚ))
    (j : Over.mk (Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K))) ⟶
      projectiveSpace K 1) [IsOpenImmersion j.left] (infinity : (projectiveSpace K 1).left)
    (hchart : Set.range j.left = {infinity}ᶜ) :
    let point : OnePoint ℚ → (projectiveSpace K 1).left := fun x ↦
      x.elim infinity fun r ↦
        j.left (PrimeSpectrum.comap (Polynomial.evalRingHom (algebraMap ℚ K r)) ⊥)
    ∃ (q : OnePoint ℚ → OnePoint ℚ) (f : projectiveSpace K 1 ⟶ projectiveSpace K 1),
      OnePoint.IsThreePointComposite q ∧
      (∀ t ∈ T, q t = ((0 : ℚ) : OnePoint ℚ) ∨ q t = ((1 : ℚ) : OnePoint ℚ) ∨ q t = ∞) ∧
      (∀ x, f.left (point x) = point (q x)) ∧ IsFinite f.left ∧
      FormallyUnramified (f.left ∣_ j.left ''ᵁ PrimeSpectrum.basicOpen
        (Polynomial.X * (Polynomial.X - 1)))

end WantedExt.AlgebraicGeometry.ThreePointReductionCriticalValues
