/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import MathlibExt.AlgebraicGeometry.ProjectiveSpace

/-!
# Branch points of a polynomial map of the projective line
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.PolynomialBranchPoints

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ProjectiveSpace

universe u

/-- The target open obtained by deleting the values of `p` at roots of `p.derivative`
from the affine chart `j`. When the derivative is nonzero and the chart is the complement
of infinity, this is precisely the complement of infinity and the critical values.
Repeating a factor according to its root multiplicity does not change the basic open. -/
def branchValueComplement {k : Type u} [Field k] (p : Polynomial k)
    (j : Spec (CommRingCat.of (Polynomial k)) ⟶ (projectiveSpace k 1).left)
    [IsOpenImmersion j] : (projectiveSpace k 1).left.Opens :=
  j ''ᵁ PrimeSpectrum.basicOpen
    ((p.derivative.roots.map fun r ↦ Polynomial.X - Polynomial.C (p.eval r)).prod)

/-- **Branch points of a polynomial map of the projective line.** Over an algebraically
closed field of characteristic zero, a nonconstant polynomial extends to a finite
endomorphism of the projective line, agreeing with polynomial evaluation on the affine
chart and fixing infinity. Its set-theoretic fibre over infinity is exactly infinity,
its source restriction to `D(p.derivative)` is étale, and it is unramified over the
complement of infinity and the values of `p` at the zeros of its derivative.

The affine coordinate is supplied as an open immersion over the field whose image is
the complement of the point `infinity`; in the standard chart this is `z = x/y` and
`infinity = [1 : 0]`. The affine compatibility equation uses the ring homomorphism
`w ↦ p(z)`. Unramifiedness is expressed as formal unramifiedness, since the finite
morphism is locally of finite type. The fibre assertion is about scheme points and
does not assert that the scheme-theoretic fibre is reduced.

Sources: The Stacks project, Definition 10.144.1 (Tag 00UB), Lemma 10.144.2 (Tag 00UC),
and Lemma 29.37.5 (Tag 02GK), <https://stacks.math.columbia.edu/tag/00UB>,
<https://stacks.math.columbia.edu/tag/00UC>, <https://stacks.math.columbia.edu/tag/02GK>;
B. Köck, *Belyi's theorem revisited*, Beitr. Algebra Geom. 45 (2004), 253–265,
proofs of Lemmas 3.5 and 3.6, p. 263, <https://www.emis.de/ft/11086>. -/
public theorem_wanted polynomial_branch_points (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] (p : Polynomial k) (hp : 0 < p.natDegree)
    (j : Over.mk (Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k))) ⟶
      projectiveSpace k 1) [IsOpenImmersion j.left]
    (infinity : (projectiveSpace k 1).left)
    (hchart : Set.range j.left = {infinity}ᶜ) :
    ∃ f : projectiveSpace k 1 ⟶ projectiveSpace k 1,
      IsFinite f.left ∧
      j.left ≫ f.left =
        Spec.map (CommRingCat.ofHom (Polynomial.aeval p).toRingHom) ≫ j.left ∧
      f.left infinity = infinity ∧
      f.left ⁻¹' {infinity} = {infinity} ∧
      Etale (Scheme.Opens.ι (X := Spec (CommRingCat.of (Polynomial k)))
        (PrimeSpectrum.basicOpen p.derivative) ≫ j.left ≫ f.left) ∧
      FormallyUnramified (f.left ∣_ branchValueComplement p j.left)

end WantedExt.AlgebraicGeometry.PolynomialBranchPoints
