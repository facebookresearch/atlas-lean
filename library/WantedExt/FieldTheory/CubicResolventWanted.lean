/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.SplittingField.IsSplittingField

namespace WantedExt.FieldTheory.CubicResolventWanted

open Polynomial

/-- **Cubic resolvent from the three pairings of four roots.** Let $F$ be a field,
let $f \in F[X]$ be a monic separable quartic, and let $K$ be a splitting field of $f$
over $F$. Let $r_1,r_2,r_3,r_4 \in K$ enumerate its roots, so that
$f(X)=\prod_{a=1}^4(X-r_a)$ in $K[X]$. The cubic resolvent in the pairing convention
is the polynomial $R_f \in F[Y]$ whose image in $K[Y]$ satisfies
$$R_f(Y)=(Y-(r_1r_2+r_3r_4))(Y-(r_1r_3+r_2r_4))(Y-(r_1r_4+r_2r_3)).$$
These factors correspond to the three partitions of the four indices into two pairs. That $f$ is
monic, quartic and separable and that $K$ is a splitting field are the source's setting; the
definition does not use them. Under the factorization hypothesis the displayed product has its
coefficients in $F$, so the specification has a witness.

Sources: J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf),
v5.10 (September 2022), Chapter 4, p. 50, the definition preceding Lemma 4.9;
K. Conrad, [*Galois Groups of Cubics and Quartics (Not in Characteristic 2)*][Conrad],
PDF of 26 January 2025, Definition 3.1 and equation (3.6), p. 6.

[Conrad]: https://kconrad.math.uconn.edu/blurbs/galoistheory/cubicquartic.pdf -/
public def_wanted cubicResolvent {F K : Type*} [Field F] [Field K] [Algebra F K]
    (f : Polynomial F) (_hmonic : f.Monic) (_hseparable : f.Separable)
    (_hquartic : f.natDegree = 4) (_hsplitting : IsSplittingField F K f)
    (r₁ r₂ r₃ r₄ : K)
    (hroots : f.map (algebraMap F K) =
      (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄)) :
    {R : Polynomial F // R.map (algebraMap F K) =
      (X - C (r₁ * r₂ + r₃ * r₄)) *
      (X - C (r₁ * r₃ + r₂ * r₄)) *
      (X - C (r₁ * r₄ + r₂ * r₃))}

end WantedExt.FieldTheory.CubicResolventWanted
