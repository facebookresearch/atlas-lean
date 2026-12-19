/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.ProjectiveQuotientHomologyDetection
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Native quasi-isomorphisms from zero detected by projective-source quotients

The zero complex is exact in every degree. Native quasi-isomorphism criteria
identify a map from zero to a complex with exactness of that actual target.
A separating projective family therefore detects this quasi-isomorphism using
the original single-source cohomology quotient in all integer degrees.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe u v uI

variable {C : Type u} [Category.{v} C] [Abelian C] (K : CochainComplex C ℤ)

/-- **The actual zero complex is exact in each integer degree.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom world $v$. The original zero integer
complex has zero object in every degree, hence is natively exact at every
$n\in\mathbb Z$ without a support or resolution hypothesis.

Source: derived here. -/
private lemma zeroComplex_exactAt (n : ℤ) : (0 : CochainComplex C ℤ).ExactAt n :=
  HomologicalComplex.ExactAt.of_isZero (by
    change IsZero (0 : C)
    exact isZero_zero C)

/-- **The native map from zero is a quasi-isomorphism exactly when the target is exact.**
Fix abelian $C$, an original integer complex $K$, and the zero morphism
$0:0\to K$. Native quasi-isomorphism degree criteria give
$\operatorname{QuasiIso}(0\to K)\iff\forall n\in\mathbb Z,\ K\text{ is exact at }n$.
Both the original target and native notion of quasi-isomorphism are retained.

Source: derived here. -/
private lemma quasiIso_zero_to_iff_exactAt :
    QuasiIso (0 : (0 : CochainComplex C ℤ) ⟶ K) ↔ ∀ n, K.ExactAt n := by
  rw [HomologicalComplex.quasiIso_iff]
  constructor
  · intro h n
    exact (HomologicalComplex.quasiIsoAt_iff_exactAt _ n (zeroComplex_exactAt n)).1 (h n)
  · intro h n
    exact (HomologicalComplex.quasiIsoAt_iff_exactAt _ n (zeroComplex_exactAt n)).2 (h n)

/-- **A separating projective family detects the actual quasi-isomorphism from zero.**
Fix abelian $C$ with independent object/Hom worlds, an indexed separating
projective family $P_j$, and an original integer complex $K$. Then
$0\to K$ is a native quasi-isomorphism if and only if every original native class
$x\in H^n\operatorname{Hom}(P_j[0],K)$ is zero for every $j$ and $n\in\mathbb Z$.
Finite projective generating families are included; no derived comparison is assumed.

Source: derived here. -/
lemma quasiIso_zero_to_iff_projective_family_quotients {ι : Type uI} (P : ι → C)
    [∀ j, Projective (P j)] (hP : ObjectProperty.IsSeparating (.ofObj P)) :
    QuasiIso (0 : (0 : CochainComplex C ℤ) ⟶ K) ↔ ∀ n, ∀ j,
      ∀ x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj (P j)) K n, x = 0 := by
  rw [quasiIso_zero_to_iff_exactAt]
  constructor
  · intro h n
    exact (exactAt_iff_projective_family_quotients_zero P hP).1 (h n)
  · intro h n
    exact (exactAt_iff_projective_family_quotients_zero P hP).2 (h n)

end CochainComplex.HomComplex
