/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

public section

/-!
# Orthogonal equivalence of three-square representations of a ternary quartic
-/

namespace TernaryQuartic

open MvPolynomial

/-- Let $f=f_2z^2+f_3z+f_4$ be nonnegative on $\mathbb R^3$, with real binary forms $f_j$
of degrees $j=2,3,4$. Suppose $f_2$ is positive away from the origin, $f_2\nmid f_3$ and
$4f_2f_4-f_3^2$ is squarefree. Forms are homogeneous, with zero allowed.

Let $p,p'$ be columns of three real ternary quadratic forms, each column representing $f$
as the sum of the squares of its entries. Suppose orthogonal matrices $S,S'$ give columns
$Sp=vz+w$ and $S'p'=v'z+w'$, where $v,v'$ have binary linear entries, $w,w'$ have binary
quadratic entries and $v_1=v'_1=0$. If the two normalizations give the same ordered pair
$(4w_1^2,4(v_2w_3-v_3w_2)^2)$, then $p'=Tp$ for some orthogonal $T$. All matrices here are
constant real $3\times3$ matrices with transpose equal to inverse.

Source: [A. Pfister and C. Scheiderer, *An elementary proof of Hilbert's theorem on ternary
quartics* (arXiv:1009.3144v1, Definition 2.5, §§2.6 and 2.8, and the equivalence assertion
of Proposition 2.9(b), pp. 7–9) (not read; unverified)][pfisterScheiderer2010quarticsv1];
[journal edition (Journal of Algebra 371 (2012), pp. 1–25)][pfisterScheiderer2012quartics]
(not read; unverified). -/
public theorem_wanted orthogonal_of_squared_invariants_eq
    (f₂ f₃ f₄ : MvPolynomial (Fin 2) ℝ) (p p' : Fin 3 → MvPolynomial (Fin 3) ℝ)
    (S S' : Matrix.orthogonalGroup (Fin 3) ℝ) (v v' w w' : Fin 3 → MvPolynomial (Fin 2) ℝ) :
    let ι := rename (R := ℝ) (Fin.castSucc : Fin 2 → Fin 3)
    let z : MvPolynomial (Fin 3) ℝ := X 2
    let f := ι f₂ * z ^ 2 + ι f₃ * z + ι f₄
    f₂.IsHomogeneous 2 → f₃.IsHomogeneous 3 → f₄.IsHomogeneous 4 →
    (∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < eval x f₂) →
    (∀ x : Fin 3 → ℝ, 0 ≤ eval x f) →
    ¬ f₂ ∣ f₃ → Squarefree (4 * f₂ * f₄ - f₃ ^ 2) →
    (∀ i, (p i).IsHomogeneous 2) → (∀ i, (p' i).IsHomogeneous 2) →
    (∑ i, p i ^ 2) = f → (∑ i, p' i ^ 2) = f →
    (∀ i, (v i).IsHomogeneous 1) → (∀ i, (v' i).IsHomogeneous 1) →
    (∀ i, (w i).IsHomogeneous 2) → (∀ i, (w' i).IsHomogeneous 2) →
    v 0 = 0 → v' 0 = 0 →
    (∀ i, (∑ j, S.val i j • p j) = ι (v i) * z + ι (w i)) →
    (∀ i, (∑ j, S'.val i j • p' j) = ι (v' i) * z + ι (w' i)) →
    (4 * w 0 ^ 2, 4 * (v 1 * w 2 - v 2 * w 1) ^ 2) =
      (4 * w' 0 ^ 2, 4 * (v' 1 * w' 2 - v' 2 * w' 1) ^ 2) →
    ∃ T : Matrix.orthogonalGroup (Fin 3) ℝ, ∀ i, p' i = ∑ j, T.val i j • p j

end TernaryQuartic
