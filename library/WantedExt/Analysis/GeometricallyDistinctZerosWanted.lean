/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import MathlibExt.Analysis.TuranThreeValueBoundedDistribution

@[expose] public section

namespace WantedExt.Analysis.GeometricallyDistinctZerosWanted

/-- **Geometrically distinct zeros on a vertical slice.** Let $n \ge 0$, let
$U' \subseteq \mathbb{C}^n$ and $D \subseteq \mathbb{C}$ be open, and let
$f : \mathbb{C}^n \times \mathbb{C} \to \mathbb{C}$ be holomorphic on
$U' \times D$. Fix $z' \in U'$ and put
$g_{z'}(w) = f(z',w)$. The geometrically distinct zeros of this slice, with their
root multiplicities, are the set $Z = \{w \in D : g_{z'}(w) = 0\}$ together with
$m : Z \to \mathbb{N} \cup \{\infty\}$, where $m(w)$ is the multiplicity of $w$
as a root of $g_{z'} = 0$. Each point occurs once in $Z$, independently of $m(w)$.
The multiplicity is $\infty$ when the slice vanishes identically in a
neighbourhood of the point.

Source: Jiří Lebl,
[*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf),
v4.5 (December 9, 2026), §6.2,
Definition 6.2.1, p. 169 and the list of zeros on p. 171; §6.3, terminology
immediately before Proposition 6.3.1, p. 176. -/
public def_wanted geometricallyDistinctZeros
    (n : ℕ) (U' : Set (Fin n → ℂ)) (D : Set ℂ)
    (_hU' : IsOpen U') (_hD : IsOpen D)
    (f : ((Fin n → ℂ) × ℂ) → ℂ)
    (_hf : ∀ p ∈ U'.prod D,
      ∃ L : ((Fin n → ℂ) × ℂ) →L[ℂ] ℂ, HasFDerivAt f L p)
    (z' : Fin n → ℂ) (_hz' : z' ∈ U') :
    { Z : (Σ S : Set ℂ, S → ℕ∞) //
      (∀ w : ℂ, w ∈ Z.1 ↔ w ∈ D ∧ f (z', w) = 0) ∧
      ∀ w : Z.1, Z.2 w =
        MathlibExt.Analysis.TuranThreeValueBoundedDistributionWanted.rootMult
          (fun t => f (z', t)) 0 (w : ℂ) }

end WantedExt.Analysis.GeometricallyDistinctZerosWanted
