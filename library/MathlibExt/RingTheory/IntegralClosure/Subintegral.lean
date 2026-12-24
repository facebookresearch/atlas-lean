/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Subintegral algebras

An algebra $A \to B$ of commutative rings is subintegral when it is integral,
contraction of prime ideals is a bijection from the prime spectrum of $B$ to that of $A$, and
each prime ideal of $B$ has the same residue field as its contraction. Swan's subintegral
extensions are the subintegral algebras whose structure map is injective.

## Main definitions

* `Algebra.IsSubintegral`: the subintegral algebras.
-/

@[expose] public section

namespace Algebra

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]

/-- **Subintegral algebra.** For commutative rings $A$ and $B$, with $B$ an $A$-algebra through
its structure map $A \to B$, the algebra is *subintegral* when all three conditions hold:

1. the structure map $A \to B$ is integral;
2. contraction $\mathfrak q \mapsto \mathfrak q \cap A$, the preimage of $\mathfrak q$ under
   $A \to B$, is a bijection between the sets of prime ideals of $B$ and of $A$;
3. for each prime $\mathfrak q \subset B$, with $\mathfrak p = \mathfrak q \cap A$, the map
   $\kappa(\mathfrak p) \to \kappa(\mathfrak q)$ that $A \to B$ induces is bijective, where
   $\kappa(\mathfrak p) = A_{\mathfrak p} / \mathfrak p A_{\mathfrak p}$, and likewise for
   $B$.

The structure map need not be injective.

Source: introduced here, for every algebra $A \to B$, as the subintegral extensions of
[M. A. Vitulli, *Weak Normality and Seminormality* (Definition 2.5, p. 6)][vitulli2009weak] and
[I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*
(the paragraph after Exercise 2.33, p. 47)][swanson2024integral], which are defined there only
for an inclusion $A \subseteq B$ that is integral. -/
structure IsSubintegral : Prop where
  /-- `B` is an integral `A`-algebra. -/
  isIntegral : Algebra.IsIntegral A B
  /-- Contraction of prime ideals is a bijection from the prime spectrum of `B` to that of
  `A`. -/
  bijective_comap : Function.Bijective (PrimeSpectrum.comap (algebraMap A B))
  /-- For every prime ideal `q` of `B`, the map from the residue field of its contraction to
  the residue field of `q` is bijective. -/
  bijective_residueFieldMap : ∀ q : PrimeSpectrum B,
    Function.Bijective (Ideal.ResidueField.map (q.asIdeal.comap (algebraMap A B)) q.asIdeal
      (algebraMap A B) rfl)

end Algebra
