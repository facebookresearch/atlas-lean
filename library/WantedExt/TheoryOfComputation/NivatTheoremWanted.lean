/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.Transducers.AlphabeticMorphism
public import CSLibExt.Computability.Automata.Transducers.RationalRelation
public import Mathlib.Computability.DFA

/-!
# Nivat's theorem

The target statement that a transduction between finite alphabets is rational exactly when it is
$x \mapsto \psi(\varphi^{-1}(x) \cap K)$ for morphisms $\varphi$, $\psi$, alphabetic or not, and a
regular language $K$, and that a relation is rational exactly when it is
$\{(\varphi z, \psi z) : z \in K\}$ for such $\varphi$, $\psi$ and $K$.
-/

public section

namespace Cslib.Automata

/-- **Nivat's theorem.** Let $A$ and $B$ be finite alphabets. For a transduction
$\tau : A^* \to B^*$ the following are equivalent: $\tau$ is rational
(`Cslib.Automata.IsRationalTransduction`); there are an alphabet $C$, morphisms
$\varphi : C^* \to A^*$ and $\psi : C^* \to B^*$ and a regular language $K \subseteq C^*$ such that
$\tau(x) = \psi(\varphi^{-1}(x) \cap K)$ for every $x \in A^*$; the same with $\varphi$ and $\psi$
alphabetic (`Cslib.Automata.IsAlphabetic`). Equivalently, a relation $X \subseteq A^* \times B^*$
is rational (`Cslib.Automata.IsRationalRelation`) if and only if
$X = \{(\varphi z, \psi z) : z \in K\}$ for such $C$, $\varphi$, $\psi$ and $K$, with morphisms or
with alphabetic morphisms (Nivat). The alphabet $C$ is $\{0, \dots, m - 1\}$ for some $m$, as
every finite alphabet becomes after renaming; regular languages are `Language.IsRegular`.

Source: as stated on the repository page
`graph/roadmap/TheoryOfComputation/automata-and-formal-languages/`
`regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/`
`nivat-s-theorem.md`,
which credits J. Berstel, *Transductions and Context-Free Languages*, Teubner, 1979; electronic
edition of Chapters I–IV, 2007 (Theorem III.3.2 (rational relations) and Theorem III.4.1
(rational transductions), both credited to Nivat (1968)) (not read; unverified). -/
public theorem_wanted isRationalTransduction_iff_exists_morphisms {A B : Type*} [Finite A]
    [Finite B] :
    (∀ τ : FreeMonoid A → Set (FreeMonoid B),
      (IsRationalTransduction τ ↔ ∃ (m : ℕ) (φ : FreeMonoid (Fin m) →* FreeMonoid A)
        (ψ : FreeMonoid (Fin m) →* FreeMonoid B) (K : Language (Fin m)), K.IsRegular ∧
          ∀ x, τ x = ψ '' {z | φ z = x ∧ z.toList ∈ K}) ∧
      (IsRationalTransduction τ ↔ ∃ (m : ℕ) (φ : FreeMonoid (Fin m) →* FreeMonoid A)
        (ψ : FreeMonoid (Fin m) →* FreeMonoid B) (K : Language (Fin m)), IsAlphabetic φ ∧
          IsAlphabetic ψ ∧ K.IsRegular ∧ ∀ x, τ x = ψ '' {z | φ z = x ∧ z.toList ∈ K})) ∧
    ∀ X : Set (FreeMonoid A × FreeMonoid B),
      (IsRationalRelation X ↔ ∃ (m : ℕ) (φ : FreeMonoid (Fin m) →* FreeMonoid A)
        (ψ : FreeMonoid (Fin m) →* FreeMonoid B) (K : Language (Fin m)), K.IsRegular ∧
          X = (fun z => (φ z, ψ z)) '' {z | z.toList ∈ K}) ∧
      (IsRationalRelation X ↔ ∃ (m : ℕ) (φ : FreeMonoid (Fin m) →* FreeMonoid A)
        (ψ : FreeMonoid (Fin m) →* FreeMonoid B) (K : Language (Fin m)), IsAlphabetic φ ∧
          IsAlphabetic ψ ∧ K.IsRegular ∧ X = (fun z => (φ z, ψ z)) '' {z | z.toList ∈ K})

end Cslib.Automata
