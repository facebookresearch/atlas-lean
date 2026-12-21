/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.ReedSolomon
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import MathlibExt.Probability.UniformRandomInjection
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Symbolic and randomly punctured Reed–Solomon codes -/

@[expose] public section
namespace Cslib.CodingTheory.ReedSolomon

variable (F : Type*) [Field F] (n k : ℕ)

/-- A rational function field in $n$ coordinate variables over $F$. -/
abbrev EvaluationField := FractionRing (MvPolynomial (Fin n) F)

/-- The $i$th coordinate variable in the rational function field. -/
noncomputable def symbolicPoint (i : Fin n) : EvaluationField F n :=
  algebraMap (MvPolynomial (Fin n) F) _ (MvPolynomial.X i)

theorem algebraicIndependent_symbolicPoint : AlgebraicIndependent F (symbolicPoint F n) :=
  (MvPolynomial.algebraicIndependent_X (Fin n) F).map'
    (f := IsScalarTower.toAlgHom F _ _) (IsFractionRing.injective _ _)

/-- **Generic Reed–Solomon code.** Over the fraction field $F(X_1,\ldots,X_n)$, evaluate all
polynomials of degree less than $k$ at the $n$ independent variables.

Source: J. Brakensiek, S. Gopi and V. Makam, *Generic Reed–Solomon Codes Achieve
List-decoding Capacity*, SIAM Journal on Computing (2024).
V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
August 26, 2025, §5.2, Definition 5.2.1, pp. 98–99, defines ordinary evaluation at fixed
distinct points of a finite field when $k\le n\le q$. Here the evaluation points are symbolic
and the base field and natural degree cutoff are unrestricted; no dimension claim is made
when $k>n$. -/
noncomputable def genericCode : LinearCode (EvaluationField F n) (Fin n) :=
  code (symbolicPoint F n) k

-- The sampled objects are ordered injections, not independent draws with replacement, and not
-- uniformly chosen distinct codes: different point tuples may yield the same code.
/-- **Randomly punctured Reed–Solomon code.** For a finite field $F$ admitting $n$ distinct
points, choose an ordered injection of the $n$ coordinates into $F$ uniformly and take the
Reed–Solomon code of degree less than $k$ at those points.

Source: J. Brakensiek, S. Gopi and V. Makam, *Generic Reed–Solomon Codes Achieve
List-decoding Capacity*, SIAM Journal on Computing (2024).
V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
August 26, 2025, §5.2, Definition 5.2.1, pp. 98–99, defines ordinary evaluation at fixed
distinct points of a finite field when $k\le n\le q$. Here the ordered injection is sampled
uniformly and its law is pushed forward to codes for an arbitrary natural degree cutoff. -/
noncomputable def randomPuncturing [Fintype F] [Nonempty (Fin n ↪ F)] :
    PMF (LinearCode F (Fin n)) :=
  (PMF.uniformFintype (Fin n ↪ F)).map fun e : Fin n ↪ F => code e k

/-- **Generic validity on evaluation tuples.** A property of Reed–Solomon codes of degree less
than $k$ holds on a nonempty Zariski-open set of $F$-valued evaluation tuples if there is a
polynomial $h$ in the $n$ coordinates that is nonzero at some tuple and the property holds at
every tuple where $h$ is nonzero. This is the rational-point formulation; it does not identify
arbitrary properties over different coefficient fields. -/
def HoldsGenerically (P : LinearCode F (Fin n) → Prop) : Prop :=
  ∃ h : MvPolynomial (Fin n) F, (∃ a, MvPolynomial.eval a h ≠ 0) ∧
    ∀ a, MvPolynomial.eval a h ≠ 0 → P (code a k)

/-- The property holds outside a proper common zero set of a family of polynomials exactly
when it holds on a nonempty principal open. -/
theorem holdsGenerically_iff_outside_zero_locus (P : LinearCode F (Fin n) → Prop) :
    HoldsGenerically F n k P ↔ ∃ S : Set (MvPolynomial (Fin n) F),
      (∃ a : Fin n → F, ¬ ∀ h ∈ S, MvPolynomial.eval a h = 0) ∧
      ∀ a : Fin n → F, (¬ ∀ h ∈ S, MvPolynomial.eval a h = 0) → P (code a k) := by
  classical
  constructor
  · rintro ⟨h, ⟨a, ha⟩, hP⟩
    exact ⟨{h}, ⟨a, by simpa using ha⟩, fun b hb => hP b (by simpa using hb)⟩
  · rintro ⟨S, ⟨a, ha⟩, hP⟩
    push Not at ha
    obtain ⟨h, hh, hne⟩ := ha
    exact ⟨h, ⟨a, hne⟩, fun b hb => hP b fun hz => hb (hz h hh)⟩

-- For polynomial nonvanishing tests over an infinite field, the symbolic and rational-point
-- versions agree. This need not hold on the rational points of a finite field.
theorem symbolic_nonzero_iff_exists_eval [Infinite F] (h : MvPolynomial (Fin n) F) :
    MvPolynomial.aeval (symbolicPoint F n) h ≠ 0 ↔ ∃ a : Fin n → F, MvPolynomial.eval a h ≠ 0 := by
  have hi : Function.Injective (MvPolynomial.aeval (symbolicPoint F n)) :=
    algebraicIndependent_symbolicPoint F n
  constructor
  · intro hs
    by_contra! hh
    have hz : h = 0 := MvPolynomial.funext fun a => by simp [hh]
    simp [hz] at hs
  · rintro ⟨a, ha⟩ hs
    have hz : h = 0 := hi (hs.trans (map_zero _).symm)
    simp [hz] at ha

end Cslib.CodingTheory.ReedSolomon
