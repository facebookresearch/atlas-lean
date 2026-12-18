/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.Nullstellensatz

/-!
# Polynomial calculus over a field

A derivation is a sequence, not a tree: when a line is appended, either inference can use
any earlier line, and a previously derived line can be used more than once. Refuting a system
means deriving the constant polynomial `1`. The degree and size measure expanded polynomials
in the given sequence, not the sizes of the justifications.

Source: M. Mikša and J. Nordström, *A Generalized Method for Proving Polynomial Calculus
Degree Lower Bounds*, Definition 2.1 and the following paragraph, CCC 2015, p. 471.

Polynomial calculus was introduced by M. Clegg, J. Edmonds and R. Impagliazzo, *Using the
Groebner basis algorithm to find proofs of unsatisfiability*, STOC 1996, pp. 174–183, §2, and
extended to PCR by M. Alekhnovich, E. Ben-Sasson, A. A. Razborov and A. Wigderson, *Space
complexity in propositional calculus*, SIAM J. Comput. 31(4) (2002) 1184–1211, §4.1, p. 1197.
-/

@[expose] public section

namespace Cslib.Logic.PolynomialCalculus

open MvPolynomial

variable {σ F : Type*} [Field F]

/-- A legal next line of PC, relative to the input polynomials `H` (equated to zero) and
exactly the preceding lines `prev`. It is one of: an input polynomial in `H`; the Boolean
axiom `X i ^ 2 - X i` of any variable `i`, legal even as a first line; a linear combination
`C α * p + C β * q` of two earlier lines `p` and `q`, possibly the same line; or `X i * p` for
an earlier line `p` and a variable `i`. -/
inductive Step (H : Set (MvPolynomial σ F)) (prev : List (MvPolynomial σ F)) :
    MvPolynomial σ F → Prop where
  /-- An input polynomial. -/
  | input {p} : p ∈ H → Step H prev p
  /-- The Boolean axiom `X i ^ 2 - X i` of a variable. -/
  | boolean (i : σ) : Step H prev (booleanAxiom F i)
  /-- A scalar linear combination `C α * p + C β * q` of two earlier lines. -/
  | linear {p q} (α β : F) : p ∈ prev → q ∈ prev → Step H prev (C α * p + C β * q)
  /-- An earlier line multiplied by a variable. -/
  | mulVar (i : σ) {p} : p ∈ prev → Step H prev (X i * p)

/-- Chronologically ordered sequence of valid PC lines. Append checks only the old prefix;
the empty sequence is valid but does not derive a polynomial. -/
inductive Valid (H : Set (MvPolynomial σ F)) : List (MvPolynomial σ F) → Prop where
  | nil : Valid H []
  | snoc {prev p} : Valid H prev → Step H prev p → Valid H (prev ++ [p])

/-- A derivation of `p` ends in `p`, not merely in a sequence from which `p` follows. -/
def Derives (H : Set (MvPolynomial σ F)) (p : MvPolynomial σ F) : Prop :=
  ∃ prev, Valid H (prev ++ [p])

/-- Refutability of the input equations: an actual PC derivation ends in `1`. -/
def Refutable (H : Set (MvPolynomial σ F)) : Prop := Derives H 1

/-- Largest total degree of a line, or zero if the sequence is empty. -/
noncomputable def degree (lines : List (MvPolynomial σ F)) : ℕ :=
  (lines.map MvPolynomial.totalDegree).foldr max 0

/-- Number of monomials, counted again whenever they occur on another line. -/
noncomputable def monomialSize (lines : List (MvPolynomial σ F)) : ℕ :=
  (lines.map fun p ↦ p.support.card).sum

/-- Under any common Boolean zero of the inputs, every valid line vanishes. -/
theorem Valid.sound {H : Set (MvPolynomial σ F)} {lines} (d : Valid H lines)
    (ρ : σ → Bool) (hH : ∀ p ∈ H, eval (fun i ↦ bit F (ρ i)) p = 0) :
    ∀ p ∈ lines, eval (fun i ↦ bit F (ρ i)) p = 0 := by
  induction d with
  | nil => simp
  | @snoc prev q d step ih =>
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ih _ hp
    · obtain rfl : p = q := by simpa using hp
      cases step with
      | input h => exact hH _ h
      | boolean i => simp
      | linear α β hprev hprev' => simp [ih _ hprev, ih _ hprev']
      | mulVar i hprev => simp [ih _ hprev]

/-- No refutable input system over a field has a common Boolean zero. -/
theorem Refutable.no_boolean_solution {H : Set (MvPolynomial σ F)} (h : Refutable H) :
    ¬ ∃ ρ : σ → Bool, ∀ p ∈ H, eval (fun i ↦ bit F (ρ i)) p = 0 := by
  rintro ⟨ρ, hρ⟩
  obtain ⟨prev, hd⟩ := h
  have e := hd.sound ρ hρ 1 (by simp)
  simp at e

/-- If PC refutes the clause polynomials of `φ`, one per clause (the product of `1 - X i` over
its positive literals `i` and of `X j` over its negative literals `j`, each variable keeping its
index), then `φ` is unsatisfiable. -/
theorem not_cnfSat_of_refutable {F : Type*} [Field F] (φ : LegacyPL.CNF)
    (h : Refutable (Set.range (φ.nullstellensatzEquations F id))) : ¬ LegacyPL.CNFSat φ := by
  intro hs
  obtain ⟨ρ, hρ⟩ := LegacyPL.cnfSat_iff_exists_satisfies.mp hs
  apply Refutable.no_boolean_solution h
  refine ⟨ρ, ?_⟩
  rintro p ⟨j, rfl⟩
  exact ((φ.nullstellensatzEquations_vanish_iff F id ρ).mpr hρ) j

/-- In PCR the negative literal has its own variable. Add `xᵢ + x̄ᵢ − 1` to the input
polynomials. The PC Boolean rule already applies to *both* sets of variables. -/
noncomputable def twinInputs (H : Set (MvPolynomial (σ ⊕ σ) F)) :
    Set (MvPolynomial (σ ⊕ σ) F) :=
  H ∪ Set.range (fun i : σ ↦ X (Sum.inl i) + X (Sum.inr i) - 1)

/-- A system `H` in the doubled variables is PCR-refutable if PC derives `1` from `H` together
with every complementarity equation `xᵢ + x̄ᵢ - 1 = 0`. -/
def PCRRefutable (H : Set (MvPolynomial (σ ⊕ σ) F)) : Prop := Refutable (twinInputs H)

/-- Assigning a Boolean value and its negation to each pair satisfies complementarity.
Consequently a PCR refutation rules out such a solution of the original equations. -/
theorem PCRRefutable.no_boolean_solution {H : Set (MvPolynomial (σ ⊕ σ) F)}
    (h : PCRRefutable H) : ¬ ∃ ρ : σ → Bool,
      ∀ p ∈ H, eval (fun i ↦ bit F (Sum.elim ρ (fun j ↦ !(ρ j)) i)) p = 0 := by
  rintro ⟨ρ, hρ⟩
  apply Refutable.no_boolean_solution (H := twinInputs H) h
  refine ⟨Sum.elim ρ (fun j ↦ !(ρ j)), ?_⟩
  intro p hp
  rcases hp with hp | ⟨i, rfl⟩
  · exact hρ _ hp
  · cases hi : ρ i <;> simp [bit, hi]

end Cslib.Logic.PolynomialCalculus
