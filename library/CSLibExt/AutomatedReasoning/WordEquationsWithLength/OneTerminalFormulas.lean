/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.WordEquationsWithLength.LengthRegularConstraints

/-!
# Positive one-terminal formulas with length constraints

Fix an alphabet of size `a + 2` and a letter in it. Number the finite set of variables
of each input by `Fin n`, including any variables used only in the linear equations.
The letter restriction applies to the two sides of each word equation. Substitutions
range over all words on the alphabet.
-/

@[expose] public section

namespace Cslib.AutomatedReasoning

open StringConstraints

/-- Every constant occurring on either side of the equation is the chosen letter.
The equation may contain no constants at all. -/
def StringConstraints.WordEq.IsOneTerminal {α V : Type*} (e : WordEq α V) (letter : α) : Prop :=
  ∀ b, Sum.inl b ∈ e.lhs ++ e.rhs → b = letter

namespace WordEquationsWithLength

variable {a n : ℕ}

/-- Positive formulas over `n` variables built from word equations with a single
permitted terminal, fixed throughout the formula. -/
inductive OneTerminalFormula (letter : Fin (a + 2)) (n : ℕ) where
  /-- A word equation over the variables and the chosen letter. -/
  | atom (e : WordEq (Fin (a + 2)) (Fin n)) (h : e.IsOneTerminal letter)
  /-- Conjunction. -/
  | and (p q : OneTerminalFormula letter n)
  /-- Disjunction. -/
  | or (p q : OneTerminalFormula letter n)

namespace OneTerminalFormula

variable {letter : Fin (a + 2)}

/-- Interpret the positive syntax in the string constraint language, keeping the
ordinary word equation at every leaf. -/
def toFormula : OneTerminalFormula letter n → Formula (Fin (a + 2)) (Fin n)
  | .atom e _ => e.toFormula
  | .and p q => .and p.toFormula q.toFormula
  | .or p q => .or p.toFormula q.toFormula

/-- A single substitution must satisfy the formula and make each signed linear
expression vanish at the lengths of the substituted words. Each variable may be
assigned the empty word or a word containing other letters. -/
def SatisfiedBy (p : OneTerminalFormula letter n) (cs : List (LinearExpr n))
    (σ : Fin n → List (Fin (a + 2))) : Prop :=
  Sat σ p.toFormula ∧ (LengthConstraint.system cs).Realize (fun i => (σ i).length)

/-- For a fixed alphabet with at least two letters and one chosen terminal, ask whether
the positive formula and the finite system of integer linear length equations have a
common solution. The list represents a set of equations. Coefficients, including the
constant terms, use the signed binary fields of `Binary.encodeLength`.

Source: Joel D. Day, Vijay Ganesh, Paul He, Florin Manea and Dirk Nowotka, "The Satisfiability
of Word Equations: Decidable and Undecidable Theories", Reachability Problems (RP 2018), LNCS
11123, pp. 15–29, 2018, <https://doi.org/10.1007/978-3-030-00250-3_2>, Section 2 (linear length
constraints as systems of linear Diophantine equations) and Proposition 4 (the one-terminal
positive fragment with length constraints) (not read; unverified)

Source: Joel Day, Vijay Ganesh, Paul He, Florin Manea and Dirk Nowotka, "The Satisfiability of
Extended Word Equations: The Boundary Between Decidability and Undecidability",
arXiv:1802.00523v1, 2018 (extended version), Section 2 (alphabets with at least two letters
unless stated otherwise, substitutions as morphisms fixing the constants, a system $\theta$ of
linear Diophantine equations in the lengths of the variables) and Theorem 5.1 (quantifier-free
positive formulae over word equations $U = V$ with $U, V \in (X \cup \{a\})^*$, with linear
length constraints) (not read; unverified)

Source: Joel D. Day, Vijay Ganesh, Nathan Grewal, Matthew Konefal and Florin Manea, "A Closer
Look at the Expressive Power of Logics Based on Word Equations", *Theory of Computing Systems*
68:322–379, 2024, <https://doi.org/10.1007/s00224-023-10154-8>, Section 2 (solutions as
morphisms fixing the letters), Definition 1 (quantifier-free formulas built from word equations
by $\wedge$, $\vee$ and $\neg$, and their semantics) and Definition 3 (linear length equalities
$c_0 + \sum_i c_i |x_i| = 0$ with integer coefficients,
$|x|$ ranging over the natural numbers) (not read; unverified) -/
def Satisfiable (p : OneTerminalFormula letter n) (cs : List (LinearExpr n)) : Prop :=
  ∃ σ, p.SatisfiedBy cs σ

/-- Numbering the input variables inside an arbitrary variable set preserves
satisfiability. This specializes `Function.Surjective.exists` using
`Function.Injective.surjective_comp_right'` with the empty word off the input. -/
theorem satisfiable_iff_exists_extension {X : Type*} (ι : Fin n ↪ X)
    (p : OneTerminalFormula letter n) (cs : List (LinearExpr n)) :
    p.Satisfiable cs ↔ ∃ σ : X → List (Fin (a + 2)), p.SatisfiedBy cs (σ ∘ ι) :=
  (ι.injective.surjective_comp_right' (fun _ => ([] : List (Fin (a + 2))))).exists
    (p := p.SatisfiedBy cs)

/-- For an atom this is `satisfiable_length` with a linear system and no regular
constraints, using `WordEq.sat_toFormula` to interpret the leaf. -/
theorem satisfiable_atom_iff (e : WordEq (Fin (a + 2)) (Fin n)) (h : e.IsOneTerminal letter)
    (cs : List (LinearExpr n)) :
    (atom e h).Satisfiable cs ↔
      (⟨e, some (.system cs), []⟩ : ConstrainedWordEquation (a + 1) n).Satisfiable := by
  rw [satisfiable_length]
  simp only [Satisfiable, SatisfiedBy, toFormula, WordEq.sat_toFormula]

/-- A conjunction needs the same witness for both children and the linear system. -/
theorem satisfiable_and_iff (p q : OneTerminalFormula letter n) (cs : List (LinearExpr n)) :
    (p.and q).Satisfiable cs ↔ ∃ σ, p.SatisfiedBy cs σ ∧ q.SatisfiedBy cs σ := by
  simp only [Satisfiable, SatisfiedBy, toFormula, sat_and]
  exact exists_congr fun _ => ⟨fun ⟨⟨hp, hq⟩, hc⟩ => ⟨⟨hp, hc⟩, hq, hc⟩,
    fun ⟨⟨hp, hc⟩, hq, _⟩ => ⟨⟨hp, hq⟩, hc⟩⟩

/-- For disjunction, `exists_or` separates the alternatives with the same system of
equations on either side. -/
theorem satisfiable_or_iff (p q : OneTerminalFormula letter n) (cs : List (LinearExpr n)) :
    (p.or q).Satisfiable cs ↔ p.Satisfiable cs ∨ q.Satisfiable cs := by
  simp only [Satisfiable, SatisfiedBy, toFormula, sat_or, or_and_right, exists_or]

/-- Reordering or repeating length equations has no effect on satisfiability. -/
theorem satisfiable_congr (p : OneTerminalFormula letter n) {cs ds : List (LinearExpr n)}
    (h : ∀ c, c ∈ cs ↔ c ∈ ds) : p.Satisfiable cs ↔ p.Satisfiable ds := by
  simp only [Satisfiable, SatisfiedBy, LengthConstraint.Realize, h]

open Binary

/-- Prefix encoding of a formula. The tags 0, 10 and 11 introduce an equation,
a conjunction and a disjunction, respectively. Both words carry their lengths. -/
def encodeTree : OneTerminalFormula letter n → List Bool
  | .atom e _ => false :: (fields encodeSymbol e.lhs ++ fields encodeSymbol e.rhs)
  | .and p q => true :: false :: (p.encodeTree ++ q.encodeTree)
  | .or p q => true :: true :: (p.encodeTree ++ q.encodeTree)

/-- For fixed alphabet and letter, encode the number of variables, the formula and
the system. `Binary.encodeLength` writes each constant term and coefficient with
`Binary.signedField`. -/
def encode (p : OneTerminalFormula letter n) (cs : List (LinearExpr n)) : List Bool :=
  CookLevin.encodeNatPrefix n ++ p.encodeTree ++ encodeLength (some (.system cs))

end OneTerminalFormula

namespace Binary

/-- Read a sign bit and a delimited binary magnitude, retaining the subsequent fields. -/
def decodeSignedField : List Bool → Option (ℤ × List Bool)
  | [] => none
  | sign :: bits => (CookLevin.decodeNatPrefix bits).map fun (m, rest) =>
      (if sign then -(m : ℤ) else (m : ℤ), rest)

/-- Reading a coefficient written by `signedField` recovers its integer value and
leaves every following bit untouched. -/
theorem decodeSignedField_signedField_append (c : ℤ) (rest : List Bool) :
    decodeSignedField (signedField c ++ rest) = some (c, rest) := by
  simp only [signedField, List.cons_append, decodeSignedField,
    CookLevin.decodeNatPrefix_encodeNatPrefix_append, Option.map_some,
    decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq, and_true]
  split <;> omega

end Binary
end WordEquationsWithLength
end Cslib.AutomatedReasoning
