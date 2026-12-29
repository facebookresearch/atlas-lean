/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.PolynomialCalculus

/-!
# Polynomial calculus: completeness, clause encodings and the multilinear variant

Statements about the polynomial calculus (PC) and polynomial calculus resolution (PCR) of
`CSLibExt.Logics.PolynomialCalculus`: completeness of PC, the PCR encoding of a clause, the
equality of the PC and PCR refutation degrees of a CNF formula, the effect of reading `0`
instead of `1` as true in the clause encodings, and the multilinear variant of PC.

A refutation is a derivation `prev ++ [1]` in the sense of `Valid`; its degree and size are
`degree` and `monomialSize` of that list. A clause is encoded with `1` as true, as
`CNFClause.nullstellensatzPolynomial` does for PC: a positive literal `x` contributes `1 - x`
in PC and its twin `x̄` in PCR, and a negative literal `y` contributes `y` in both.

## References

* M. Mikša and J. Nordström, *A generalized method for proving polynomial calculus degree lower
  bounds*, CCC 2015, doi:10.4230/LIPIcs.CCC.2015.467; full version ECCC report TR15-078,
  https://eccc.weizmann.ac.il/report/2015/078/, Section 2.
* M. Alekhnovich and A. A. Razborov, *Lower bounds for polynomial calculus: non-binomial case*,
  FOCS 2001, doi:10.1109/SFCS.2001.959893; authors' full version of September 27, 2000,
  Section 2.1.
* C. Berkholz, *The relation between polynomial calculus, Sherali-Adams, and sum-of-squares
  proofs*, STACS 2018, doi:10.4230/LIPIcs.STACS.2018.11, Sections 2.1 and 2.3.
-/

@[expose] public section

open MvPolynomial

namespace Cslib.Logic.LegacyPL.CNFClause

variable {σ : Type*}

/-- **PCR clause polynomial.** The product over the literals of a clause, with `1` as true, in
the doubled variables `σ ⊕ σ`: a positive literal `x` contributes its twin `X (Sum.inr x)` and a
negative literal `y` contributes `X (Sum.inl y)`, the natural-number variable indices read via
`label`. The empty product is `1`.

Source: M. Mikša and J. Nordström, *A generalized method for proving polynomial calculus degree
lower bounds*, ECCC TR15-078, Definition 2.1, p. 5 (the clause axiom
`∏_{x ∈ L⁺} x · ∏_{y ∈ L⁻} ȳ`), with `x` and `x̄` exchanged: the source reads `0` as true (p. 4).
-/
noncomputable def pcrPolynomial (F : Type*) [Field F] (label : ℕ → σ) (c : CNFClause) :
    MvPolynomial (σ ⊕ σ) F :=
  (c.map fun lit => if lit.2 then X (Sum.inr (label lit.1)) else X (Sum.inl (label lit.1))).prod

/-- **PC clause polynomial with `0` as true.** A positive literal `x` contributes `X x` and a
negative literal `y` contributes `1 - X y`.

Source: M. Mikša and J. Nordström, *A generalized method for proving polynomial calculus degree
lower bounds*, ECCC TR15-078, Definition 2.1 and the sentence after it, p. 5 (PC encodes each
negative literal `x̄` as `1 - x`), with `0` read as true (p. 4). -/
noncomputable def zeroTruePolynomial (F : Type*) [Field F] (label : ℕ → σ) (c : CNFClause) :
    MvPolynomial σ F :=
  (c.map fun lit => if lit.2 then X (label lit.1) else 1 - X (label lit.1)).prod

/-- **PCR clause polynomial with `0` as true.** A positive literal `x` contributes
`X (Sum.inl x)` and a negative literal `y` contributes its twin `X (Sum.inr y)`.

Source: M. Mikša and J. Nordström, *A generalized method for proving polynomial calculus degree
lower bounds*, ECCC TR15-078, Definition 2.1, p. 5 (the clause axiom), with `0` read as true
(p. 4). -/
noncomputable def zeroTruePCRPolynomial (F : Type*) [Field F] (label : ℕ → σ)
    (c : CNFClause) : MvPolynomial (σ ⊕ σ) F :=
  (c.map fun lit => if lit.2 then X (Sum.inl (label lit.1)) else X (Sum.inr (label lit.1))).prod

/-- **The PCR clause polynomial vanishes exactly on the satisfying assignments.** For a Boolean
assignment `ρ`, giving each twin `x̄` the value of `¬ x`, the PCR polynomial of a clause vanishes
exactly when `ρ` satisfies the clause.

Source: M. Mikša and J. Nordström, *A generalized method for proving polynomial calculus degree
lower bounds*, ECCC TR15-078, Section 2, p. 4 (vanishing read as true) and Definition 2.1, p. 5
(the clause axiom `∏_{x ∈ L⁺} x · ∏_{y ∈ L⁻} ȳ`). The source reads `0` as true, which swaps the
roles of `x` and `x̄`. -/
theorem_wanted eval_pcrPolynomial_eq_zero_iff (F : Type*) [Field F] (label : ℕ → σ)
    (ρ : σ → Bool) (c : CNFClause) :
    eval (fun i => bit F (Sum.elim ρ (fun j => !(ρ j)) i)) (c.pcrPolynomial F label) = 0 ↔
      c.Satisfies (fun n => ρ (label n))

end Cslib.Logic.LegacyPL.CNFClause

namespace Cslib.Logic.LegacyPL.CNF

variable {σ : Type*}

/-- **PCR clause polynomials of a CNF formula.** The PCR clause polynomials (`pcrPolynomial`) of
the clauses of a CNF formula, indexed by the positions of its clauses.

Source: introduced here, indexed as `nullstellensatzEquations` indexes the PC clause polynomials.
-/
noncomputable def pcrEquations (F : Type*) [Field F] (label : ℕ → σ) (φ : CNF)
    (j : Fin φ.length) : MvPolynomial (σ ⊕ σ) F :=
  CNFClause.pcrPolynomial F label (φ.get j)

/-- **PC clause polynomials of a CNF formula with `0` as true.** The polynomials
`zeroTruePolynomial` of the clauses of a CNF formula, indexed by the positions of its clauses.

Source: introduced here, indexed as `nullstellensatzEquations` indexes the PC clause polynomials.
-/
noncomputable def zeroTrueEquations (F : Type*) [Field F] (label : ℕ → σ) (φ : CNF)
    (j : Fin φ.length) : MvPolynomial σ F :=
  CNFClause.zeroTruePolynomial F label (φ.get j)

/-- **PCR clause polynomials of a CNF formula with `0` as true.** The polynomials
`zeroTruePCRPolynomial` of the clauses of a CNF formula, indexed by the positions of its clauses.

Source: introduced here, indexed as `nullstellensatzEquations` indexes the PC clause polynomials.
-/
noncomputable def zeroTruePCREquations (F : Type*) [Field F] (label : ℕ → σ) (φ : CNF)
    (j : Fin φ.length) : MvPolynomial (σ ⊕ σ) F :=
  CNFClause.zeroTruePCRPolynomial F label (φ.get j)

/-- **A wide clause against its units.** The CNF formula consisting of the clause
`x₀ ∨ ⋯ ∨ x_{k-1}` and the unit clauses `¬ x₀, …, ¬ x_{k-1}`.

Source: introduced here, for the example of the page *Polynomial calculus*. -/
def wideClauseWithUnits (k : ℕ) : CNF :=
  ((List.range k).map fun i => (i, true)) :: (List.range k).map fun i => [(i, false)]

end Cslib.Logic.LegacyPL.CNF

namespace Cslib.Logic.PolynomialCalculus

variable {σ F : Type*} [Field F]

/-- **Refutation within a degree and a size.** `H` has a PC refutation, a derivation of `1`,
whose degree (the largest total degree of a line) is at most `d` and whose size (the number of
monomials, counted with repetitions) is at most `s`.

Source: M. Mikša and J. Nordström, *A generalized method for proving polynomial calculus degree
lower bounds*, ECCC TR15-078, Section 2, p. 5 (the size and degree of a refutation). -/
def RefutableWithin (H : Set (MvPolynomial σ F)) (d s : ℕ) : Prop :=
  ∃ prev, Valid H (prev ++ [1]) ∧ degree (prev ++ [1]) ≤ d ∧ monomialSize (prev ++ [1]) ≤ s

/-- **Polynomial calculus is complete.** A finite system of polynomial equations over finitely
many variables has a PC refutation exactly when it has no common `0`-`1` solution.

Source: M. Alekhnovich and A. A. Razborov, *Lower bounds for polynomial calculus: non-binomial
case*, full version of September 27, 2000, paragraph after Definition 2.1, pp. 4–5, for the
multilinear system; M. Mikša and J. Nordström, *A generalized method for proving polynomial
calculus degree lower bounds*, ECCC TR15-078, Section 2, p. 5, for the ideal of a CNF formula.
The sources do not prove the statement for this system. -/
theorem_wanted refutable_iff_no_boolean_solution [Finite σ] {H : Set (MvPolynomial σ F)}
    (hH : H.Finite) :
    Refutable H ↔ ¬ ∃ ρ : σ → Bool, ∀ p ∈ H, eval (fun i ↦ bit F (ρ i)) p = 0

/-- **PC and PCR have the same refutation degree on CNF formulas.** For a CNF formula `φ` and
every `d`, the PC clause polynomials of `φ` have a PC refutation of degree at most `d` exactly
when its PCR clause polynomials, with the complementarity equations, have one.

Source: M. Mikša and J. Nordström, *A generalized method for proving polynomial calculus degree
lower bounds*, ECCC TR15-078, Section 2, paragraph after Definition 2.1, p. 5
(`Deg_PCR(F ⊢ ⊥) = Deg_PC(F ⊢ ⊥)` for any CNF formula `F`). The source reads `0` as true. -/
theorem_wanted exists_refutableWithin_pc_iff_pcr (φ : LegacyPL.CNF) (d : ℕ) :
    (∃ s, RefutableWithin (Set.range (φ.nullstellensatzEquations F id)) d s) ↔
      ∃ s, RefutableWithin (twinInputs (Set.range (φ.pcrEquations F id))) d s

/-- **Reading `0` as true preserves the PC refutation degree.** For a CNF formula `φ` and every
`d`, the PC clause polynomials of `φ` with `1` as true have a PC refutation of degree at most `d`
exactly when those with `0` as true have one.

Source: M. Mikša and J. Nordström, *A generalized method for proving polynomial calculus degree
lower bounds*, ECCC TR15-078, Section 2, p. 4 (reading `0` as true, the opposite of the usual
convention). The sources do not prove this statement. -/
theorem_wanted exists_refutableWithin_iff_zeroTrue (φ : LegacyPL.CNF) (d : ℕ) :
    (∃ s, RefutableWithin (Set.range (φ.nullstellensatzEquations F id)) d s) ↔
      ∃ s, RefutableWithin (Set.range (φ.zeroTrueEquations F id)) d s

/-- **Reading `0` as true preserves PCR refutation degree and size.** For a CNF formula `φ` and
all `d` and `s`, the PCR clause polynomials of `φ` with `1` as true, with the complementarity
equations, have a PCR refutation of degree at most `d` and size at most `s` exactly when those
with `0` as true have one.

Source: M. Mikša and J. Nordström, *A generalized method for proving polynomial calculus degree
lower bounds*, ECCC TR15-078, Section 2, p. 4 (reading `0` as true, the opposite of the usual
convention). The sources do not prove this statement. -/
theorem_wanted refutableWithin_pcr_iff_zeroTrue (φ : LegacyPL.CNF) (d s : ℕ) :
    RefutableWithin (twinInputs (Set.range (φ.pcrEquations F id))) d s ↔
      RefutableWithin (twinInputs (Set.range (φ.zeroTruePCREquations F id))) d s

/-- **With `1` as true, the wide clause against its units needs exponential PC size.** Every PC
refutation of the PC clause polynomials of `x₀ ∨ ⋯ ∨ x_{k-1}`, `¬ x₀`, …, `¬ x_{k-1}`, with `1`
as true, has size at least `2 ^ k`.

Source: C. Berkholz, *The relation between polynomial calculus, Sherali-Adams, and
sum-of-squares proofs*, STACS 2018, Section 2.3, p. 11:6 (the polynomial `∏_{j ∈ [n]} (1 - xⱼ)`
has size `2^{Θ(n)}`). The sources do not prove this statement. -/
theorem_wanted pow_two_le_of_refutableWithin_wideClauseWithUnits (k d s : ℕ)
    (h : RefutableWithin
      (Set.range ((LegacyPL.CNF.wideClauseWithUnits k).nullstellensatzEquations F id)) d s) :
    2 ^ k ≤ s

/-- **With `0` as true, the wide clause against its units has quadratic-size PC refutations.**
There is a constant `C` such that for every `k ≥ 1` the PC clause polynomials of
`x₀ ∨ ⋯ ∨ x_{k-1}`, `¬ x₀`, …, `¬ x_{k-1}`, with `0` as true, have a PC refutation of size at most
`C k²`.

Source: C. Berkholz, *The relation between polynomial calculus, Sherali-Adams, and
sum-of-squares proofs*, STACS 2018, Section 2.3, p. 11:6 (the product `∏_{j ∈ [n]} x¬ⱼ` has size
`Θ(n)`). The sources do not prove this statement. -/
theorem_wanted exists_refutableWithin_zeroTrue_wideClauseWithUnits :
    ∃ C : ℕ, ∀ k, 1 ≤ k → ∃ d,
      RefutableWithin
        (Set.range ((LegacyPL.CNF.wideClauseWithUnits k).zeroTrueEquations F id)) d (C * k ^ 2)

/-- **Multilinear PC step.** A legal next line of multilinear PC from the inputs `H` whose
inference has degree at most `d`, relative to exactly the preceding lines `prev`. It is one of:
an input polynomial in `H`; a linear combination `C α * p + C β * q` of two earlier lines `p` and
`q` of degree at most `d`; or the multilinearization of `X i * p` for an earlier line `p` of
degree less than `d`. The Boolean axioms are applied implicitly, through the multilinearization.

Source: M. Alekhnovich and A. A. Razborov, *Lower bounds for polynomial calculus: non-binomial
case*, full version of September 27, 2000, Definition 2.1 and the paragraph after it, pp. 4–5
(lines in `S_n(F)`, the addition and multiplication rules and their degrees); M. Mikša and
J. Nordström, *A generalized method for proving polynomial calculus degree lower bounds*, ECCC
TR15-078, Section 2, p. 6 (the multilinearized product). -/
inductive MultilinearStep (H : Set (MvPolynomial σ F)) (d : ℕ) (prev : List (MvPolynomial σ F)) :
    MvPolynomial σ F → Prop where
  /-- An input polynomial. -/
  | input {p} : p ∈ H → MultilinearStep H d prev p
  /-- A scalar linear combination of two earlier lines of degree at most `d`. -/
  | linear {p q} (α β : F) : p ∈ prev → q ∈ prev → p.totalDegree ≤ d → q.totalDegree ≤ d →
      MultilinearStep H d prev (C α * p + C β * q)
  /-- The multilinearized product of an earlier line of degree less than `d` with a variable. -/
  | mulVar (i : σ) {p} : p ∈ prev → p.totalDegree + 1 ≤ d →
      MultilinearStep H d prev (multilinearize (X i * p))

/-- **Multilinear PC derivation.** A chronologically ordered sequence of legal multilinear PC
lines, every inference of degree at most `d`.

Source: M. Alekhnovich and A. A. Razborov, *Lower bounds for polynomial calculus: non-binomial
case*, full version of September 27, 2000, Definition 2.1 and the paragraph after it, pp. 4–5
(a proof and its degree, the largest degree of its inferences). -/
inductive MultilinearValid (H : Set (MvPolynomial σ F)) (d : ℕ) : List (MvPolynomial σ F) → Prop
  where
  | nil : MultilinearValid H d []
  | snoc {prev p} : MultilinearValid H d prev → MultilinearStep H d prev p →
      MultilinearValid H d (prev ++ [p])

/-- **Multilinear refutation within a degree and a size.** `H` has a multilinear PC refutation,
a derivation of `1`, all of whose inferences have degree at most `d` and whose size is at most `s`.

Source: M. Alekhnovich and A. A. Razborov, *Lower bounds for polynomial calculus: non-binomial
case*, full version of September 27, 2000, Definition 2.1 and the paragraph after it, pp. 4–5
(refutations and their degree); M. Mikša and J. Nordström, *A generalized method for proving
polynomial calculus degree lower bounds*, ECCC TR15-078, Section 2, p. 5 (size). -/
def MultilinearRefutableWithin (H : Set (MvPolynomial σ F)) (d s : ℕ) : Prop :=
  ∃ prev, MultilinearValid H d (prev ++ [1]) ∧ monomialSize (prev ++ [1]) ≤ s

/-- **The multilinear variant never increases degree or size.** If `H` has a PC refutation of
degree at most `d` and size at most `s`, then the multilinearizations of the polynomials of `H`
have a multilinear PC refutation all of whose inferences have degree at most `d` and whose size
is at most `s`. In multilinear PC an addition inference has the largest degree of its premises
and a multiplication inference the degree of its premise plus one.

Source: M. Mikša and J. Nordström, *A generalized method for proving polynomial calculus degree
lower bounds*, ECCC TR15-078, Section 2, p. 6 (taking the multilinearized product "can only
decrease the degree (and size) of the refutation"); M. Alekhnovich and A. A. Razborov, *Lower
bounds for polynomial calculus: non-binomial case*, full version of September 27, 2000,
Definition 2.1, pp. 4–5 (multilinear PC and the degrees of its inferences). -/
theorem_wanted multilinearRefutableWithin_of_refutableWithin {H : Set (MvPolynomial σ F)}
    {d s : ℕ} (h : RefutableWithin H d s) :
    MultilinearRefutableWithin (multilinearize '' H) d s

end Cslib.Logic.PolynomialCalculus
