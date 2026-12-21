/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.Restriction
public import MathlibExt.Algebra.MvPolynomial.Multilinearize
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.Ideal.Operations

/-!
# Nullstellensatz refutations of Boolean equations

A certificate is one polynomial identity expressing `1` as a sum of multiples of the
input polynomials and the Boolean axioms `X i ^ 2 - X i`. It exists precisely when no
Boolean assignment makes all input polynomials vanish. The degree uses the individual
products, while the size counts monomials before cancellation, including within a product.

We also define the quotient by the Boolean axioms and the corresponding multilinear
refutation, and connect clause polynomials to the existing list-based CNF semantics.

The Nullstellensatz proof system originates in P. Beame, R. Impagliazzo, J. Krajíček,
T. Pitassi, and P. Pudlák, *Lower bounds on Hilbert's Nullstellensatz and propositional proofs*,
[FOCS 1994](https://doi.org/10.1109/SFCS.1994.365714). For the size and degree measures and
multilinear variant, see S. F. de Rezende, O. Meir, J. Nordström, and R. Robere,
[Nullstellensatz Size-Degree Trade-offs from Reversible Pebbling](https://arxiv.org/abs/2001.02481v1),
§2.1, equations (2.1), (2.2), and (2.4).
-/

@[expose] public section

open scoped BigOperators
open MvPolynomial

namespace Cslib.Logic.Nullstellensatz

variable {F σ ι : Type*} [Field F]

section FiniteSystems

variable [Fintype σ] [Fintype ι]

/-- **Nullstellensatz refutation.** A refutation of the equations `p j = 0` over Boolean
assignments consists of two families of multipliers whose indicated products sum to `1`. -/
structure Refutation (p : ι → MvPolynomial σ F) where
  /-- Multipliers for the input equations. -/
  equationMultiplier : ι → MvPolynomial σ F
  /-- Multipliers for the Boolean axioms. -/
  booleanMultiplier : σ → MvPolynomial σ F
  /-- The certificate identity in the polynomial ring, before quotienting. -/
  identity : (∑ j, equationMultiplier j * p j) +
    (∑ i, booleanMultiplier i * booleanAxiom F i) = 1

namespace Refutation

variable {p : ι → MvPolynomial σ F} (r : Refutation p)

/-- Maximum total degree of an individual product, with empty maxima taken as zero. -/
noncomputable def degree : ℕ :=
  max (Finset.univ.sup fun j => (r.equationMultiplier j * p j).totalDegree)
    (Finset.univ.sup fun i => (r.booleanMultiplier i * booleanAxiom F i).totalDegree)

/-- The number of monomial pairs multiplied out, before any cancellation. Each Boolean
axiom has exactly two distinct monomials even in characteristic two. -/
noncomputable def size : ℕ :=
  (∑ j, (r.equationMultiplier j).support.card * (p j).support.card) +
    (∑ i, 2 * (r.booleanMultiplier i).support.card)

include r in
/-- A certificate rules out any common Boolean zero of the input equations. -/
theorem sound (ρ : σ → Bool) : ¬ ∀ j, eval (fun k => bit F (ρ k)) (p j) = 0 := by
  intro h
  have e := congrArg (eval (fun k => bit F (ρ k))) r.identity
  simp [h] at e

end Refutation

end FiniteSystems

section FiniteRefutations

variable [Fintype ι]

/-- A refutation in the quotient by the Boolean axioms, stored as polynomial representatives
of its multipliers. The representatives can be multilinearized without changing the identity. -/
structure MultilinearRefutation (p : ι → MvPolynomial σ F) where
  /-- Polynomial representatives of the multiplier classes. -/
  multiplier : ι → MvPolynomial σ F
  /-- The quotient identity needs no separate Boolean summands. -/
  identity : (∑ j, Ideal.Quotient.mk (booleanIdeal F σ) (multiplier j * p j)) = 1

namespace MultilinearRefutation

variable {p : ι → MvPolynomial σ F} (r : MultilinearRefutation p)

/-- The maximum degree of the multilinearized summand products. -/
noncomputable def degree : ℕ :=
  Finset.univ.sup fun j => (multilinearize (r.multiplier j * p j)).totalDegree

/-- Pre-cancellation monomial count, using the multilinearized factors. Multiplying two
monomials in the quotient gives a single squarefree monomial. -/
noncomputable def size : ℕ :=
  ∑ j, (multilinearize (r.multiplier j)).support.card * (multilinearize (p j)).support.card

end MultilinearRefutation

variable [Fintype σ]

/-- An ordinary refutation gives a multilinear refutation by passing to the quotient. -/
noncomputable def Refutation.toMultilinear {p : ι → MvPolynomial σ F} (r : Refutation p) :
    MultilinearRefutation p where
  multiplier := r.equationMultiplier
  identity := by
    simpa using congrArg (Ideal.Quotient.mk (booleanIdeal F σ)) r.identity

/-- Passing to the Boolean quotient does not increase the degree of a certificate. -/
theorem Refutation.toMultilinear_degree_le {p : ι → MvPolynomial σ F} (r : Refutation p) :
    r.toMultilinear.degree ≤ r.degree := by
  apply Finset.sup_le
  intro j hj
  refine (totalDegree_multilinearize_le _).trans ?_
  exact (Finset.le_sup (f := fun j => (r.equationMultiplier j * p j).totalDegree) hj).trans
    (le_max_left _ _)

/-- Passing to the Boolean quotient does not increase the pre-cancellation size. -/
theorem Refutation.toMultilinear_size_le {p : ι → MvPolynomial σ F} (r : Refutation p) :
    r.toMultilinear.size ≤ r.size := by
  unfold MultilinearRefutation.size Refutation.size
  apply le_trans _ (Nat.le_add_right _ _)
  exact Finset.sum_le_sum fun _ _ =>
    Nat.mul_le_mul (card_support_multilinearize_le _) (card_support_multilinearize_le _)

private noncomputable def selector (ρ : σ → Bool) : MvPolynomial σ F :=
  ∏ i, if ρ i then X i else 1 - X i

private theorem sum_selector [DecidableEq σ] : (∑ ρ : σ → Bool, selector (F := F) ρ) = 1 := by
  classical
  let entry : σ → Bool → MvPolynomial σ F := fun i b => if b then X i else 1 - X i
  calc
    (∑ ρ : σ → Bool, selector (F := F) ρ) = ∏ i : σ, ∑ b : Bool, entry i b :=
      (Fintype.prod_sum entry).symm
    _ = 1 := by simp [entry]

private theorem map_selector_mul_X {S : Type*} [CommRing S]
    (q : MvPolynomial σ F →+* S) (hq : ∀ i, q (booleanAxiom F i) = 0)
    (ρ : σ → Bool) (i : σ) :
    q (selector ρ) * q (X i) = q (selector ρ) * q (C (bit F (ρ i))) := by
  classical
  have hi : q (X i) * q (X i) = q (X i) := by
    simpa only [booleanAxiom, pow_two, map_sub, map_mul, sub_eq_zero] using hq i
  rw [selector, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  cases ρ i <;> simp [bit, mul_assoc, sub_mul, hi]

private theorem map_selector_mul {S : Type*} [CommRing S]
    (q : MvPolynomial σ F →+* S) (hq : ∀ i, q (booleanAxiom F i) = 0)
    (ρ : σ → Bool) (f : MvPolynomial σ F) :
    q (selector ρ) * q f = q (selector ρ) * q (C (eval (fun i => bit F (ρ i)) f)) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g ihf ihg => simp only [map_add, mul_add, ihf, ihg]
  | mul_X f i ih =>
    simp only [map_mul, eval_X]
    rw [← mul_assoc, ih, mul_right_comm _ _ (q (X i)), map_selector_mul_X q hq]
    let a : S := q (selector ρ)
    let b : S := q (C (bit F (ρ i)))
    let c : S := q (C (eval (fun j => bit F (ρ j)) f))
    exact (mul_assoc a b c).trans (congrArg (a * ·) (mul_comm b c))

variable {p : ι → MvPolynomial σ F}

/-- **Boolean Nullstellensatz completeness.** Over any field, if the finite family `p`
has no common Boolean zero then it has a Nullstellensatz refutation. -/
theorem exists_refutation (h : ¬ ∃ ρ : σ → Bool, ∀ j, eval (fun k => bit F (ρ k)) (p j) = 0) :
    Nonempty (Refutation p) := by
  classical
  let a : ι ⊕ σ → MvPolynomial σ F := Sum.elim p (booleanAxiom F)
  let I := Ideal.span (Set.range a)
  let q := Ideal.Quotient.mk I
  have hq (k : ι ⊕ σ) : q (a k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_range_self (f := a))
  have hb (i : σ) : q (booleanAxiom F i) = 0 := hq (.inr i)
  have vanish (ρ : σ → Bool) : q (selector ρ) = 0 := by
    obtain ⟨j, hj⟩ : ∃ j, eval (fun k => bit F (ρ k)) (p j) ≠ 0 := by
      by_contra! g
      exact h ⟨ρ, g⟩
    let v := eval (fun k => bit F (ρ k)) (p j)
    have hz : q (selector ρ) * q (C v) = 0 := by
      rw [← map_selector_mul q hb, show q (p j) = 0 from hq (.inl j), mul_zero]
    have hu : q (C v) * q (C v⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hj, map_one, map_one]
    calc
      q (selector ρ) = q (selector ρ) * 1 := (mul_one _).symm
      _ = _ := by rw [← hu, ← mul_assoc, hz, zero_mul]
  have hI : (1 : MvPolynomial σ F) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (show q 1 = 0 by
    rw [← sum_selector (F := F) (σ := σ), map_sum]
    simp [vanish])
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hI
  exact ⟨⟨fun j => c (.inl j), fun i => c (.inr i), by
    simpa only [Fintype.sum_sum_type, a, Sum.elim_inl, Sum.elim_inr] using hc⟩⟩

/-- A refutation exists exactly when there is no common Boolean zero. -/
theorem nonempty_refutation_iff : Nonempty (Refutation p) ↔
    ¬ ∃ ρ : σ → Bool, ∀ j, eval (fun k => bit F (ρ k)) (p j) = 0 := by
  constructor
  · rintro ⟨r⟩ ⟨ρ, h⟩
    exact r.sound ρ h
  · exact exists_refutation

end FiniteRefutations

end Cslib.Logic.Nullstellensatz

namespace Cslib.Logic.LegacyPL.CNFClause

open Cslib.Logic.Nullstellensatz

variable {σ : Type*}

/-- Translate a clause into the product of its falsity factors, sending the natural-number
variable indices to a chosen variable type via `label`. A positive literal contributes
`1 - X`, and a negative literal contributes `X`; the empty product is `1`. -/
noncomputable def nullstellensatzPolynomial (F : Type*) [Field F] (label : ℕ → σ) (c : CNFClause) :
    MvPolynomial σ F :=
  (c.map fun lit => if lit.2 then 1 - X (label lit.1) else X (label lit.1)).prod

/-- The clause polynomial vanishes at a Boolean assignment exactly when the clause is true. -/
theorem eval_nullstellensatzPolynomial_eq_zero_iff (F : Type*) [Field F]
    (label : ℕ → σ) (ρ : σ → Bool) (c : CNFClause) :
    eval (fun i => bit F (ρ i)) (c.nullstellensatzPolynomial F label) = 0 ↔
      c.Satisfies (fun n => ρ (label n)) := by
  induction c with
  | nil => simp [nullstellensatzPolynomial]
  | cons l c ih =>
    rcases l with ⟨n, b⟩
    let factor := if b then (1 : MvPolynomial σ F) - X (label n) else X (label n)
    change eval (fun i => bit F (ρ i))
      (factor * CNFClause.nullstellensatzPolynomial F label c) = 0 ↔ _
    have hl : eval (fun i => bit F (ρ i)) factor = 0 ↔
        CNFLiteral.Satisfies (fun n => ρ (label n)) (n, b) := by
      cases b <;> cases h : ρ (label n) <;> simp [factor, bit, h]
    simp only [map_mul, mul_eq_zero, CNFClause.satisfies_cons, hl, ih]

end Cslib.Logic.LegacyPL.CNFClause

namespace Cslib.Logic.LegacyPL.CNF

open Cslib.Logic.Nullstellensatz

variable {σ : Type*}

/-- The family of clause polynomials indexed by their positions in a CNF formula. -/
noncomputable def nullstellensatzEquations (F : Type*) [Field F] (label : ℕ → σ) (φ : CNF)
    (j : Fin φ.length) : MvPolynomial σ F :=
  CNFClause.nullstellensatzPolynomial F label (φ.get j)

/-- The common Boolean zeros of the clause polynomials are exactly the satisfying assignments
of the formula, when natural-number variable indices are read via `label`. -/
theorem nullstellensatzEquations_vanish_iff (F : Type*) [Field F] (label : ℕ → σ)
    (φ : CNF) (ρ : σ → Bool) :
    (∀ j, eval (fun i => bit F (ρ i)) (φ.nullstellensatzEquations F label j) = 0) ↔
      φ.Satisfies (ρ ∘ label) := by
  simp only [nullstellensatzEquations, CNFClause.eval_nullstellensatzPolynomial_eq_zero_iff,
    Satisfies, Function.comp_def]
  constructor
  · intro h c hc
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hc
    exact h j
  · intro h j
    exact h (φ.get j) (List.get_mem _ _)

/-- There is a certificate for the relabeled equations iff no assignment pulled back along
`label` satisfies the CNF. If labels identify distinct occurring variables, this is not
an equivalence with unsatisfiability of the original formula. -/
theorem nonempty_nullstellensatzRefutation_iff (F : Type*) [Field F] [Fintype σ]
    (label : ℕ → σ) (φ : CNF) :
    Nonempty (Refutation (φ.nullstellensatzEquations F label)) ↔
      ¬ ∃ ρ : σ → Bool, φ.Satisfies (ρ ∘ label) := by
  rw [nonempty_refutation_iff]
  simp only [nullstellensatzEquations_vanish_iff]

/-- A labeling injective on the variables occurring in the formula preserves and
reflects satisfiability. Labels outside that support may coincide. -/
theorem exists_satisfies_comp_label_iff (label : ℕ → σ) (φ : CNF)
    (hinj : Set.InjOn label (↑φ.vars : Set ℕ)) :
    (∃ ρ : σ → Bool, φ.Satisfies (ρ ∘ label)) ↔ CNFSat φ := by
  rw [cnfSat_iff_exists_satisfies]
  refine ⟨fun ⟨ρ, hρ⟩ => ⟨ρ ∘ label, hρ⟩, ?_⟩
  rintro ⟨assignment, h⟩
  classical
  let ρ : σ → Bool := fun k =>
    if hk : ∃ x ∈ φ.vars, label x = k then assignment (Classical.choose hk) else false
  refine ⟨ρ, satisfies_congr ?_ h⟩
  intro x hx
  have hex : ∃ j ∈ φ.vars, label j = label x := ⟨x, hx, rfl⟩
  change assignment x = ρ (label x)
  simp only [ρ, dite_eq_left hex]
  exact congrArg assignment (hinj (Classical.choose_spec hex).1 hx
    (Classical.choose_spec hex).2).symm

/-- Nullstellensatz certificates refute the original CNF when the labels separate every
pair of distinct variables that occur. No injectivity on unused indices is required. -/
theorem nonempty_nullstellensatzRefutation_iff_not_cnfSat (F : Type*) [Field F] [Fintype σ]
    (label : ℕ → σ) (φ : CNF) (hinj : Set.InjOn label (↑φ.vars : Set ℕ)) :
    Nonempty (Refutation (φ.nullstellensatzEquations F label)) ↔ ¬ CNFSat φ := by
  rw [nonempty_nullstellensatzRefutation_iff, exists_satisfies_comp_label_iff label φ hinj]

end Cslib.Logic.LegacyPL.CNF
