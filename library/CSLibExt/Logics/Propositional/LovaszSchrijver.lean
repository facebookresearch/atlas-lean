/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import MathlibExt.Algebra.MvPolynomial.Multilinearize

/-!
# Lovász–Schrijver proof systems

A proof is a sequence of polynomial inequalities with an explicit rule and polynomial at each
line. Addition refers to two earlier lines. Multiplication multiplies an earlier line by a
positive scalar or by one of the variables, including twins: a variable factor must itself be an
earlier line, whereas a positive scalar needs no premise line. The positive semidefinite system
also admits squares without premises. Degree measures the largest total degree of a line,
whereas rank measures nesting of multiplications by variables.

Atserias and Ochremiak restrict the factor of the multiplication rule (5), whose premises are two
inequalities, to "either a positive scalar or a variable" (§2.3, p. 9). Their Sherali–Adams
system is the subsystem of LS in which all multiplications precede all additions, and its proofs
are the static identities (6) (p. 10), which multiply by arbitrary positive scalars. Were the
scalar a premise line, every line derived from the axioms alone without the square rule would have
integer coefficients, and no such line could supply `1 / 2`; so a positive scalar factor needs no
premise line.

## References

* A. Atserias and J. Ochremiak, [Proof complexity meets algebra][ao], §2.3, (2), (4) and (5),
  and “Some proof systems from the literature” (p. 9) with the static form (6) (p. 10), for the
  rules, LS/LS+ restrictions and measures.

[ao]: https://arxiv.org/abs/1711.07320v2
-/

@[expose] public section

namespace Cslib.Logic.LovaszSchrijver

open MvPolynomial

noncomputable section

/-- Two independent polynomial variables for each Boolean variable, an original and a twin. -/
abbrev Variable (σ : Type*) := Sum σ σ

/-- Real polynomials in the original variables and their twins. -/
abbrev Polynomial (σ : Type*) := MvPolynomial (Variable σ) ℝ

/-- The value of an original variable is its Boolean bit, and the value of its twin is the
complementary bit. -/
def assignment {σ : Type*} (a : σ → Bool) : Variable σ → ℝ
  | .inl x => bit ℝ (a x)
  | .inr x => bit ℝ (!(a x))

/-- Equations are represented by both signs; inequalities are represented by their left sides,
with right sides normalized to zero. -/
def hypotheses {σ : Type*} (eqs ineqs : Set (Polynomial σ)) : Set (Polynomial σ) :=
  ineqs ∪ eqs ∪ Neg.neg '' eqs

/-- Reading the two signs of every hypothesized equation recovers exactly equality to zero. -/
theorem satisfies_hypotheses_iff {σ : Type*} (a : σ → Bool)
    (eqs ineqs : Set (Polynomial σ)) :
    (∀ p ∈ hypotheses eqs ineqs, 0 ≤ eval (assignment a) p) ↔
      (∀ p ∈ eqs, eval (assignment a) p = 0) ∧ (∀ p ∈ ineqs, 0 ≤ eval (assignment a) p) := by
  constructor
  · intro h
    refine ⟨?_, fun p hp => h p (.inl (.inl hp))⟩
    intro p hp
    have hn := h (-p) (.inr ⟨p, hp, rfl⟩)
    rw [map_neg] at hn
    exact le_antisymm (neg_nonneg.mp hn) (h p (.inl (.inr hp)))
  · rintro ⟨heq, hineq⟩ p hp
    rcases hp with (hp | hp) | ⟨q, hq, rfl⟩
    · exact hineq p hp
    · rw [heq p hp]
    · rw [map_neg, heq q hq, neg_zero]

/-- The ungated axioms: the two Boolean equations, twin consistency, the lower and upper bounds,
and the constant one. An equation axiom with `negative = true` uses its negated polynomial. -/
inductive Axiom (σ : Type*) where
  /-- Either sign of the Boolean equation of an original or twin variable. -/
  | boolean (x : Variable σ) (negative : Bool)
  /-- Either sign of the equation saying that an original variable and its twin sum to one. -/
  | twins (i : σ) (negative : Bool)
  /-- The variable itself is nonnegative. -/
  | lower (x : Variable σ)
  /-- One minus the variable is nonnegative. -/
  | upper (x : Variable σ)
  /-- The constant one is nonnegative. -/
  | one

/-- Read an axiom as the polynomial on the left of a nonnegativity inequality. -/
def Axiom.polynomial {σ : Type*} : Axiom σ → Polynomial σ
  | .boolean x negative =>
      let p := X x ^ 2 - X x
      if negative then -p else p
  | .twins i negative =>
      let p := X (.inl i) + X (.inr i) - 1
      if negative then -p else p
  | .lower x => X x
  | .upper x => 1 - X x
  | .one => 1

/-- Every permitted axiom is sound on the paired Boolean assignment. -/
theorem Axiom.sound {σ : Type*} (ax : Axiom σ) (a : σ → Bool) :
    0 ≤ eval (assignment a) ax.polynomial := by
  cases ax with
  | boolean x s =>
    cases x with
    | inl i => cases h : a i <;> cases s <;> simp [polynomial, assignment, bit, h]
    | inr i => cases h : a i <;> cases s <;> simp [polynomial, assignment, bit, h]
  | twins i s => cases h : a i <;> cases s <;> simp [polynomial, assignment, bit, h]
  | lower x =>
    cases x with
    | inl i => cases h : a i <;> simp [polynomial, assignment, bit, h]
    | inr i => cases h : a i <;> simp [polynomial, assignment, bit, h]
  | upper x =>
    cases x with
    | inl i => cases h : a i <;> simp [polynomial, assignment, bit, h]
    | inr i => cases h : a i <;> simp [polynomial, assignment, bit, h]
  | one => simp [polynomial]

/-- The ordinary and positive semidefinite systems, distinguished by the square rule. -/
inductive System where
  /-- Ordinary LS, with no square rule. -/
  | ls
  /-- Positive semidefinite LS, allowing the square rule. -/
  | lsPlus
  deriving DecidableEq, Repr

/-- The right factor in a product rule. A scalar factor is legal only if strictly positive. -/
inductive Factor (σ : Type*) where
  /-- A real scalar, whose strict positivity is checked by the rule. -/
  | scalar (c : ℝ)
  /-- An original or twin variable. -/
  | variable (x : Variable σ)

/-- The polynomial represented by a proposed factor. -/
def Factor.polynomial {σ : Type*} : Factor σ → Polynomial σ
  | .scalar c => C c
  | .variable x => X x

/-- The scalar positivity condition; all variable factors are permitted. -/
def Factor.allowed {σ : Type*} : Factor σ → Prop
  | .scalar c => 0 < c
  | .variable _ => True

/-- Multiplication by a variable adds one to the rank; multiplying by a scalar does not. -/
def Factor.rankCost {σ : Type*} : Factor σ → Nat
  | .scalar _ => 0
  | .variable _ => 1

/-- Inference labels of a semialgebraic proof. Parent references are zero-based line positions. -/
inductive Rule (σ : Type*) where
  /-- A hypothesis from the input. -/
  | hypothesis
  /-- A fixed Boolean, twin or bound axiom. -/
  | axiom (ax : Axiom σ)
  /-- An addition with the indicated left and right premises. -/
  | add (left right : Nat)
  /-- A multiplication of the left line by the indicated allowed factor. For a variable factor the
  right line must be that variable; a positive scalar needs no premise line, and for a scalar
  factor the `right` index is unused, kept so that the rule's fields do not depend on the
  factor. -/
  | multiply (left right : Nat) (factor : Factor σ)
  /-- The square of an arbitrary polynomial, with no premises, only in LS+. -/
  | square (p : Polynomial σ)

/-- A labelled line asserts that its polynomial evaluates to a nonnegative real. -/
structure Line (σ : Type*) where
  /-- The polynomial written on the line. -/
  polynomial : Polynomial σ
  /-- The justification, referring to earlier positions when there are premises. -/
  rule : Rule σ

/-- Raw proof data in chronological order. Validity and the final polynomial are checked
separately, so malformed sequences are representable. -/
abbrev Proof (σ : Type*) := Array (Line σ)

namespace Proof

/-- The polynomial of the indicated line, with zero as the default for an absent line. The
validity predicate only permits references to existing earlier lines. -/
def polynomialAt {σ : Type*} (pr : Proof σ) (i : Nat) : Polynomial σ :=
  (pr[i]?.map Line.polynomial).getD 0

/-- Each justification must match its asserted polynomial, and each premise must have a strict
backward reference. A multiplication multiplies its left line by an allowed factor: a variable
factor must be the polynomial of its right line, an earlier line, whereas a positive scalar needs
no premise line, and the right index of a scalar multiplication is not read. This follows
Atserias and Ochremiak, whose LS multiplies by "either a positive scalar or a variable" (§2.3,
p. 9), together with the static form (6) of their Sherali–Adams subsystem (p. 10), whose positive
scalars are arbitrary and so cannot be required to be earlier lines. -/
def ValidAt {σ : Type*} (system : System) (H : Set (Polynomial σ))
    (pr : Proof σ) (i : Nat) : Prop :=
  match pr[i]? with
  | none => False
  | some line => match line.rule with
    | .hypothesis => line.polynomial ∈ H
    | .axiom ax => line.polynomial = ax.polynomial
    | .add j k => j < i ∧ k < i ∧ line.polynomial = pr.polynomialAt j + pr.polynomialAt k
    | .multiply j k factor =>
        j < i ∧ factor.allowed ∧ match factor with
          | .scalar _ => line.polynomial = pr.polynomialAt j * factor.polynomial
          | .variable _ =>
              k < i ∧ pr.polynomialAt k = factor.polynomial ∧
                line.polynomial = pr.polynomialAt j * pr.polynomialAt k
    | .square p => system = .lsPlus ∧ line.polynomial = p ^ 2

/-- A proof of `goal` is nonempty, valid at each line, and ends with `goal`. -/
def Proves {σ : Type*} (pr : Proof σ) (system : System) (H : Set (Polynomial σ))
    (goal : Polynomial σ) : Prop :=
  0 < pr.size ∧ (∀ i < pr.size, pr.ValidAt system H i) ∧ pr.polynomialAt (pr.size - 1) = goal

/-- An LS or LS+ proof whose last polynomial is minus one. -/
def Refutes {σ : Type*} (pr : Proof σ) (system : System) (H : Set (Polynomial σ)) : Prop :=
  pr.Proves system H (-1)

/-- An ordinary LS proof is also valid in LS+, without changing its lines or their measures. -/
theorem Proves.toLSPlus {σ : Type*} {pr : Proof σ} {H : Set (Polynomial σ)}
    {goal : Polynomial σ} (h : pr.Proves .ls H goal) : pr.Proves .lsPlus H goal := by
  refine ⟨h.1, ?_, h.2.2⟩
  intro i hi
  have hv := h.2.1 i hi
  cases hp : pr[i]? with
  | none => simp [ValidAt, hp] at hv
  | some line =>
    cases hr : line.rule <;> simp only [ValidAt, hp, hr] at hv ⊢
    all_goals first | exact hv | cases hv.1

/-- The maximum total degree among the written line polynomials, or zero for an empty proof. -/
def degree {σ : Type*} (pr : Proof σ) : Nat :=
  pr.foldl (fun d line => max d line.polynomial.totalDegree) 0

/-- Degree-bounded LS or LS+ proof, including the quadratic systems at degree two. -/
def ProvesInDegree {σ : Type*} (pr : Proof σ) (system : System) (H : Set (Polynomial σ))
    (goal : Polynomial σ) (d : Nat) : Prop := pr.Proves system H goal ∧ pr.degree ≤ d

/-- A symbol count for expanded monomial notation: one coefficient per nonzero monomial, plus
one symbol per variable occurrence when powers are written as repeated factors. This does not
charge separately for separators, coefficient bit lengths, or the encoding of variable names. -/
def polynomialSize {σ : Type*} (p : Polynomial σ) : Nat :=
  ∑ m ∈ p.support, (1 + m.sum fun _ exp => exp)

/-- Sum of expanded-polynomial symbol counts over the entire proof sequence. -/
def symbolSize {σ : Type*} (pr : Proof σ) : Nat :=
  pr.foldl (fun n line => n + polynomialSize line.polynomial) 0

/-- Maximum number of variable multiplications on a dependency path to a line. A multiplication
by a scalar depends on its left line only. A missing line or a rule with an invalid forward
reference has rank zero. -/
def rankAt {σ : Type*} (pr : Proof σ) (i : Nat) : Nat :=
  match pr[i]?.map Line.rule with
  | some (.add j k) => if j < i ∧ k < i then max (rankAt pr j) (rankAt pr k) else 0
  | some (.multiply j k factor) => match factor with
    | .scalar _ => if j < i then rankAt pr j + factor.rankCost else 0
    | .variable _ =>
        if j < i ∧ k < i then max (rankAt pr j) (rankAt pr k) + factor.rankCost else 0
  | _ => 0
termination_by i

/-- Maximum depth of variable multiplications over all proof lines, or zero for the empty proof. -/
def rank {σ : Type*} (pr : Proof σ) : Nat :=
  (List.range pr.size).foldl (fun r i => max r (pr.rankAt i)) 0

private theorem soundAt {σ : Type*} {pr : Proof σ} {system : System} {H : Set (Polynomial σ)}
    {a : σ → Bool} (hH : ∀ p ∈ H, 0 ≤ eval (assignment a) p)
    (hall : ∀ i < pr.size, pr.ValidAt system H i) (i : Nat) (hi : i < pr.size) :
    0 ≤ eval (assignment a) (pr.polynomialAt i) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have hv := hall i hi
    cases hp : pr[i]? with
    | none => simp [ValidAt, hp] at hv
    | some line =>
      simp only [ValidAt, hp] at hv
      simp only [polynomialAt, hp, Option.map_some, Option.getD_some]
      cases hr : line.rule with
      | hypothesis => exact hH _ (by simpa only [hr] using hv)
      | «axiom» ax =>
        simp only [hr] at hv
        rw [hv]
        exact ax.sound a
      | add j k =>
        simp only [hr] at hv
        obtain ⟨hj, hk, hline⟩ := hv
        rw [hline, map_add]
        exact add_nonneg (ih j hj (hj.trans hi)) (ih k hk (hk.trans hi))
      | multiply j k factor =>
        cases factor with
        | scalar c =>
          simp only [hr, Factor.allowed, Factor.polynomial] at hv
          obtain ⟨hj, hc, hline⟩ := hv
          rw [hline, map_mul, eval_C]
          exact mul_nonneg (ih j hj (hj.trans hi)) hc.le
        | «variable» x =>
          simp only [hr] at hv
          obtain ⟨hj, _, hk, _, hline⟩ := hv
          rw [hline, map_mul]
          exact mul_nonneg (ih j hj (hj.trans hi)) (ih k hk (hk.trans hi))
      | square p =>
        simp only [hr] at hv
        rw [hv.2, map_pow]
        exact sq_nonneg _

/-- Every Boolean model of the hypotheses satisfies the conclusion of an LS or LS+ proof. -/
theorem Proves.sound {σ : Type*} {pr : Proof σ} {system : System} {H : Set (Polynomial σ)}
    {goal : Polynomial σ} (h : pr.Proves system H goal) (a : σ → Bool)
    (hH : ∀ p ∈ H, 0 ≤ eval (assignment a) p) : 0 ≤ eval (assignment a) goal := by
  have hi : pr.size - 1 < pr.size := by have := h.1; omega
  rw [← h.2.2]
  exact soundAt hH h.2.1 _ hi

/-- A refutation rules out every paired Boolean model of the input hypotheses. -/
theorem Refutes.unsatisfiable {σ : Type*} {pr : Proof σ} {system : System}
    {H : Set (Polynomial σ)} (h : pr.Refutes system H) :
    ¬ ∃ a : σ → Bool, ∀ p ∈ H, 0 ≤ eval (assignment a) p := by
  rintro ⟨a, ha⟩
  have hn : 0 ≤ eval (assignment a) (-1 : Polynomial σ) := Proves.sound h a ha
  exact (not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)) (by simpa using hn)

end Proof

end

end Cslib.Logic.LovaszSchrijver
