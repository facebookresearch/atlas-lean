/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.DecodedSearch
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Explicit Chevalley search problems

`chevalleySearch` gives the three bitstring search relations for a prime `p`. The input
retains the summands of each polynomial in order, including repetitions. `cwPolynomial` is
its system's reduced Chevalley–Warning polynomial, whereas `Choice` indexes terms of the
symbolic expansion before collecting like terms.
-/

@[expose] public section

namespace Cslib.Complexity.ModularTotalSearch

open Cslib.SearchProblemsWanted (SearchRel)
open MetaMathlibExt.BitstringEncoding (bitEncode)

namespace Chevalley

-- A row lists monic monomials by their exponent vectors. The given point fixes the dimension.
abbrev ExplicitSystem := List (List (List ℕ))
abbrev Input := ExplicitSystem × List ℕ
abbrev SymmetryInput := Input × ExplicitSystem × List ℕ
abbrev Answer := Bool × List Bool

variable (p n : ℕ)

noncomputable def polynomial (row : List (List ℕ)) : MvPolynomial (Fin n) (ZMod p) :=
  (row.map fun a => MvPolynomial.monomial
    (Finsupp.equivFunOnFinite.symm fun j : Fin n => a[j.val]?.getD 0) (1 : ZMod p)).sum

def zeros (f : ExplicitSystem) : Set (Fin n → ZMod p) :=
  {x | ∀ row ∈ f, MvPolynomial.eval x (polynomial p n row) = 0}

-- Normal exponents modulo X^p - X, retaining zero rather than treating it as p - 1.
def reduceExponent (e : ℕ) : ℕ := if e = 0 then 0 else (e - 1) % (p - 1) + 1

noncomputable def cwPolynomial (f : ExplicitSystem) : MvPolynomial (Fin n) (ZMod p) :=
  let P := (f.map fun row => 1 - polynomial p n row ^ (p - 1)).prod
  ∑ d ∈ P.support, MvPolynomial.monomial
    (Finsupp.equivFunOnFinite.symm fun j => reduceExponent p (d j)) (P.coeff d)

-- For each factor take 1, or select a summand by position in each of p - 1 ordered copies.
abbrev Choice (f : ExplicitSystem) :=
  (i : Fin f.length) → Option (Fin (p - 1) → Fin (f.get i).length)

def choiceCode {f : ExplicitSystem} (c : Choice p f) : List (List ℕ) :=
  List.ofFn fun i => match c i with
    | none => []
    | some a => List.ofFn fun k => (a k).val

def termExponent {f : ExplicitSystem} (c : Choice p f) (j : Fin n) : ℕ :=
  reduceExponent p (∑ i, match c i with
    | none => 0
    | some a => ∑ k, ((f.get i).get (a k))[j.val]?.getD 0)

def MaxDegree (f : ExplicitSystem) (y : Answer) : Prop :=
  ∃ c : Choice p f, y = (false, bitEncode (choiceCode p c)) ∧
    ∀ j, termExponent p n c j = p - 1

def point (s : List ℕ) : Fin s.length → ZMod p := fun i => s.get i

def Valid (I : Input) : Prop :=
  (∀ t ∈ I.2, t < p) ∧ (∀ row ∈ I.1, ∀ a ∈ row, a.length = I.2.length) ∧
    point p I.2 ∈ zeros p I.2.length I.1

def PointAnswer (S : Set (Fin n → ZMod p)) (y : Answer) : Prop :=
  ∃ x ∈ S, y = (true, bitEncode (List.ofFn fun j => (x j).val))

def AnotherZero (I : Input) (y : Answer) : Prop :=
  PointAnswer p I.2.length (zeros p I.2.length I.1 \ {point p I.2}) y

def DegreeFailure (I : Input) (y : Answer) : Prop :=
  let d := (I.1.map fun row => (polynomial p I.2.length row).totalDegree).sum
  I.2.length ≤ d ∧ y = (false, bitEncode d)

def PermutationCode (s : List ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  orderOf σ = p ∧ s = List.ofFn fun j => (σ j).val

def SymmetryValid (I : SymmetryInput) : Prop :=
  Valid p I.1 ∧ Valid p (I.2.1, I.1.2) ∧ ∃ σ, PermutationCode p I.1.2.length I.2.2 σ

def SymmetrySolution (I : SymmetryInput) (y : Answer) : Prop :=
  let ((g, s), h, perm) := I
  let G := zeros p s.length g
  let H := zeros p s.length h
  MaxDegree p s.length g y ∨
    (∃ σ, PermutationCode p s.length perm σ ∧
      PointAnswer p s.length {x ∈ G \ H | x ∘ σ.symm ∉ (G \ H) \ {x}} y) ∨
    PointAnswer p s.length ((G ∩ H) \ {point p s}) y

inductive Variant where
  | chevalley
  | general
  | withSymmetry

end Chevalley

open Chevalley

/-- **Chevalley search problems.** Fix a prime $p$. An explicit system $f$ over $\mathbb F_p$
lists each of its $m$ polynomials as a sum of monic monomials in $n$ variables. Write $V_f$ for
their common zero set. In $\mathrm{CW}_f=\prod_i(1-f_i^{p-1})$ modulo $X_j^p-X_j$, a monic
monomial is specified without cancellation: for each factor take $1$ or choose one summand
in each of the $p-1$ copies of $f_i$, at most $m(p-1)$ choices of summands altogether. It is
max-degree when its reduced monomial is $\prod_j X_j^{p-1}$, ignoring the sign.

* CHEVALLEY takes $(f,x^*)$ with $x^*\in V_f$. Return the degree sum $d=\sum_i\deg f_i$ if
  $d\ge n$, or a point of $V_f\setminus\{x^*\}$. Degrees are total degrees, with $\deg 0=0$.
* GENERAL-CHEVALLEY takes the same input. Return a max-degree monomial of $\mathrm{CW}_f$
  or a point of $V_f\setminus\{x^*\}$.
* CHEVALLEY-WITH-SYMMETRY takes $((g,x^*),h,\sigma)$ with $x^*\in V_g\cap V_h$ and a
  coordinate permutation of order $p$. Return a max-degree monomial of $\mathrm{CW}_g$,
  a point $x\in V_g\setminus V_h$ with $x\circ\sigma^{-1}\notin (V_g\setminus V_h)\setminus\{x\}$,
  or a point of $(V_g\cap V_h)\setminus\{x^*\}$.

Use canonical bitstring encodings: monomials list $n$ natural exponents, points list $n$
least nonnegative residues, and permutations list images. An answer pairs a bit (true for
points only) with the encoding of the point, degree sum or list of choices. Each choice is
empty for $1$, otherwise a list of summand indices. Indices start at zero. Invalid inputs
have exactly the empty bitstring as answer.

Source: [M. Göös, P. Kamath, K. Sotiraki and M. Zampetakis, *On the Complexity of Modulo-q
Arguments and the Chevalley–Warning Theorem* (CHEVALLEY, GENERAL-CHEVALLEY and
CHEVALLEY-WITH-SYMMETRY definitions)][goos2020chevalleywarning] (not read; unverified). -/
noncomputable def chevalleySearch (p : Nat.Primes) : Variant → SearchRel
  | .chevalley => decodedSearch (Valid p) fun _ I y => DegreeFailure p I y ∨ AnotherZero p I y
  | .general => decodedSearch (Valid p) fun _ I y =>
      MaxDegree p I.2.length I.1 y ∨ AnotherZero p I y
  | .withSymmetry => decodedSearch (SymmetryValid p) fun _ => SymmetrySolution p

end Cslib.Complexity.ModularTotalSearch
