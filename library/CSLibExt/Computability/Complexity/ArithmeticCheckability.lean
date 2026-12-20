/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import MathlibExt.Computability.SemialgebraicInstance
public import CSLibExt.Computability.Complexity.RelativizedClasses

/-!
# The arithmetic checkability axiom

Polynomial families over the integers and their polynomial-time computability, with and without
an oracle; the classes $\mathsf{ALG}\text{-}\mathsf{PF}$ and $\mathsf{ALG}\text{-}\mathsf{PF}^*$
and their versions relative to an oracle; the weak and strong arithmetic checkability axioms
$\mathrm{ACT}$ and $\mathrm{ACT}^*$; the oracles consistent with them; and self-algebrizing
oracles.

A bitstring $x_1 \cdots x_n$ is read as the point $(x_1, \dots, x_n)$ of
$\{0,1\}^n \subseteq \mathbb{Z}^n$, with true as $1$ and false as $0$ (`evalBits`). Relative to
an oracle, every polynomial-time computation of a definition gets access to the oracle
(`Cslib.Complexity.Classes.IsPolyTimeWithOracle`). A polynomial family used as an oracle
(`familyOracle`) answers each integer point with the integer value there; the running time of a
machine with such an oracle is polynomial in the length of its input together with the queries
and integer answers it has received, with no bound on the size of the answers.

Source: Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova, "An Axiomatic Approach
to Algebrization", *Proceedings of the 41st ACM Symposium on Theory of Computing (STOC 2009)*,
2009, https://doi.org/10.1145/1536414.1536509 (Definition 2.1, Section 2).
-/

@[expose] public section

namespace Cslib.Complexity.ArithmeticCheckability

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt (BitstringEncoding)
open MetaMathlibExt.BitstringEncoding (bitDecode)
open Cslib.Complexity.Classes (PWithOracle NPWithOracle IsPolyTimeWithOracle)

/-- **Polynomial families.** A sequence $(f_n)_{n \in \mathbb{N}}$, where $f_n$ is a polynomial with
integer coefficients in the $n$ variables $y_1, \dots, y_n$, and so a map
$f_n : \mathbb{Z}^n \to \mathbb{Z}$, is a polynomial family when its total degree is $n^{O(1)}$:
there is a polynomial $p$ with natural-number coefficients such that $f_n$ has total degree at most
$p(n)$ for every $n$.

Source: Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova, "An Axiomatic Approach to
Algebrization", *Proceedings of the 41st ACM Symposium on Theory of Computing (STOC 2009)*, 2009,
https://doi.org/10.1145/1536414.1536509 (Definition 2.1, Section 2). -/
def IsPolynomialFamily (f : (n : ℕ) → MvPolynomial (Fin n) ℤ) : Prop :=
  ∃ p : Polynomial ℕ, ∀ n, (f n).totalDegree ≤ p.eval n

/-- **Value of a polynomial family at a bitstring.** For a sequence $(f_n)$ of polynomials with
integer coefficients, $f_n$ in $n$ variables, and a bitstring $w = w_1 \cdots w_k$, this is the
integer $f_k(w_1, \dots, w_k)$, where each bit $w_i$ is read as $1$ if it is true and as $0$ if it
is false. So for bitstrings $x$ of length $n$ and $y$ of length $m$, the value at the concatenation
$xy$ is $f_{n+m}(x, y)$.

Source: Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova, "An Axiomatic Approach to
Algebrization", *Proceedings of the 41st ACM Symposium on Theory of Computing (STOC 2009)*, 2009,
https://doi.org/10.1145/1536414.1536509 (Definition 2.1, Section 2). -/
noncomputable def evalBits (f : (n : ℕ) → MvPolynomial (Fin n) ℤ) (w : List Bool) : ℤ :=
  MvPolynomial.eval (fun i => if w.get i then 1 else 0) (f w.length)

/-- **Polynomial-time computable polynomial families.** A sequence $(f_n)$ of polynomials with
integer coefficients, $f_n$ in $n$ variables, is polynomial-time computable when the function
$F(n, y_1, \dots, y_n) = f_n(y_1, \dots, y_n)$ is in $\mathsf{FP}$: there is a polynomial-time
computable function $F$ from pairs of a natural number and a list of integers to integers such that
$F(n, (y_1, \dots, y_n)) = f_n(y_1, \dots, y_n)$ for every $n$ and every
$(y_1, \dots, y_n) \in \mathbb{Z}^n$. Polynomial time is with respect to the canonical bitstring
encodings, which write a natural number in binary and an integer as its sign and the binary
expansion of its absolute value.

Source: Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova, "An Axiomatic Approach to
Algebrization", *Proceedings of the 41st ACM Symposium on Theory of Computing (STOC 2009)*, 2009,
https://doi.org/10.1145/1536414.1536509 (Definition 2.1, Section 2). -/
def IsPolyTimeFamily (f : (n : ℕ) → MvPolynomial (Fin n) ℤ) : Prop :=
  ∃ F : ℕ × List ℤ → ℤ, IsPolyTime F ∧
    ∀ n (y : Fin n → ℤ), F (n, List.ofFn y) = MvPolynomial.eval y (f n)

/-- **Polynomial-time computable polynomial families relative to an oracle.** Let $O$ be an oracle
answering each bitstring with an element of a type $\gamma$ with a canonical bitstring encoding. A
sequence $(f_n)$ of polynomials with integer coefficients, $f_n$ in $n$ variables, is
polynomial-time computable with oracle $O$ (it is in $\mathsf{P}^O$) when the function
$F(n, y_1, \dots, y_n) = f_n(y_1, \dots, y_n)$ is in $\mathsf{FP}^O$: there is a function $F$ from
pairs of a natural number and a list of integers to integers, computable in polynomial time with
oracle $O$ with respect to the canonical bitstring encodings, such that
$F(n, (y_1, \dots, y_n)) = f_n(y_1, \dots, y_n)$ for every $n$ and every
$(y_1, \dots, y_n) \in \mathbb{Z}^n$. Polynomial time with oracle $O$ is measured in the length of
the input together with the queries and answers received so far, so long answers lengthen the time
allowed.

Source: Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova, "An Axiomatic Approach to
Algebrization", *Proceedings of the 41st ACM Symposium on Theory of Computing (STOC 2009)*, 2009,
https://doi.org/10.1145/1536414.1536509 (Definition 2.1, Section 2). -/
def IsPolyTimeFamilyWithOracle {γ : Type} [BitstringEncoding γ] (O : List Bool → γ)
    (f : (n : ℕ) → MvPolynomial (Fin n) ℤ) : Prop :=
  ∃ F : ℕ × List ℤ → ℤ, IsPolyTimeWithOracle O F ∧
    ∀ n (y : Fin n → ℤ), F (n, List.ofFn y) = MvPolynomial.eval y (f n)

/-- **A polynomial family as an oracle.** For a sequence $(f_n)$ of polynomials with integer
coefficients, $f_n$ in $n$ variables, this oracle answers each bitstring with an integer: if the
bitstring decodes, under the canonical bitstring encoding of lists of integers, to a list
$(y_1, \dots, y_n)$, the answer is $f_n(y_1, \dots, y_n)$; otherwise the answer is $0$. The
canonical encoding writes an integer as its sign and the binary expansion of its absolute value.

Source: Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova, "An Axiomatic Approach to
Algebrization", *Proceedings of the 41st ACM Symposium on Theory of Computing (STOC 2009)*, 2009,
https://doi.org/10.1145/1536414.1536509 (Definition 2.1, Section 2), for polynomial families, the
sequences this oracle is used with. The source also uses such families as oracles (Theorem 2.3,
Section 2) but does not fix how a machine queries them; this convention, an encoded list of integers
in and the value of the family there out, with the answer $0$ on a bitstring that encodes no list,
is derived here. -/
noncomputable def familyOracle (f : (n : ℕ) → MvPolynomial (Fin n) ℤ) (s : List Bool) : ℤ :=
  match bitDecode (α := List ℤ) s with
  | some y => MvPolynomial.eval y.get (f y.length)
  | none => 0

/-- **The class ALG-PF.** $\mathsf{ALG}\text{-}\mathsf{PF}$ is the class of decision problems $L$
for which there are a polynomial family $(f_n)$ (polynomials with integer coefficients, $f_n$ in $n$
variables, of total degree at most $p(n)$ for a polynomial $p$) that is polynomial-time computable
(the function $F(n, y_1, \dots, y_n) = f_n(y_1, \dots, y_n)$ is in $\mathsf{FP}$) and a function
$m : \mathbb{N} \to \mathbb{N}$ that is polynomially bounded ($m(n) \le p'(n)$ for every $n$, for a
polynomial $p'$) and polynomial-time computable (the map sending a bitstring $u$ to $m(|u|)$ is
polynomial-time computable), such that for every bitstring $x$, of length $n$, $L(x)$ is true if and
only if some $y \in \{0,1\}^{m(n)}$ has $f_{n+m(n)}(x, y) \ne 0$. Here $(x, y)$ is the point of
$\{0,1\}^{n+m(n)} \subseteq \mathbb{Z}^{n+m(n)}$ with true read as $1$ and false as $0$.

Source: Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova, "An Axiomatic Approach to
Algebrization", *Proceedings of the 41st ACM Symposium on Theory of Computing (STOC 2009)*, 2009,
https://doi.org/10.1145/1536414.1536509 (Definition 2.1, Section 2). -/
def ALGPF : DecisionComplexityClass :=
  {L | ∃ f : (n : ℕ) → MvPolynomial (Fin n) ℤ, ∃ m : ℕ → ℕ,
    IsPolynomialFamily f ∧ IsPolyTimeFamily f ∧
    (∃ p : Polynomial ℕ, ∀ n, m n ≤ p.eval n) ∧ IsPolyTime (fun u : List Bool => m u.length) ∧
    ∀ x, L x = true ↔ ∃ y : List Bool, y.length = m x.length ∧ evalBits f (x ++ y) ≠ 0}

/-- **The class ALG-PF∗.** $\mathsf{ALG}\text{-}\mathsf{PF}^*$ is the class of decision problems $L$
for which there are a polynomial family $(f_n)$ (polynomials with integer coefficients, $f_n$ in $n$
variables, of total degree at most $p(n)$ for a polynomial $p$) that is polynomial-time computable
(the function $F(n, y_1, \dots, y_n) = f_n(y_1, \dots, y_n)$ is in $\mathsf{FP}$), a function
$m : \mathbb{N} \to \mathbb{N}$ that is polynomially bounded ($m(n) \le p'(n)$ for every $n$, for a
polynomial $p'$) and polynomial-time computable (the map sending a bitstring $u$ to $m(|u|)$ is
polynomial-time computable), and a polynomial-time computable function $g$ on bitstrings with
$|g(x)| = m(|x|)$ for every bitstring $x$, written $g_n : \{0,1\}^n \to \{0,1\}^{m(n)}$ on
bitstrings of length $n$, such that for every bitstring $x$ of length $n$:
$f_{n+m(n)}(x, g_n(x)) = 1$ if $L(x)$ is true; $f_{n+m(n)}(x, g_n(x)) = 0$ if $L(x)$ is false; and
$f_{n+m(n)}(x, y) = 0$ for every $y \in \{0,1\}^{m(n)}$ with $y \ne g_n(x)$. Bits are read as
integers, true as $1$ and false as $0$.

Source: Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova, "An Axiomatic Approach to
Algebrization", *Proceedings of the 41st ACM Symposium on Theory of Computing (STOC 2009)*, 2009,
https://doi.org/10.1145/1536414.1536509 (Definition 2.1, Section 2). -/
def ALGPFStar : DecisionComplexityClass :=
  {L | ∃ f : (n : ℕ) → MvPolynomial (Fin n) ℤ, ∃ m : ℕ → ℕ, ∃ g : List Bool → List Bool,
    IsPolynomialFamily f ∧ IsPolyTimeFamily f ∧
    (∃ p : Polynomial ℕ, ∀ n, m n ≤ p.eval n) ∧ IsPolyTime (fun u : List Bool => m u.length) ∧
    IsPolyTime g ∧ (∀ x, (g x).length = m x.length) ∧
    ∀ x, (L x = true → evalBits f (x ++ g x) = 1) ∧
      (L x = false → evalBits f (x ++ g x) = 0) ∧
      ∀ y : List Bool, y.length = m x.length → y ≠ g x → evalBits f (x ++ y) = 0}

/-- **The class ALG-PF relative to an oracle.** Let $O$ be an oracle answering each bitstring with
an element of a type $\gamma$ with a canonical bitstring encoding. The class
$\mathsf{ALG}\text{-}\mathsf{PF}^O$ is $\mathsf{ALG}\text{-}\mathsf{PF}$ with every polynomial-time
computation given access to $O$: it is the class of decision problems $L$ for which there are a
polynomial family $(f_n)$ (polynomials with integer coefficients, $f_n$ in $n$ variables, of total
degree at most $p(n)$ for a polynomial $p$) whose function
$F(n, y_1, \dots, y_n) = f_n(y_1, \dots, y_n)$ is in $\mathsf{FP}^O$, and a function
$m : \mathbb{N} \to \mathbb{N}$ with $m(n) \le p'(n)$ for every $n$, for a polynomial $p'$, such
that the map sending a bitstring $u$ to $m(|u|)$ is in $\mathsf{FP}^O$, such that for every
bitstring $x$, of length $n$, $L(x)$ is true if and only if some $y \in \{0,1\}^{m(n)}$ has
$f_{n+m(n)}(x, y) \ne 0$. Bits are read as integers, true as $1$ and false as $0$. Polynomial time
with oracle $O$ is measured in the length of the input together with the queries and answers
received so far, so long answers lengthen the time allowed.

Source: Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova, "An Axiomatic Approach to
Algebrization", *Proceedings of the 41st ACM Symposium on Theory of Computing (STOC 2009)*, 2009,
https://doi.org/10.1145/1536414.1536509 (Definition 2.1, Section 2). -/
def ALGPFWithOracle {γ : Type} [BitstringEncoding γ] (O : List Bool → γ) :
    DecisionComplexityClass :=
  {L | ∃ f : (n : ℕ) → MvPolynomial (Fin n) ℤ, ∃ m : ℕ → ℕ,
    IsPolynomialFamily f ∧ IsPolyTimeFamilyWithOracle O f ∧
    (∃ p : Polynomial ℕ, ∀ n, m n ≤ p.eval n) ∧
    IsPolyTimeWithOracle O (fun u : List Bool => m u.length) ∧
    ∀ x, L x = true ↔ ∃ y : List Bool, y.length = m x.length ∧ evalBits f (x ++ y) ≠ 0}

/-- **The class ALG-PF∗ relative to an oracle.** Let $O$ be an oracle answering each bitstring with
an element of a type $\gamma$ with a canonical bitstring encoding. The class
$\mathsf{ALG}\text{-}\mathsf{PF}^{*O}$ is $\mathsf{ALG}\text{-}\mathsf{PF}^*$ with every
polynomial-time computation given access to $O$: it is the class of decision problems $L$ for which
there are a polynomial family $(f_n)$ (polynomials with integer coefficients, $f_n$ in $n$
variables, of total degree at most $p(n)$ for a polynomial $p$) whose function
$F(n, y_1, \dots, y_n) = f_n(y_1, \dots, y_n)$ is in $\mathsf{FP}^O$, a function
$m : \mathbb{N} \to \mathbb{N}$ with $m(n) \le p'(n)$ for every $n$, for a polynomial $p'$, such
that the map sending a bitstring $u$ to $m(|u|)$ is in $\mathsf{FP}^O$, and a function $g$ on
bitstrings in $\mathsf{FP}^O$ with $|g(x)| = m(|x|)$ for every bitstring $x$, written
$g_n : \{0,1\}^n \to \{0,1\}^{m(n)}$ on bitstrings of length $n$, such that for every bitstring $x$
of length $n$: $f_{n+m(n)}(x, g_n(x)) = 1$ if $L(x)$ is true; $f_{n+m(n)}(x, g_n(x)) = 0$ if $L(x)$
is false; and $f_{n+m(n)}(x, y) = 0$ for every $y \in \{0,1\}^{m(n)}$ with $y \ne g_n(x)$. Bits are
read as integers, true as $1$ and false as $0$. Polynomial time with oracle $O$ is measured in the
length of the input together with the queries and answers received so far, so long answers lengthen
the time allowed.

Source: Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova, "An Axiomatic Approach to
Algebrization", *Proceedings of the 41st ACM Symposium on Theory of Computing (STOC 2009)*, 2009,
https://doi.org/10.1145/1536414.1536509 (Definition 2.1, Section 2). -/
def ALGPFStarWithOracle {γ : Type} [BitstringEncoding γ] (O : List Bool → γ) :
    DecisionComplexityClass :=
  {L | ∃ f : (n : ℕ) → MvPolynomial (Fin n) ℤ, ∃ m : ℕ → ℕ, ∃ g : List Bool → List Bool,
    IsPolynomialFamily f ∧ IsPolyTimeFamilyWithOracle O f ∧
    (∃ p : Polynomial ℕ, ∀ n, m n ≤ p.eval n) ∧
    IsPolyTimeWithOracle O (fun u : List Bool => m u.length) ∧
    IsPolyTimeWithOracle O g ∧ (∀ x, (g x).length = m x.length) ∧
    ∀ x, (L x = true → evalBits f (x ++ g x) = 1) ∧
      (L x = false → evalBits f (x ++ g x) = 0) ∧
      ∀ y : List Bool, y.length = m x.length → y ≠ g x → evalBits f (x ++ y) = 0}

/-- **The weak arithmetic checkability axiom.** $\mathrm{ACT}$ is the statement
$\mathsf{NP} = \mathsf{ALG}\text{-}\mathsf{PF}$.

Source: Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova, "An Axiomatic Approach to
Algebrization", *Proceedings of the 41st ACM Symposium on Theory of Computing (STOC 2009)*, 2009,
https://doi.org/10.1145/1536414.1536509 (Definition 2.1, Section 2). -/
def ACT : Prop :=
  NP = ALGPF

/-- **The strong arithmetic checkability axiom.** $\mathrm{ACT}^*$ is the statement
$\mathsf{P} = \mathsf{ALG}\text{-}\mathsf{PF}^*$.

Source: Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova, "An Axiomatic Approach to
Algebrization", *Proceedings of the 41st ACM Symposium on Theory of Computing (STOC 2009)*, 2009,
https://doi.org/10.1145/1536414.1536509 (Definition 2.1, Section 2). -/
def ACTStar : Prop :=
  P = ALGPFStar

/-- **Oracles consistent with ACT.** An oracle $A$, a function from bitstrings to booleans, is
consistent with $\mathrm{ACT}$ when $\mathsf{NP}^A = \mathsf{ALG}\text{-}\mathsf{PF}^A$.

Source: Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova, "An Axiomatic Approach to
Algebrization", *Proceedings of the 41st ACM Symposium on Theory of Computing (STOC 2009)*, 2009,
https://doi.org/10.1145/1536414.1536509 (Definition 2.1, Section 2). -/
def ConsistentWithACT (A : List Bool → Bool) : Prop :=
  NPWithOracle A = ALGPFWithOracle A

/-- **Oracles consistent with ACT∗.** An oracle $A$, a function from bitstrings to booleans, is
consistent with $\mathrm{ACT}^*$ when $\mathsf{P}^A = \mathsf{ALG}\text{-}\mathsf{PF}^{*A}$.

Source: Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova, "An Axiomatic Approach to
Algebrization", *Proceedings of the 41st ACM Symposium on Theory of Computing (STOC 2009)*, 2009,
https://doi.org/10.1145/1536414.1536509 (Definition 2.1, Section 2). -/
def ConsistentWithACTStar (A : List Bool → Bool) : Prop :=
  PWithOracle A = ALGPFStarWithOracle A

/-- **Extension of an oracle under projection.** A sequence $(\tilde A_n)$ of polynomials with
integer coefficients, $\tilde A_n$ in $n$ variables, extends an oracle $A$, a function from
bitstrings to booleans, under projection when $\tilde A_{n+1}(0, x_1, \dots, x_n) = A(x)$ for every
bitstring $x = x_1 \cdots x_n$, where each bit $x_i$ and the value $A(x)$ are read as $1$ if true
and as $0$ if false.

Source: Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova, "An Axiomatic Approach to
Algebrization", *Proceedings of the 41st ACM Symposium on Theory of Computing (STOC 2009)*, 2009,
https://doi.org/10.1145/1536414.1536509 (Definition 2.1, Section 2). -/
def ExtendsUnderProjection (Aext : (n : ℕ) → MvPolynomial (Fin n) ℤ) (A : List Bool → Bool) :
    Prop :=
  ∀ x : List Bool, evalBits Aext (false :: x) = if A x then 1 else 0

/-- **Self-algebrizing oracles.** An oracle $A$, a function from bitstrings to booleans, is
self-algebrizing when some polynomial family $\tilde A \in \mathsf{P}^A$ extends $A$ under
projection: there is a sequence $(\tilde A_n)$ of polynomials with integer coefficients,
$\tilde A_n$ in $n$ variables, of total degree at most $p(n)$ for a polynomial $p$, such that the
function $F(n, y_1, \dots, y_n) = \tilde A_n(y_1, \dots, y_n)$ is in $\mathsf{FP}^A$ and
$\tilde A_{n+1}(0, x_1, \dots, x_n) = A(x)$ for every bitstring $x = x_1 \cdots x_n$, where each bit
$x_i$ and the value $A(x)$ are read as $1$ if true and as $0$ if false.

Source: Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova, "An Axiomatic Approach to
Algebrization", *Proceedings of the 41st ACM Symposium on Theory of Computing (STOC 2009)*, 2009,
https://doi.org/10.1145/1536414.1536509 (Definition 2.1, Section 2). -/
def IsSelfAlgebrizing (A : List Bool → Bool) : Prop :=
  ∃ Aext : (n : ℕ) → MvPolynomial (Fin n) ℤ, IsPolynomialFamily Aext ∧
    IsPolyTimeFamilyWithOracle A Aext ∧ ExtendsUnderProjection Aext A

end Cslib.Complexity.ArithmeticCheckability
