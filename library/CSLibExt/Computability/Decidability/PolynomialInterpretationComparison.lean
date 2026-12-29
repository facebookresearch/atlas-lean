/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Computability.Primrec.List
public import Mathlib.ModelTheory.Syntax

/-!
# Encoded comparisons of polynomial interpretations

A polynomial interpretation of a signature and two terms $s$ and $t$ make up an instance of the
question whether $P_s > P_t$, that is, whether $P_s(a) > P_t(a)$ at every assignment $a$ of
positive integers to the variables. Mathlib's first-order terms carry no `Primcodable`
structure, and a polynomial interpretation is a function on all the function symbols of a
language, so neither is, as it stands, the input of a computable function. This module gives such
instances as concrete data with a `Primcodable` structure.

The signature is the first-order language $\mathcal{L}$ whose function symbols of arity $n$ are
the symbols $f_{n,j}$ for $j \in \mathbb{N}$, with no relation symbols, and the variables are the
natural numbers. An encoded comparison consists of

* a table of entries $((n, j), p)$, the first entry for $(n, j)$ giving the symbol $f_{n,j}$ the
  polynomial of the monomial list $p$, the sum of the monomials $c \, X_1^{e_1} \cdots X_n^{e_n}$
  over the pairs $(e, c)$ in $p$, where an exponent missing from $e$ reads as $0$ and the entries
  of $e$ after the $n$-th are ignored; a symbol with no entry gets the polynomial
  $1 + X_1 + \cdots + X_n$;
* the two terms, each a list of nodes: a variable $x$, or a symbol $f_{n,j}$ applied to argument
  nodes given by their indices, of which the first $n$ count; the last node is the root. Every
  list is accepted: an argument that is missing or that is not the index of an earlier node reads
  as the variable $0$, and the empty list denotes the variable $0$.

## Main definitions

* `TermNode`, `termAt`, `toTerm`: term nodes and the term of a node list.
* `polyOf`: the polynomial of a monomial list.
* `EncodedComparison`, `EncodedComparison.symbolPoly`: encoded comparisons and the polynomials
  they give to the symbols.

## Implementation notes

Terms are encoded as lists of nodes in the way regular expressions are in
`Cslib.Language.EncodedRegex` (`regexAt`, `toRegex`): an argument that is not an earlier node reads
as a default, and the last node is the root. `polyOf` is adapted from
`Cslib.Decidability.HilbertTenth.H10Input.poly`, which reads the same monomial lists, with a missing
exponent read as $0$, but takes each coefficient as the code of an element of a subring of a
commutative ring; it is not reused because a polynomial interpretation has natural-number
coefficients. The language $\mathcal{L}$ is written as an anonymous structure through a local
notation, so that its function symbols are natural numbers by reduction, in every module that writes
it the same way. The bijections `TermNode.equivSum` and `EncodedComparison.equivProd` with sums,
products and lists give the `Primcodable` instances; `Primrec` facts about encoded comparisons
transfer through them with Mathlib's `Primrec.of_equiv` and `Primrec.of_equiv_symm`, together with
the `simp` lemmas that evaluate the two bijections.
-/

public section

namespace Cslib.Decidability.PolynomialInterpretationComparison

open FirstOrder MvPolynomial

-- The language with the function symbols `f_{n,j}` (`j : ℕ`) of each arity `n` and no relation
-- symbols.
local notation "𝓛" => FirstOrder.Language.mk (fun _ => ℕ) (fun _ => Empty)

/-! ### Terms as lists of nodes -/

/-- **Term node.** A node of an encoded term: a variable $x \in \mathbb{N}$, or the function
symbol $f_{n,j}$ of arity $n$ and index $j$ applied to a list of argument nodes, given by their
indices.

Source: derived here. -/
inductive TermNode where
  /-- The variable $x$. -/
  | var (x : ℕ)
  /-- The symbol $f_{n,j}$ applied to the nodes whose indices are listed. -/
  | app (n j : ℕ) (args : List ℕ)

/-- **Term nodes as a sum type.** The bijection between term nodes and
$\mathbb{N} \oplus ((\mathbb{N} \times \mathbb{N}) \times \mathrm{List}\ \mathbb{N})$ that sends
the variable node $x$ to $x$ and the node of the symbol $f_{n,j}$ with argument list $l$ to
$((n, j), l)$.

Source: derived here. -/
def TermNode.equivSum : TermNode ≃ ℕ ⊕ (ℕ × ℕ) × List ℕ where
  toFun
    | .var x => .inl x
    | .app n j args => .inr ((n, j), args)
  invFun
    | .inl x => .var x
    | .inr ((n, j), args) => .app n j args
  left_inv t := by cases t <;> rfl
  right_inv s := by rcases s with _ | ⟨⟨_, _⟩, _⟩ <;> rfl

@[simp]
theorem TermNode.equivSum_var (x : ℕ) : TermNode.equivSum (.var x) = .inl x := by
  rw [TermNode.equivSum, Equiv.coe_fn_mk]

@[simp]
theorem TermNode.equivSum_app (n j : ℕ) (args : List ℕ) :
    TermNode.equivSum (.app n j args) = .inr ((n, j), args) := by
  rw [TermNode.equivSum, Equiv.coe_fn_mk]

@[simp]
theorem TermNode.equivSum_symm_inl (x : ℕ) : TermNode.equivSum.symm (.inl x) = .var x := by
  rw [TermNode.equivSum, Equiv.coe_fn_symm_mk]

@[simp]
theorem TermNode.equivSum_symm_inr (n j : ℕ) (args : List ℕ) :
    TermNode.equivSum.symm (.inr ((n, j), args)) = .app n j args := by
  rw [TermNode.equivSum, Equiv.coe_fn_symm_mk]

instance TermNode.instPrimcodable : Primcodable TermNode :=
  Primcodable.ofEquiv _ TermNode.equivSum

/-- **Term at a node.** Let $\mathcal{L}$ be the first-order language whose function symbols of
arity $n$ are the symbols $f_{n,j}$ for $j \in \mathbb{N}$, with no relation symbols. For a list
of term nodes and an index $k$, the term of $\mathcal{L}$ with variables in $\mathbb{N}$ that node
$k$ denotes. A variable node $x$ denotes the variable $x$. The node of $f_{n,j}$ with arguments
$m_1, m_2, \dots$ denotes $f_{n,j}(u_1, \dots, u_n)$, where $u_i$ is the term at node $m_i$ when
$m_i < k$, and the variable $0$ when $m_i \ge k$ or when the list of arguments has fewer than $i$
entries. An index $k$ past the end of the list denotes the variable $0$.

Source: derived here. -/
def termAt (nodes : List TermNode) (k : ℕ) : Language.Term 𝓛 ℕ :=
  match nodes[k]? with
  | some (.var x) => .var x
  | some (.app n j args) =>
    .func (L := 𝓛) (l := n) j fun i =>
      if _h : args.getD i k < k then termAt nodes (args.getD i k) else .var 0
  | none => .var 0
termination_by k

theorem termAt_of_getElem?_eq_var {nodes : List TermNode} {k x : ℕ}
    (h : nodes[k]? = some (.var x)) : termAt nodes k = .var x := by
  rw [termAt, h]

theorem termAt_of_getElem?_eq_app {nodes : List TermNode} {k n j : ℕ} {args : List ℕ}
    (h : nodes[k]? = some (.app n j args)) :
    termAt nodes k = .func (L := 𝓛) (l := n) j fun i =>
      if args.getD i k < k then termAt nodes (args.getD i k) else .var 0 := by
  rw [termAt, h]
  simp only [dite_eq_ite]

theorem termAt_of_getElem?_eq_none {nodes : List TermNode} {k : ℕ} (h : nodes[k]? = none) :
    termAt nodes k = .var 0 := by
  rw [termAt, h]

/-- **Term of a node list.** Let $\mathcal{L}$ be the first-order language whose function
symbols of arity $n$ are the symbols $f_{n,j}$ for $j \in \mathbb{N}$, with no relation symbols.
The term of a list of term nodes is the term of $\mathcal{L}$ with variables in $\mathbb{N}$ at
its last node; the empty list denotes the variable $0$.

Source: derived here. -/
def toTerm (nodes : List TermNode) : Language.Term 𝓛 ℕ :=
  termAt nodes (nodes.length - 1)

theorem toTerm_def (nodes : List TermNode) : toTerm nodes = termAt nodes (nodes.length - 1) := by
  rw [toTerm]

/-! ### Polynomials as lists of monomials -/

/-- **Polynomial of a monomial list.** For $n \in \mathbb{N}$ and a list $p$ of pairs $(e, c)$ of
a list $e$ of exponents and a coefficient $c \in \mathbb{N}$, the polynomial
$\sum_{(e, c) \in p} c \, X_1^{e_1} \cdots X_n^{e_n}$ in $\mathbb{N}[X_1, \dots, X_n]$, where $e_i$
is the $i$-th entry of $e$, or $0$ when $e$ has fewer than $i$ entries.

Source: derived here. -/
noncomputable def polyOf (n : ℕ) (p : List (List ℕ × ℕ)) : MvPolynomial (Fin n) ℕ :=
  (p.map fun m => C m.2 * ∏ i : Fin n, X i ^ m.1.getD i 0).sum

theorem polyOf_def (n : ℕ) (p : List (List ℕ × ℕ)) :
    polyOf n p = (p.map fun m => C m.2 * ∏ i : Fin n, X i ^ m.1.getD i 0).sum := by
  rw [polyOf]

/-! ### Encoded comparisons -/

/-- **Encoded comparison.** Let $\mathcal{L}$ be the first-order language whose function symbols
of arity $n$ are the symbols $f_{n,j}$ for $j \in \mathbb{N}$, with no relation symbols. An
encoded comparison consists of a table of entries $((n, j), p)$, each assigning to the symbol
$f_{n,j}$ the polynomial of the monomial list $p$, where the first entry for $(n, j)$ counts, and
of the node lists of two terms $s$ and $t$ of $\mathcal{L}$.

Source: derived here. -/
structure EncodedComparison where
  /-- The table of symbol polynomials. -/
  symbols : List ((ℕ × ℕ) × List (List ℕ × ℕ))
  /-- The nodes of the term $s$. -/
  left : List TermNode
  /-- The nodes of the term $t$. -/
  right : List TermNode

namespace EncodedComparison

/-- **Encoded comparisons as tuples.** The bijection between encoded comparisons and the triples
made of a table of symbol polynomials and two lists of term nodes.

Source: derived here. -/
def equivProd : EncodedComparison ≃
    List ((ℕ × ℕ) × List (List ℕ × ℕ)) × List TermNode × List TermNode where
  toFun x := (x.symbols, x.left, x.right)
  invFun y := ⟨y.1, y.2.1, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivProd_apply (x : EncodedComparison) : equivProd x = (x.symbols, x.left, x.right) := by
  rw [equivProd, Equiv.coe_fn_mk]

@[simp]
theorem equivProd_symm_apply
    (y : List ((ℕ × ℕ) × List (List ℕ × ℕ)) × List TermNode × List TermNode) :
    equivProd.symm y = ⟨y.1, y.2.1, y.2.2⟩ := by
  rw [equivProd, Equiv.coe_fn_symm_mk]

instance instPrimcodable : Primcodable EncodedComparison :=
  Primcodable.ofEquiv _ equivProd

/-- **Polynomial of a symbol.** Let $\mathcal{L}$ be the first-order language whose function
symbols of arity $n$ are the symbols $f_{n,j}$ for $j \in \mathbb{N}$, with no relation symbols.
An encoded comparison gives the symbol $f_{n,j}$ the polynomial in $\mathbb{N}[X_1, \dots, X_n]$
of the monomial list of its first table entry for $(n, j)$, and $1 + X_1 + \cdots + X_n$ when the
table has no entry for $(n, j)$.

Source: derived here. -/
noncomputable def symbolPoly (x : EncodedComparison) (n j : ℕ) : MvPolynomial (Fin n) ℕ :=
  match x.symbols.lookup (n, j) with
  | some p => polyOf n p
  | none => 1 + ∑ i, X i

theorem symbolPoly_of_lookup_eq_some {x : EncodedComparison} {n j : ℕ}
    {p : List (List ℕ × ℕ)} (h : x.symbols.lookup (n, j) = some p) :
    x.symbolPoly n j = polyOf n p := by
  rw [symbolPoly, h]

theorem symbolPoly_of_lookup_eq_none {x : EncodedComparison} {n j : ℕ}
    (h : x.symbols.lookup (n, j) = none) : x.symbolPoly n j = 1 + ∑ i, X i := by
  rw [symbolPoly, h]

end EncodedComparison

end Cslib.Decidability.PolynomialInterpretationComparison
