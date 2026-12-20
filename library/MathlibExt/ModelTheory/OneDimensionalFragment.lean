/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.GuardedFragment

/-!
# General and uniform one-dimensional fragments

The general one-dimensional fragment `GF₁` (`uniform = false`) and uniform one-dimensional
fragment `UF₁` (`uniform = true`) are equality-free fragments of first-order logic over positive-
arity relational vocabularies, defined here as predicates on Mathlib's `L.BoundedFormula α n`
(so they apply uniformly to formulas `L.Formula α` and sentences `L.Sentence = L.Formula Empty`).

An existential quantifier block `exLast n k φ` binds the last `k` in-scope variable slots of a
matrix `φ : L.BoundedFormula α (n + k)` and must leave at most one free variable (counting both
named variables in `α` and the remaining `n` local slots in `Fin n`). The matrix may take arbitrary
Boolean combinations (`¬`, `∧`, `∨`, `→`) of already admitted fragment formulas and exposed
positive-arity relational atoms. In the uniform fragment (`uniform = true`), all exposed atoms
mentioning at least two distinct variables must mention the exact same set of variables (`support`).
Outside a matrix, the direct Boolean basis consists of `⊥`, negation (`⊤` is `⊥.not`), and
conjunction; in `UF₁`, a single existential quantifier (`BoundedFormula.ex`) may also be applied
to any already admitted formula (rule (iv) of Section 3).

## Main definitions

* `FirstOrder.Language.BoundedFormula.relationAtom`: a relation symbol applied directly to variables
  (no function symbols, no equality).
* `FirstOrder.Language.BoundedFormula.freeVarCount`: total number of free variables (named and
  local) of a bounded formula.
* `FirstOrder.Language.BoundedFormula.HasUniformSupport`: uniformity predicate on exposed atoms in
  a matrix, testing distinct variable occurrences rather than symbol arity.
* `FirstOrder.Language.BoundedFormula.IsOneDimensional`: membership in `GF₁` (`uniform = false`)
  or `UF₁` (`uniform = true`).
* `FirstOrder.Language.BoundedFormula.IsOneDimensionalMatrix`: matrix grammar for a quantifier
  block with a fixed uniformity support.

## References

* L. Hella and A. Kuusisto, *One-dimensional fragment of first-order logic*,
  https://arxiv.org/abs/1404.4004v1, Sections 2, 3, and 5 (published in *Advances in Modal
  Logic 10 (AiML 2014)*, College Publications, 2014, pp. 274–293 (not read; unverified)).
-/

@[expose] public section

namespace FirstOrder.Language.BoundedFormula

universe u v w

variable {L : Language.{u, v}} {α : Type w} {m n : ℕ}

/-- A relation symbol applied directly to variables (named variables in `α` or in-scope bound
slots in `Fin n`), with no function symbols and no equality. -/
def relationAtom (r : L.Relations m) (xs : Fin m → α ⊕ Fin n) : L.BoundedFormula α n :=
  BoundedFormula.rel r fun j ↦ Term.var (xs j)

/-- The total number of distinct free variables occurring in a bounded formula, summing named
free variables in `α` and free in-scope slots in `Fin n`. -/
def freeVarCount [DecidableEq α] (φ : L.BoundedFormula α n) : ℕ :=
  φ.freeVarFinset.card + φ.localVarFinset.card

/-- Uniformity condition for an exposed relational atom `relationAtom r xs` in a matrix.
Following Hella and Kuusisto (arXiv:1404.4004v1, Sections 2 and 3), the arity of an atom is the
number of distinct variables it mentions (`(Finset.univ.image xs).card`), not the arity `m` of the
relation symbol. When `uniform = true`, every exposed atom mentioning at least two distinct
variables must have variable set equal to `support`; atoms mentioning a single distinct variable
(including diagonal atoms such as `R(x, x)`) are unconstrained. When `uniform = false`, all
variable tuples are permitted.

Source: L. Hella and A. Kuusisto, *One-dimensional fragment of first-order logic*
(arXiv:1404.4004v1, Sections 2 and 3). -/
def HasUniformSupport [DecidableEq α] (uniform : Bool) (support : Finset (α ⊕ Fin n))
    (xs : Fin m → α ⊕ Fin n) : Prop :=
  uniform = true → 2 ≤ (Finset.univ.image xs).card → Finset.univ.image xs = support

mutual

/-- Membership in the general one-dimensional fragment `GF₁` (`uniform = false`) or the uniform
one-dimensional fragment `UF₁` (`uniform = true`) on `L.BoundedFormula α n`.

- `unary`: any relational atom mentioning exactly one distinct variable (hence positive symbol
  arity, covering both unary relation symbols `P(x)` and diagonal atoms such as `R(x, x)`).
- `falsum`, `neg`, `conj`: direct Boolean basis `⊥`, `¬`, and `∧` (note `⊤ = ⊥.not` is admitted
  via `neg falsum`), with no shared-variable restriction across conjuncts.
- `block`: existential quantification `exLast n k φ` over the last `k` bound slots of a matrix
  `φ : L.BoundedFormula α (n + k)` leaving at most one free variable (`freeVarCount ≤ 1`), where `φ`
  is a Boolean combination (`¬`, `∧`, `∨`, `→`) of already admitted fragment formulas and exposed
  positive-arity relation atoms, with a single variable set `support` shared by all exposed atoms
  mentioning at least two distinct variables in uniform mode (`uniform = true`) and no support
  restriction otherwise (`uniform = false`).
- `ex`: for `UF₁` (`uniform = true`), single-variable existential closure `φ.ex` of any already
  admitted formula, matching rule (iv) of Section 3 (omitted in `GF₁`, Section 5).

Source: L. Hella and A. Kuusisto, *One-dimensional fragment of first-order logic*
(arXiv:1404.4004v1, Section 3 for `UF₁` and Section 5 for `GF₁`). -/
inductive IsOneDimensional [DecidableEq α] (uniform : Bool) : ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  | unary {n m : ℕ} (r : L.Relations m) (xs : Fin m → α ⊕ Fin n) :
      (Finset.univ.image xs).card = 1 → IsOneDimensional uniform (relationAtom r xs)
  | falsum {n : ℕ} : IsOneDimensional uniform (⊥ : L.BoundedFormula α n)
  | neg {n : ℕ} {φ : L.BoundedFormula α n} :
      IsOneDimensional uniform φ → IsOneDimensional uniform φ.not
  | conj {n : ℕ} {φ ψ : L.BoundedFormula α n} :
      IsOneDimensional uniform φ → IsOneDimensional uniform ψ → IsOneDimensional uniform (φ ⊓ ψ)
  | block {n k : ℕ} (support : Finset (α ⊕ Fin (n + k))) {φ : L.BoundedFormula α (n + k)} :
      IsOneDimensionalMatrix uniform support φ → (exLast n k φ).freeVarCount ≤ 1 →
      IsOneDimensional uniform (exLast n k φ)
  | ex {n : ℕ} {φ : L.BoundedFormula α (n + 1)} :
      uniform = true → IsOneDimensional uniform φ → IsOneDimensional uniform φ.ex

/-- Matrix grammar for an existential block: a Boolean combination (`¬`, `∧`, `∨`, `→`) of already
admitted fragment formulas and exposed positive-arity relational atoms (`0 < m`). In uniform mode
(`uniform = true`), all exposed relational atoms mentioning at least two distinct variables must
share the single variable set `support`; in general mode (`uniform = false`), there is no support
restriction on exposed atoms. Only exposed relational atoms are tested, not atoms inside admitted
fragment subformulas.

Source: L. Hella and A. Kuusisto, *One-dimensional fragment of first-order logic*
(arXiv:1404.4004v1, Section 3 for `UF₁` and Section 5 for `GF₁`). -/
inductive IsOneDimensionalMatrix [DecidableEq α] (uniform : Bool) :
    ∀ {n : ℕ}, Finset (α ⊕ Fin n) → L.BoundedFormula α n → Prop
  | fragment {n : ℕ} {support : Finset (α ⊕ Fin n)} {φ : L.BoundedFormula α n} :
      IsOneDimensional uniform φ → IsOneDimensionalMatrix uniform support φ
  | atom {n m : ℕ} {support : Finset (α ⊕ Fin n)} (r : L.Relations m) (xs : Fin m → α ⊕ Fin n) :
      0 < m → HasUniformSupport uniform support xs →
      IsOneDimensionalMatrix uniform support (relationAtom r xs)
  | neg {n : ℕ} {support : Finset (α ⊕ Fin n)} {φ : L.BoundedFormula α n} :
      IsOneDimensionalMatrix uniform support φ → IsOneDimensionalMatrix uniform support φ.not
  | conj {n : ℕ} {support : Finset (α ⊕ Fin n)} {φ ψ : L.BoundedFormula α n} :
      IsOneDimensionalMatrix uniform support φ → IsOneDimensionalMatrix uniform support ψ →
      IsOneDimensionalMatrix uniform support (φ ⊓ ψ)
  | disj {n : ℕ} {support : Finset (α ⊕ Fin n)} {φ ψ : L.BoundedFormula α n} :
      IsOneDimensionalMatrix uniform support φ → IsOneDimensionalMatrix uniform support ψ →
      IsOneDimensionalMatrix uniform support (φ ⊔ ψ)
  | implies {n : ℕ} {support : Finset (α ⊕ Fin n)} {φ ψ : L.BoundedFormula α n} :
      IsOneDimensionalMatrix uniform support φ → IsOneDimensionalMatrix uniform support ψ →
      IsOneDimensionalMatrix uniform support (φ.imp ψ)

end

/-- In every variable context, truth `⊤ = ⊥.not` belongs to both the general (`uniform = false`)
and the uniform (`uniform = true`) one-dimensional fragments of first-order logic. -/
theorem IsOneDimensional.top [DecidableEq α] {uniform : Bool} :
    IsOneDimensional uniform (⊤ : L.BoundedFormula α n) :=
  .neg .falsum

end FirstOrder.Language.BoundedFormula
