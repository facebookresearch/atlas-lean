/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.ModelTheory.LanguageMap
public import Mathlib.ModelTheory.Syntax
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Terms over a ranked alphabet and equivalence relative to a tree language

The ranked alphabet is the arity-tagged family of function symbols of a first-order language
`L`, and a tree over it is a ground term `L.Term Empty`, as for bottom-up tree automata. The source
takes the alphabet finite; the definitions here do not need that. A term
with ports is a tree over the alphabet extended by the constant `*` of `L[[Unit]]`; its ports are
the occurrences of `*`, numbered from left to right. Substitution fills the ports in that order,
and two terms of the same arity are equivalent relative to a tree language when no unary
context and no trees in their ports tell them apart by membership in the language.

## Main definitions

* `Cslib.Automata.TreeTerms.PortTree`: terms with ports, as trees of `L[[Unit]]`.
* `Cslib.Automata.TreeTerms.numPorts`: the number of ports of a term.
* `Cslib.Automata.TreeTerms.terms`: the `n`-ary terms, as a set.
* `Cslib.Automata.TreeTerms.substPorts`: substitution of terms into the ports of a term.
* `Cslib.Automata.TreeTerms.LEquivalent`: equivalence of `n`-ary terms relative to a tree
  language.

## Main statements

* `Cslib.Automata.TreeTerms.range_ofTree`: the trees are exactly the terms without ports.
* `Cslib.Automata.TreeTerms.numPorts_substPorts`: substituting terms into the ports of an `n`-ary
  term gives a term with as many ports as the substituted terms have together.

## References

* [M. Bojańczyk, *It is undecidable if two regular tree languages can be separated by a
  deterministic tree-walking automaton* (Section 2, p. 2; Section 3,
  p. 4)][bojanczyk2017undecidable]
-/

public section

namespace Cslib.Automata.TreeTerms

open FirstOrder FirstOrder.Language Finset

universe u v

variable {L : Language.{u, v}}

/-- **Terms with ports.** A term over the ranked alphabet of function symbols of `L` is a tree
over that alphabet extended by one letter `*` of arity zero, the constant of `L[[Unit]]`; the
occurrences of `*` are the term's ports.

Source: [M. Bojańczyk, *It is undecidable if two regular tree languages can be separated by a
deterministic tree-walking automaton* (Section 2, p. 2)][bojanczyk2017undecidable]. -/
abbrev PortTree (L : Language.{u, v}) : Type u :=
  L[[Unit]].Term Empty

/-- **The port letter.** The one-node term `*`, the constant of `L[[Unit]]`. -/
def port : PortTree L :=
  (L.con ()).term

/-- **Number of ports.** The number of nodes of a term labelled by the port letter `*`. -/
def numPorts : PortTree L → ℕ
  | .var e => e.elim
  | .func (Sum.inl _) ts => ∑ i, numPorts (ts i)
  | .func (Sum.inr _) _ => 1

/-- **`n`-ary terms.** For `n : ℕ`, the set `trees_n Σ` of terms with exactly `n` ports.

Source: [M. Bojańczyk, *It is undecidable if two regular tree languages can be separated by a
deterministic tree-walking automaton* (Section 2, p. 2)][bojanczyk2017undecidable]. -/
def terms (L : Language.{u, v}) (n : ℕ) : Set (PortTree L) :=
  {t | numPorts t = n}

/-- **Membership in `trees_n Σ`.** A term is `n`-ary exactly when it has `n` ports. -/
@[simp]
theorem mem_terms_iff {n : ℕ} {t : PortTree L} : t ∈ terms L n ↔ numPorts t = n :=
  Iff.rfl

/-- **The port letter is a unary term.** The one-node term `*` has exactly one port. -/
@[simp]
theorem numPorts_port : numPorts (port : PortTree L) = 1 := by
  change numPorts (Term.func (Sum.inr () : L[[Unit]].Functions 0) default) = 1
  simp [numPorts]

/-- **Ports of a node of the alphabet.** The ports of a tree whose root carries a letter of the
ranked alphabet are those of its subtrees. -/
@[simp]
theorem numPorts_func {l : ℕ} (f : L.Functions l) (ts : Fin l → PortTree L) :
    numPorts (.func (Sum.inl f) ts) = ∑ i, numPorts (ts i) := by
  simp [numPorts]

/-- **Trees as terms without ports.** A tree over the ranked alphabet, a ground term of `L`, read
as a term of `L[[Unit]]`. Its image is the set of `0`-ary terms. -/
def ofTree : L.Term Empty → PortTree L :=
  (L.lhomWithConstants Unit).onTerm

/-- **Trees are the `0`-ary terms.** The trees over the ranked alphabet, read as terms, are
exactly the terms without ports: `trees Σ = trees₀ Σ`.

Source: [M. Bojańczyk, *It is undecidable if two regular tree languages can be separated by a
deterministic tree-walking automaton* (Section 2, p. 2)][bojanczyk2017undecidable], which
identifies the trees with the `0`-ary terms; the identification through `ofTree` is derived here.
-/
theorem range_ofTree : Set.range (ofTree (L := L)) = terms L 0 := by
  ext t
  constructor
  · rintro ⟨τ, rfl⟩
    induction τ with
    | var e => exact e.elim
    | func f ts ih =>
      simp only [mem_terms_iff] at ih ⊢
      simp only [ofTree, LHom.onTerm] at ih ⊢
      exact (numPorts_func f _).trans (Finset.sum_eq_zero fun i _ => ih i)
  · intro ht
    induction t with
    | var e => exact e.elim
    | func f ts ih =>
      rcases f with f | c
      · have hzero : ∀ i, numPorts (ts i) = 0 := fun i =>
          (Finset.sum_eq_zero_iff.mp (show ∑ i, numPorts (ts i) = 0 from ht)) i (mem_univ i)
        choose τs hτs using fun i => ih i (hzero i)
        refine ⟨.func f τs, ?_⟩
        simp only [ofTree, LHom.onTerm] at hτs ⊢
        simp only [hτs]
        rfl
      · exact absurd (show numPorts (.func (Sum.inr c) ts : PortTree L) = 0 from ht) (by
          simp [numPorts])

/-- **Filling ports from a given index.** `fillFrom σ t k` replaces, for each `j`, the `j`-th
port of `t` from the left (counting from `0`) by `σ (k + j)`. -/
def fillFrom (σ : ℕ → PortTree L) : PortTree L → ℕ → PortTree L
  | .var e, _ => e.elim
  | .func (Sum.inl f) ts, k =>
      .func (Sum.inl f) fun i => fillFrom σ (ts i) (k + ∑ j ∈ Iio i, numPorts (ts j))
  | .func (Sum.inr _) _, k => σ k

/-- **Substitution into ports.** For a term `t` and terms `t₁, …, tₙ`, the term
`t(t₁, …, tₙ)` replaces the `i`-th port of `t` from the left by `tᵢ`. For an `n`-ary term `t`
every port is filled exactly once; ports of `t` beyond the `n`-th, if any, are kept, and fillers
beyond the number of ports of `t`, if any, are unused.

Source: [M. Bojańczyk, *It is undecidable if two regular tree languages can be separated by a
deterministic tree-walking automaton* (Section 2, p. 2)][bojanczyk2017undecidable]. -/
def substPorts {n : ℕ} (t : PortTree L) (ts : Fin n → PortTree L) : PortTree L :=
  fillFrom (fun k => if h : k < n then ts ⟨k, h⟩ else port) t 0

/-- **Trees as terms, node by node.** The tree with root letter `f` and subtrees `ts`, read as a
term, has root letter `f` and the subtrees `ts` read as terms.

Source: derived here, from the definition of `ofTree` through `LHom.onTerm`. -/
theorem ofTree_func {l : ℕ} (f : L.Functions l) (ts : Fin l → L.Term Empty) :
    ofTree (.func f ts) = (.func (Sum.inl f) fun i => ofTree (ts i) : PortTree L) := by
  simp only [ofTree, LHom.onTerm]
  rfl

/-- **Filling a port.** Filling the one-node term `*` from index `k` puts `σ k` in its place.

Source: [M. Bojańczyk, *It is undecidable if two regular tree languages can be separated by a
deterministic tree-walking automaton* (Section 2, p. 2)][bojanczyk2017undecidable], for
substitution into ports; this equation is derived here. -/
@[simp]
theorem fillFrom_port (σ : ℕ → PortTree L) (k : ℕ) : fillFrom σ port k = σ k := by
  change fillFrom σ (Term.func (Sum.inr () : L[[Unit]].Functions 0) default) k = σ k
  simp [fillFrom]

/-- **Filling below a letter of the alphabet.** Filling a term with root letter `f` and subtrees
`ts` from index `k` keeps the root and fills the `i`-th subtree from index `k` plus the number of
ports of the subtrees to its left.

Source: [M. Bojańczyk, *It is undecidable if two regular tree languages can be separated by a
deterministic tree-walking automaton* (Section 2, p. 2)][bojanczyk2017undecidable], for
substitution into ports; this equation is derived here. -/
theorem fillFrom_func (σ : ℕ → PortTree L) {l : ℕ} (f : L.Functions l) (ts : Fin l → PortTree L)
    (k : ℕ) :
    fillFrom σ (.func (Sum.inl f) ts) k =
      .func (Sum.inl f) fun i => fillFrom σ (ts i) (k + ∑ j ∈ Iio i, numPorts (ts j)) := by
  simp [fillFrom]

/-- **Substitution is filling from the first port.** In `t(t₁, …, tₙ)` the port numbered `k` from
the left, counting from `0`, receives `ts k` when `k < n`, so the `i`-th port receives `tᵢ` for
`1 ≤ i ≤ n`; any later port is kept.

Source: [M. Bojańczyk, *It is undecidable if two regular tree languages can be separated by a
deterministic tree-walking automaton* (Section 2, p. 2)][bojanczyk2017undecidable], for
substitution into ports; this equation is derived here. -/
theorem substPorts_eq_fillFrom {n : ℕ} (t : PortTree L) (ts : Fin n → PortTree L) :
    substPorts t ts = fillFrom (fun k => if h : k < n then ts ⟨k, h⟩ else port) t 0 := by
  simp only [substPorts]

/-- **Substituting into a port.** Substituting `t₁, …, tₙ` (at least one filler) into the one-node
term `*` gives the first filler `t₁`.

Source: [M. Bojańczyk, *It is undecidable if two regular tree languages can be separated by a
deterministic tree-walking automaton* (Section 2, p. 2)][bojanczyk2017undecidable], for
substitution into ports; this equation is derived here. -/
@[simp]
theorem substPorts_port {n : ℕ} (ts : Fin (n + 1) → PortTree L) : substPorts port ts = ts 0 := by
  rw [substPorts_eq_fillFrom, fillFrom_port]
  simp

/-- Summing `h` over consecutive blocks of lengths `a 0, …, a (l - 1)` sums it over the
first `∑ i, a i` natural numbers. -/
private lemma sum_blocks (h : ℕ → ℕ) : ∀ {l : ℕ} (a : Fin l → ℕ),
    ∑ i, ∑ m ∈ range (a i), h ((∑ j ∈ Iio i, a j) + m) = ∑ m ∈ range (∑ i, a i), h m
  | 0, a => by simp
  | l + 1, a => by
    have hcast : ∀ i : Fin l, ∑ j ∈ Iio i.castSucc, a j = ∑ j ∈ Iio i, a j.castSucc := by
      intro i
      rw [← Fin.map_castSuccEmb_Iio, sum_map]
      rfl
    have hlast : ∑ j ∈ Iio (Fin.last l), a j = ∑ i : Fin l, a i.castSucc := by
      rw [Fin.Iio_last_eq_map, sum_map]
      rfl
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, sum_range_add]
    simp_rw [hcast]
    rw [sum_blocks h (fun i => a i.castSucc), hlast]

/-- Filling the ports of `t` from index `k` gives a term whose ports are those of the terms put
in, `σ k, …, σ (k + numPorts t - 1)`. -/
private lemma numPorts_fillFrom (σ : ℕ → PortTree L) (t : PortTree L) (k : ℕ) :
    numPorts (fillFrom σ t k) = ∑ m ∈ range (numPorts t), numPorts (σ (k + m)) := by
  induction t generalizing k with
  | var e => exact e.elim
  | func f ts ih =>
    rcases f with f | c
    · simp only [fillFrom, numPorts]
      simp_rw [ih, add_assoc]
      exact sum_blocks (fun m => numPorts (σ (k + m))) (fun i => numPorts (ts i))
    · simp [fillFrom, numPorts]

/-- **Arity of a substitution.** For an `n`-ary term `t` and terms `t₁, …, tₙ`, the term
`t(t₁, …, tₙ)` has as many ports as `t₁, …, tₙ` have together.

Source: [M. Bojańczyk, *It is undecidable if two regular tree languages can be separated by a
deterministic tree-walking automaton* (Section 2, p. 2)][bojanczyk2017undecidable]. -/
theorem numPorts_substPorts {n : ℕ} {t : PortTree L} (ht : t ∈ terms L n)
    (ts : Fin n → PortTree L) : numPorts (substPorts t ts) = ∑ i, numPorts (ts i) := by
  have ht' : numPorts t = n := ht
  rw [substPorts, numPorts_fillFrom, ht', ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  simp [i.isLt]

/-- **Equivalence relative to a tree language.** For a tree language `T` over the ranked
alphabet, two `n`-ary terms `t` and `t'` are `T`-equivalent if, for every unary term `s` and all
trees `s₁, …, sₙ`, the tree `s(t(s₁, …, sₙ))` belongs to `T` exactly when `s(t'(s₁, …, sₙ))`
does. A term without ports belongs to `T` when it is `ofTree τ` for some tree `τ ∈ T`.

Source: [M. Bojańczyk, *It is undecidable if two regular tree languages can be separated by a
deterministic tree-walking automaton* (Section 2, p. 2, and the definition of `L`-equivalence in
Section 3, p. 4)][bojanczyk2017undecidable]. -/
def LEquivalent (T : Set (L.Term Empty)) {n : ℕ} (t t' : terms L n) : Prop :=
  ∀ s ∈ terms L 1, ∀ ss : Fin n → L.Term Empty,
    substPorts s ![substPorts t.1 (ofTree ∘ ss)] ∈ ofTree '' T ↔
      substPorts s ![substPorts t'.1 (ofTree ∘ ss)] ∈ ofTree '' T

/-- **Unfolding `T`-equivalence.** Two `n`-ary terms are `T`-equivalent exactly when every unary
term `s` and all trees `s₁, …, sₙ` give `s(t(s₁, …, sₙ)) ∈ T` exactly when
`s(t'(s₁, …, sₙ)) ∈ T`. -/
theorem lEquivalent_iff (T : Set (L.Term Empty)) {n : ℕ} (t t' : terms L n) :
    LEquivalent T t t' ↔ ∀ s ∈ terms L 1, ∀ ss : Fin n → L.Term Empty,
      (substPorts s ![substPorts t.1 (ofTree ∘ ss)] ∈ ofTree '' T ↔
        substPorts s ![substPorts t'.1 (ofTree ∘ ss)] ∈ ofTree '' T) :=
  Iff.rfl

end Cslib.Automata.TreeTerms
