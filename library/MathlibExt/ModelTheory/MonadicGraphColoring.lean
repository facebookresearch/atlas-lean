/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Graph
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-! # Defining colorability by existential unary relations -/

public section

namespace FirstOrder.MonadicColoring

open Language

/-- **Vocabulary for a graph expanded by color predicates.**
For a natural color bound $k$, the relation symbols are one binary edge symbol and one unary
membership symbol for each of $k$ labelled colors. There are no function or constant symbols.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, §21.1.1, Example 21.1, p. 434, uses three unary colors on a finite graph.
Here the vocabulary is indexed by any finite number of colors, including zero. -/
inductive Rel (k : ℕ) : ℕ → Type
  | edge : Rel k 2
  | color (i : Fin k) : Rel k 1

/-- **Relational language of a colored graph.**
For $k$ colors the language has an edge relation of arity two and $k$ color relations of arity
one, without any function symbols.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, §21.1.1, Example 21.1, p. 434, uses three colors. This language allows
any natural color bound. -/
abbrev vocabulary (k : ℕ) : Language := ⟨fun _ => Empty, Rel k⟩

variable {k : ℕ} {V : Type*}

/-- **Expansion by candidate color classes.**
On any vertex type, interpret the binary symbol by a supplied edge relation and the $k$ unary
symbols by the given subsets of vertices. No partition, symmetry or finiteness is assumed.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, §21.1.1, Example 21.1, p. 434, varies three subsets of a finite universe.
Here the semantics permits arbitrary vertex types and any finite palette. -/
@[expose, instance_reducible] def expansion (E : V → V → Prop) (C : Fin k → Set V) :
    (vocabulary k).Structure V where
  RelMap | .edge => fun x => E (x 0) (x 1)
         | .color i => fun x => x 0 ∈ C i

private abbrev TermAt (k n : ℕ) := (vocabulary k).Term (Empty ⊕ Fin n)
private abbrev bound {n : ℕ} (i : Fin n) : TermAt k n := .var (.inr i)
private abbrev col {n : ℕ} (i : Fin k) (x : TermAt k n) :=
  Relations.boundedFormula₁ (L := vocabulary k) (Rel.color i) x
private abbrev edge {n : ℕ} (x y : TermAt k n) :=
  Relations.boundedFormula₂ (L := vocabulary k) Rel.edge x y

/-- **First-order certificate sentence for graph coloring.**
With a binary edge symbol and $k$ unary colors, require symmetric edges, membership of each
vertex in at least one color, disjointness of distinct color classes, and different colors at
the ends of every edge. Empty classes are permitted. The quantifiers inside this sentence range
over vertices, not sets; a choice of the unary interpretations is made outside the sentence.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, §21.1.1, Example 21.1, p. 434, conditions (1)–(4), for three colors on
a finite universe. Here the conjunction is formed for arbitrary finite palette size $k$. -/
noncomputable def sentence (k : ℕ) : (vocabulary k).Sentence :=
  (Relations.symmetric (L := vocabulary k) Rel.edge) ⊓
  (BoundedFormula.iSup (fun i : Fin k => col i (bound (0 : Fin 1)))).alls ⊓
  (BoundedFormula.iInf (fun p : {p : Fin k × Fin k // p.1 ≠ p.2} =>
    (col p.1.1 (bound (0 : Fin 1))).imp (col p.1.2 (bound (0 : Fin 1))).not)).alls ⊓
  (BoundedFormula.iInf (fun i : Fin k => (edge (bound (0 : Fin 2)) (bound 1)).imp
    ((col i (bound (0 : Fin 2))).imp (col i (bound 1)).not))).alls

private theorem eval_sentence (E : V → V → Prop) (C : Fin k → Set V) :
    @Sentence.Realize _ V (expansion E C) (sentence k) ↔
      (∀ x y, E x y → E y x) ∧ (∀ x, ∃ i, x ∈ C i) ∧
      (∀ x i j, x ∈ C i → x ∈ C j → i = j) ∧ (∀ x y, E x y → ∀ i, x ∈ C i → y ∉ C i) := by
  let := expansion E C
  simp only [sentence, Sentence.Realize, Formula.realize_inf, BoundedFormula.realize_alls,
    BoundedFormula.realize_iSup, BoundedFormula.realize_iInf, BoundedFormula.realize_imp,
    BoundedFormula.realize_not]
  change (((V ⊨ Relations.symmetric (L := vocabulary k) Rel.edge) ∧
    (∀ x : Fin 1 → V, ∃ i, x 0 ∈ C i)) ∧
    (∀ (x : Fin 1 → V) (p : {p : Fin k × Fin k // p.1 ≠ p.2}), x 0 ∈ C p.1.1 →
      x 0 ∉ C p.1.2)) ∧ (∀ (x : Fin 2 → V) i, E (x 0) (x 1) → x 0 ∈ C i → x 1 ∉ C i) ↔ _
  rw [Relations.realize_symmetric]
  constructor
  · rintro ⟨⟨⟨hs, hc⟩, hd⟩, he⟩
    refine ⟨fun x y => hs.symm _ _, fun x => hc (fun _ => x), ?_, ?_⟩
    · intro x i j hi hj
      by_contra hij
      exact hd (fun _ => x) ⟨(i,j), hij⟩ hi hj
    · intro x y h i hi hj
      exact he ![x,y] i h hi hj
  · rintro ⟨hs, hc, hd, he⟩
    exact ⟨⟨⟨⟨hs⟩, fun x => hc (x 0)⟩, fun x p hi hj => p.2 (hd _ _ _ hi hj)⟩,
      fun x i h => he _ _ h i⟩

/-- **A satisfying interpretation determines its labelled coloring uniquely.**
For a simple graph on any vertex type and $k$ given subsets, the coloring sentence holds in
that expansion if and only if there is exactly one proper coloring by $k$ labels whose color
fibers are those subsets. The labels are fixed: permutations of colors are not identified.
This includes empty color classes and the empty vertex set.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, §21.1.1, Example 21.1, p. 434, interprets the three unary predicates as a
partition witnessing a proper coloring. Uniqueness for fixed classes and arbitrary $k$ is added
here. -/
theorem realize_iff_unique_coloring (G : SimpleGraph V) (C : Fin k → Set V) :
    @Sentence.Realize _ V (expansion G.Adj C) (sentence k) ↔
      ∃! c : G.Coloring (Fin k), ∀ x i, x ∈ C i ↔ c x = i := by
  rw [eval_sentence]
  constructor
  · rintro ⟨_, hc, hd, he⟩
    classical
    let c : G.Coloring (Fin k) := SimpleGraph.Coloring.mk (fun x => (hc x).choose)
      fun {x y} hxy hEq => he _ _ hxy _ (hc x).choose_spec (hEq.symm ▸ (hc y).choose_spec)
    have mem (x : V) : x ∈ C (c x) := (hc x).choose_spec
    refine ⟨c, fun x i => ⟨fun hi => hd x _ i (mem x) hi, fun h => h ▸ mem x⟩, ?_⟩
    intro d hd'
    ext x
    exact congrArg Fin.val ((hd' x (c x)).mp (mem x))
  · rintro ⟨c, h, _⟩
    exact ⟨fun _ _ ht => ht.symm, fun x => ⟨c x, (h x _).mpr rfl⟩,
      fun x i j hi hj => ((h x i).mp hi).symm.trans ((h x j).mp hj),
      fun x y hxy i hi hj => c.valid hxy (((h x i).mp hi).trans ((h y i).mp hj).symm)⟩

/-- **A proper coloring is equivalent to a satisfying monadic expansion.**
For a simple graph on any vertex type and a natural $k$, existentially choosing $k$ subsets
that make the coloring sentence true is equivalent to a proper coloring by $k$ labels. The
empty vertex set is allowed, and with zero labels the equivalence still holds. No restriction
requires that a label be used.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, §21.1.1, Example 21.1, p. 434: existential quantification of three unary
relations defines finite graph 3-colorability. Here all finite palettes and arbitrary vertex
types are covered; this is not the general characterization of NP. -/
theorem exists_expansion_iff_colorable (G : SimpleGraph V) (k : ℕ) :
    (∃ C : Fin k → Set V, @Sentence.Realize _ V (expansion G.Adj C) (sentence k)) ↔
      G.Colorable k := by
  constructor
  · rintro ⟨C, h⟩
    obtain ⟨c, _, _⟩ := (realize_iff_unique_coloring G C).mp h
    exact ⟨c⟩
  · rintro ⟨c⟩
    refine ⟨fun i => {x | c x = i}, (eval_sentence _ _).mpr ?_⟩
    exact ⟨fun _ _ h => h.symm, fun x => ⟨c x, rfl⟩, fun _ _ _ hi hj => hi.symm.trans hj,
      fun _ _ h _ hi hj => c.valid h (hi.trans hj.symm)⟩

/-- **Which binary relations admit a satisfying color expansion.**
Let $E$ be any binary relation on a vertex type and $k$ a natural number. Some interpretations
of the $k$ unary colors satisfy the coloring sentence precisely if $E$ is the adjacency relation
of a simple graph admitting a proper $k$-coloring. Symmetry and the absence of loops follow from
satisfaction; they are not preconditions on $E$. Empty domains and empty palettes are allowed.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, §21.1.1, Example 21.1, p. 434, characterizes the binary relations of
finite 3-colorable graphs. This equivalence permits arbitrary vertex types and finite $k$. -/
theorem exists_expansion_iff_graph (E : V → V → Prop) (k : ℕ) :
    (∃ C : Fin k → Set V, @Sentence.Realize _ V (expansion E C) (sentence k)) ↔
      ∃ G : SimpleGraph V, G.Adj = E ∧ G.Colorable k := by
  constructor
  · rintro ⟨C, h⟩
    obtain ⟨hs, hc, _, he⟩ := (eval_sentence E C).mp h
    let G : SimpleGraph V := { Adj := E, symm := ⟨hs⟩, loopless := ⟨fun x hx => by
      obtain ⟨i, hi⟩ := hc x
      exact he x x hx i hi hi⟩ }
    exact ⟨G, rfl, (exists_expansion_iff_colorable G k).mp ⟨C, h⟩⟩
  · rintro ⟨G, rfl, hg⟩
    exact (exists_expansion_iff_colorable G k).mpr hg

end FirstOrder.MonadicColoring
