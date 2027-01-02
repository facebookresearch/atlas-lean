/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.ModelTheory.Semantics
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# The empirical content of a theory is axiomatized by its UNCAF axioms

Chambers, Echenique and Shmaya model observations as finite *data sets*: finitely many objects
and some observed relations among them, in a finite relational language. A structure
*rationalizes* a data set if it contains its objects and extends its relations, and a *theory* is
a class of structures closed under isomorphism. The *empirical content* `ec(T)` of a theory `T` is
the class of structures that rationalize no data set falsifying `T`. Their main theorem says that
`ec(T)` is axiomatized by the universal negations of conjunctions of atomic formulae (UNCAF
axioms) that hold in every member of `T`.

This file states and proves that theorem, `empiricalContent_iff_model_uncaf`, using Mathlib's
first-order languages, structures, sentences and models. A language is a relational Mathlib
`FirstOrder.Language` with finitely many relation symbols.

## Main definitions

* `Rationalizes`: an injective map of a data set into a structure that preserves every relation.
* `StructureClass`: a class of nonempty structures closed under isomorphism, the source's notion
  of a theory.
* `StructureClass.IsRationalizable` and `StructureClass.empiricalContent`.
* `UncafAtom` and `uncafAxiom`: atomic formulae and UNCAF axioms as Mathlib sentences.
* `StructureClass.uncaf`: the UNCAF axioms true in every member of a class.

## References

[C. P. Chambers, F. Echenique and E. Shmaya, *The axiomatic structure of empirical content*
(Section II, Definitions 1–3, and Section III, Definition 4 and Theorem 1, pp. 2305–2309, and
Appendix A, proof of Theorem 1, pp. 2315–2316)][chambers2014axiomatic]
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace MathlibExt.Economics.RevealedPreference.EmpiricalContent

universe u v w

variable (L : Language.{v, w})

/-! ### Data sets, rationalization and theories -/

/-- **Rationalization.** A structure `M` rationalizes a data set `D` (a finite nonempty
`L`-structure) if `D` sits inside `M` with every observed relation of `D` holding in `M`: here,
if there is an injective map `D → M` that preserves every relation. Relations of `M` among the
images need not have been observed in `D`.

The source asks for `D ⊆ M` and `R^D ⊆ R^M`. Up to renaming the objects of `D` this is an
injective relation-preserving map, and the rest of the source's definitions only use
rationalization through isomorphism-closed theories (its Lemma 1 renames the objects in the same
way), so the two readings give the same rationalizable data sets and the same empirical content.
The map is a Mathlib homomorphism `D →[L] M` that is injective: it preserves relations but need
not reflect them, unlike Mathlib's embeddings, because the source requires `R^D ⊆ R^M` and not
that `R^D` be the restriction of `R^M`.

Source: [C. P. Chambers, F. Echenique and E. Shmaya, *The axiomatic structure of empirical
content* (Section II, p. 2307, Definition 1 and the remark after it)][chambers2014axiomatic];
the reading through injective maps is the one above. -/
def Rationalizes (D : Type*) (M : Type*) [L.Structure D] [L.Structure M] : Prop :=
  ∃ f : D →[L] M, Function.Injective f

/-- **Theory.** A class of structures closed under isomorphism, an isomorphism being a bijection
that preserves and reflects every relation (Mathlib's `M ≃[L] N`). Structures have nonempty
domains. The source notes that this use of "theory" differs from the model-theoretic one
(Mathlib's `L.Theory`, a set of sentences), hence the name here.

Source: [C. P. Chambers, F. Echenique and E. Shmaya, *The axiomatic structure of empirical
content* (Section II, pp. 2306–2307, structures, isomorphisms and Definition
2)][chambers2014axiomatic]. -/
structure StructureClass where
  /-- Membership of a nonempty structure in the class. -/
  Mem : ∀ (M : Type u) [L.Structure M] [Nonempty M], Prop
  /-- The class is closed under isomorphism. -/
  mem_of_equiv : ∀ {M N : Type u} [L.Structure M] [Nonempty M] [L.Structure N] [Nonempty N],
    (M ≃[L] N) → Mem M → Mem N

namespace StructureClass

variable {L}

/-- **Rationalizable data set.** A data set `D` is `T`-rationalizable if some structure in `T`
rationalizes it; otherwise `D` falsifies `T`.

Source: [C. P. Chambers, F. Echenique and E. Shmaya, *The axiomatic structure of empirical
content* (Section II, p. 2307, Definition 2)][chambers2014axiomatic]. -/
def IsRationalizable (T : StructureClass.{u} L) (D : Type*) [L.Structure D] : Prop :=
  ∃ (N : Type u) (_ : L.Structure N) (_ : Nonempty N), T.Mem N ∧ Rationalizes L D N

/-- **Empirical content.** A structure `M` is in the empirical content `ec(T)` of a theory `T` if
it rationalizes no data set that falsifies `T`: every finite nonempty `L`-structure that `M`
rationalizes is `T`-rationalizable.

Source: [C. P. Chambers, F. Echenique and E. Shmaya, *The axiomatic structure of empirical
content* (Section II, p. 2308, Definition 3)][chambers2014axiomatic]. -/
def empiricalContent (T : StructureClass.{u} L) (M : Type u) [L.Structure M] : Prop :=
  ∀ (D : Type u) [L.Structure D] [Finite D] [Nonempty D], Rationalizes L D M → T.IsRationalizable D

end StructureClass

/-! ### UNCAF axioms -/

/-- **Atomic formula** in the variables `0, …, n - 1`: `tᵢ = tⱼ`, `tᵢ ≠ tⱼ` (the source takes
`≠` as a primitive symbol), or `R(t_{s 0}, …, t_{s (k - 1)})` for a relation symbol `R` of arity
`k`.

Source: [C. P. Chambers, F. Echenique and E. Shmaya, *The axiomatic structure of empirical
content* (Section III, p. 2308, atomic formulae)][chambers2014axiomatic]. -/
inductive UncafAtom (n : ℕ) : Type (max v w)
  /-- The atomic formula `tᵢ = tⱼ`. -/
  | eq (i j : Fin n)
  /-- The atomic formula `tᵢ ≠ tⱼ`. -/
  | ne (i j : Fin n)
  /-- The atomic formula `R(t_{s 0}, …, t_{s (k - 1)})`. -/
  | rel {k : ℕ} (R : L.Relations k) (s : Fin k → Fin n)

variable {L}

/-- An atomic formula as a Mathlib bounded formula in `n` free variables; `tᵢ ≠ tⱼ` becomes
`¬ (tᵢ = tⱼ)`, which has the same truth value.

Source: [C. P. Chambers, F. Echenique and E. Shmaya, *The axiomatic structure of empirical
content* (Section III, p. 2308, atomic formulae, and p. 2309, Remark 1)][chambers2014axiomatic]. -/
def UncafAtom.toBoundedFormula {n : ℕ} : UncafAtom L n → L.BoundedFormula Empty n
  | .eq i j => (&i).bdEqual (&j)
  | .ne i j => ∼((&i).bdEqual (&j))
  | .rel R s => R.boundedFormula fun l => &(s l)

/-- The conjunction of a list of atomic formulae (`⊤` for the empty list).

Source: derived here. -/
def conjunction {n : ℕ} (atoms : List (UncafAtom L n)) : L.BoundedFormula Empty n :=
  atoms.foldr (fun a ψ => a.toBoundedFormula ⊓ ψ) ⊤

/-- **UNCAF axiom.** `∀ v₁ ⋯ ∀ vₙ ¬ (φ₁ ∧ ⋯ ∧ φₘ)` for atomic formulae `φ₁, …, φₘ` in the
variables `v₁, …, vₙ`.

Source: [C. P. Chambers, F. Echenique and E. Shmaya, *The axiomatic structure of empirical
content* (Section III, p. 2309, Definition 4)][chambers2014axiomatic]. -/
def uncafAxiom {n : ℕ} (atoms : List (UncafAtom L n)) : L.Sentence :=
  (∼(conjunction atoms)).alls

/-- A sentence is an UNCAF axiom if it is `uncafAxiom atoms` for some list of atomic formulae.

Here the list of atoms may be empty and `n` may be `0`. With the empty list the sentence is false
in every nonempty structure, like the UNCAF axiom `∀ x ¬ (x = x)`, so allowing it leaves
`𝒯(uncaf(T))` unchanged. With no variables but some atoms the sentence can be true: a nullary
relation symbol that is false in the structure has a true negation.

Source: [C. P. Chambers, F. Echenique and E. Shmaya, *The axiomatic structure of empirical
content* (Section III, p. 2309, Definition 4)][chambers2014axiomatic]. -/
def IsUncaf (φ : L.Sentence) : Prop :=
  ∃ (n : ℕ) (atoms : List (UncafAtom L n)), φ = uncafAxiom atoms

/-- **UNCAF axioms of a theory.** `uncaf(T)` is the set of UNCAF axioms true in every member of
`T`; a structure satisfies all of them when it is a Mathlib model `M ⊨ T.uncaf`, which is the
membership of `M` in the theory `𝒯(uncaf(T))` they axiomatize.

Source: [C. P. Chambers, F. Echenique and E. Shmaya, *The axiomatic structure of empirical
content* (Section III, p. 2309, the theory axiomatized by a set of axioms and
uncaf(T))][chambers2014axiomatic]. -/
def StructureClass.uncaf (T : StructureClass.{u} L) : L.Theory :=
  {φ | IsUncaf φ ∧ ∀ (M : Type u) [L.Structure M] [Nonempty M], T.Mem M → M ⊨ φ}

/-! ### Truth of UNCAF axioms -/

section Realize

variable {M : Type*} [L.Structure M]

/- Truth of an atomic formula under an assignment `xs` of the variables.

Source: derived here. -/
theorem UncafAtom.realize_toBoundedFormula {n : ℕ} (a : UncafAtom L n) (xs : Fin n → M) :
    a.toBoundedFormula.Realize (default : Empty → M) xs ↔
      match a with
      | .eq i j => xs i = xs j
      | .ne i j => xs i ≠ xs j
      | .rel R s => Structure.RelMap R (xs ∘ s) := by
  cases a <;> simp [UncafAtom.toBoundedFormula, Function.comp_def]

/- A conjunction is true exactly when each of its atomic formulae is.

Source: derived here. -/
theorem realize_conjunction {n : ℕ} (atoms : List (UncafAtom L n)) (xs : Fin n → M) :
    (conjunction atoms).Realize (default : Empty → M) xs ↔
      ∀ a ∈ atoms, a.toBoundedFormula.Realize (default : Empty → M) xs := by
  induction atoms with
  | nil => simp [conjunction]
  | cons a atoms ih =>
    simp only [conjunction, List.foldr_cons, BoundedFormula.realize_inf, List.mem_cons,
      forall_eq_or_imp] at ih ⊢
    rw [ih]

/- An UNCAF axiom is true in `M` exactly when no assignment of the variables makes every one
of its atomic formulae true.

Source: derived here. -/
theorem realize_uncafAxiom {n : ℕ} (atoms : List (UncafAtom L n)) :
    M ⊨ uncafAxiom atoms ↔
      ∀ xs : Fin n → M, ¬ ∀ a ∈ atoms, a.toBoundedFormula.Realize (default : Empty → M) xs := by
  simp only [uncafAxiom, Sentence.Realize, BoundedFormula.realize_alls,
    BoundedFormula.realize_not, realize_conjunction]

end Realize

/-! ### The theorem -/

section Theorem

/-- The atomic formulae of the source's `φ_D` for a finite structure `D`, with one variable for
each object (through an enumeration of `D`): the inequality of the variables of each pair of
distinct objects, and each observed relation among the objects.

Source: derived here, after the formula `φ_D` of the source's proof of Theorem 1,
(A1). -/
noncomputable def dataSetAtoms [Finite (Σ l, L.Relations l)] (D : Type*) [L.Structure D]
    [Finite D] : List (UncafAtom L (Nat.card D)) := by
  classical
  let e : Fin (Nat.card D) ≃ D := (Finite.equivFin D).symm
  haveI : Fintype (Σ s : Σ l, L.Relations l, Fin s.1 → D) := Fintype.ofFinite _
  exact
    ((Finset.univ : Finset (Fin (Nat.card D) × Fin (Nat.card D))).toList.filterMap fun p =>
        if p.1 ≠ p.2 then some (UncafAtom.ne p.1 p.2) else none) ++
      ((Finset.univ : Finset (Σ s : Σ l, L.Relations l, Fin s.1 → D)).toList.filterMap fun q =>
        if Structure.RelMap q.1.2 q.2 then some (UncafAtom.rel q.1.2 (e.symm ∘ q.2)) else none)

/- The atomic formulae of `dataSetAtoms D` are the inequalities of distinct variables and the
observed relations of `D`.

Source: derived here. -/
theorem mem_dataSetAtoms [Finite (Σ l, L.Relations l)] {D : Type*} [L.Structure D] [Finite D]
    (a : UncafAtom L (Nat.card D)) :
    a ∈ dataSetAtoms D ↔
      (∃ i j, i ≠ j ∧ a = .ne i j) ∨
        ∃ (k : ℕ) (R : L.Relations k) (y : Fin k → D), Structure.RelMap R y ∧
          a = .rel R ((Finite.equivFin D) ∘ y) := by
  classical
  simp only [dataSetAtoms, List.mem_append, List.mem_filterMap, Finset.mem_toList,
    Finset.mem_univ, true_and, Prod.exists, Sigma.exists]
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨i, j, h⟩
      by_cases hij : i ≠ j
      · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, Option.some.injEq] at h
        exact ⟨i, j, hij, h.symm⟩
      · simp [hij] at h
    · rintro ⟨i, j, hij, rfl⟩
      exact ⟨i, j, by simp [hij]⟩
  · constructor
    · rintro ⟨k, R, y, h⟩
      by_cases hR : Structure.RelMap R y
      · simp only [hR, ↓reduceIte, Option.some.injEq] at h
        exact ⟨k, R, y, hR, by simpa using h.symm⟩
      · simp [hR] at h
    · rintro ⟨k, R, y, hR, rfl⟩
      exact ⟨k, R, y, by simp [hR]⟩

variable [L.IsRelational]

/-- The relational structure on a subset of `M` whose observed relations are those listed by
the relation atoms of `atoms` at the assignment `xs`.

Source: derived here, the data set of the source's Step 2 (proof of Theorem 1). -/
abbrev witnessStructure {M : Type*} {n : ℕ} (atoms : List (UncafAtom L n)) (xs : Fin n → M)
    (S : Set M) : L.Structure S where
  funMap f := isEmptyElim f
  RelMap {k} R y := ∃ s : Fin k → Fin n, UncafAtom.rel R s ∈ atoms ∧ (Subtype.val ∘ y) = xs ∘ s

/-- **The empirical content of a theory is axiomatized by its UNCAF axioms.** For every theory
`T` (a class of structures closed under isomorphism) in a finite relational language, a nonempty
structure belongs to the empirical content `ec(T)` if and only if every UNCAF axiom true in all
members of `T` is true in it: `ec(T) = 𝒯(uncaf(T))`.

The proof follows the source. If an UNCAF axiom of `T` fails in `M` at some assignment, the
assigned objects with the observed relations of the axiom form a data set that `M` rationalizes
and that no member of `T` rationalizes. Conversely, a data set `D` that falsifies `T` gives the
UNCAF axiom `φ_D` saying that no distinct objects carry the relations of `D`; it is true in every
member of `T`, so it holds in `M`, and then `M` does not rationalize `D`.

The source's relation symbols have positive arities; the proof does not use this, and an axiom
with no variables is handled with a one-point data set.

Source: [C. P. Chambers, F. Echenique and E. Shmaya, *The axiomatic structure of empirical
content* (Section III, p. 2309, Theorem 1, and Appendix A, pp. 2315–2316, Lemma 1 and the proof of
Theorem 1)][chambers2014axiomatic]. -/
theorem empiricalContent_iff_model_uncaf [Finite (Σ l, L.Relations l)]
    (T : StructureClass.{u} L) (M : Type u) [L.Structure M] [Nonempty M] :
    T.empiricalContent M ↔ M ⊨ T.uncaf := by
  classical
  rw [Theory.model_iff]
  constructor
  · -- Step 2 of the source: a failing UNCAF axiom gives a falsifying data set.
    rintro hM φ ⟨⟨n, atoms, rfl⟩, hT⟩
    rw [realize_uncafAxiom]
    intro xs hxs
    obtain ⟨m₀⟩ := ‹Nonempty M›
    let S : Set M := Set.range xs ∪ {m₀}
    let _ : L.Structure S := witnessStructure atoms xs S
    have : Finite S := (Set.finite_range xs).union (Set.finite_singleton m₀) |>.to_subtype
    have : Nonempty S := ⟨⟨m₀, Or.inr rfl⟩⟩
    have hrat : Rationalizes L S M := by
      refine ⟨⟨Subtype.val, fun f => isEmptyElim f, ?_⟩, Subtype.val_injective⟩
      rintro k R y ⟨s, hs, hy⟩
      have := (UncafAtom.realize_toBoundedFormula _ xs).1 (hxs _ hs)
      simpa [hy] using this
    obtain ⟨N, _, _, hN, f, hf⟩ := hM S hrat
    have hφN := (realize_uncafAxiom (M := N) atoms).1 (hT N hN)
    let pt : Fin n → S := fun i => ⟨xs i, Or.inl ⟨i, rfl⟩⟩
    refine hφN (f ∘ pt) fun a ha => ?_
    have ha' := (UncafAtom.realize_toBoundedFormula a xs).1 (hxs a ha)
    refine (UncafAtom.realize_toBoundedFormula a (f ∘ pt)).2 ?_
    cases a with
    | eq i j =>
      simp only [Function.comp_apply]
      exact congrArg f (Subtype.ext ha')
    | ne i j =>
      simp only [Function.comp_apply]
      exact fun h => ha' (congrArg Subtype.val (hf h))
    | rel R s =>
      have hS : Structure.RelMap R (pt ∘ s) := ⟨s, ha, rfl⟩
      have := f.map_rel R (pt ∘ s) hS
      simpa [Function.comp_def] using this
  · -- Step 1 of the source: a falsifying data set gives an UNCAF axiom of `T` failing in `M`.
    intro hM D _ _ _ ⟨g, hg⟩
    by_contra hD
    let e : D ≃ Fin (Nat.card D) := Finite.equivFin D
    have hmem : uncafAxiom (dataSetAtoms D) ∈ T.uncaf := by
      refine ⟨⟨_, _, rfl⟩, fun N _ _ hN => ?_⟩
      rw [realize_uncafAxiom]
      intro xs hxs
      have hne : ∀ i j, i ≠ j → xs i ≠ xs j := fun i j hij => by
        have := hxs (.ne i j) ((mem_dataSetAtoms _).2 (Or.inl ⟨i, j, hij, rfl⟩))
        simpa using (UncafAtom.realize_toBoundedFormula _ xs).1 this
      refine hD ⟨N, inferInstance, inferInstance, hN, ⟨xs ∘ e, fun f => isEmptyElim f, ?_⟩, ?_⟩
      · intro k R y hR
        have := hxs (.rel R (e ∘ y)) ((mem_dataSetAtoms _).2 (Or.inr ⟨k, R, y, hR, rfl⟩))
        simpa [Function.comp_def] using (UncafAtom.realize_toBoundedFormula _ xs).1 this
      · intro d d' h
        by_contra hdd
        exact hne (e d) (e d') (e.injective.ne hdd) h
    have := (realize_uncafAxiom (M := M) (dataSetAtoms D)).1 (hM _ hmem) (g ∘ e.symm)
    refine this fun a ha => ?_
    refine (UncafAtom.realize_toBoundedFormula a _).2 ?_
    rcases (mem_dataSetAtoms a).1 ha with ⟨i, j, hij, rfl⟩ | ⟨k, R, y, hR, rfl⟩
    · simp only [Function.comp_apply]
      exact fun h => hij (e.symm.injective (hg h))
    · have := g.map_rel R y hR
      simpa [Function.comp_def, e] using this

end Theorem

end MathlibExt.Economics.RevealedPreference.EmpiricalContent
