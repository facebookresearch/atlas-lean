/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.ProdSigma
public import Mathlib.ModelTheory.Semantics

/-!
# A first-order sentence for tile matching

A tile is a function `t : Fin 4 → ℕ`; its values at `0`, `1`, `2` and `3` are its top, right,
bottom and left colours. For a list `S` of tiles, `tileLanguage S` has binary relation
symbols `H` and `V` and a unary relation symbol `P t` for each tile `t` in `S`, and
`tileSentence S` is a sentence of that language built from `S`. An expansion of a structure
`(A, H, V)` by predicates `P t` satisfies `tileSentence S` exactly when each element of `A` lies
in exactly one `P t` and the tiles match along `H` and along `V` (`realize_tileSentence_iff`).

The map `S ↦ tileSentence S` is an explicit construction by conjunctions and disjunctions taken
along the list `S`; that it is computable is not stated. The finite set of tiles is given as a
list; repeated entries add no symbols, as the language has one symbol for each tile in `S`.

## References

* [A. Kuusisto, J. Meyers and J. Virtema, *Undecidable First-Order Theories of Affine
  Geometries* (§2.4, p. 7, and Lemma 2.5, p. 8)][kuusisto2013undecidable]
-/

public section

namespace MathlibExt.ModelTheory.TileMatchingSentence

open FirstOrder Language

/-- **Relation symbols for tile matching.** For a list `S` of tiles `t : Fin 4 → ℕ`, a binary
symbol `H`, a binary symbol `V`, and a unary symbol `P t` for each tile `t` in `S`.

Source: [A. Kuusisto, J. Meyers and J. Virtema, *Undecidable First-Order Theories of Affine
Geometries* (§2.4, p. 7)][kuusisto2013undecidable]. -/
inductive TileRelation (S : List (Fin 4 → ℕ)) : ℕ → Type
  /-- The binary symbol `H`. -/
  | horizontal : TileRelation S 2
  /-- The binary symbol `V`. -/
  | vertical : TileRelation S 2
  /-- The unary symbol `P t` of a tile `t` in `S`. -/
  | tile (t : {t // t ∈ S}) : TileRelation S 1

/-- **The vocabulary of tile matching.** For a list `S` of tiles, the relational language with
binary symbols `H` and `V` and a unary symbol `P t` for each tile `t` in `S`, and no function
symbols.

Source: [A. Kuusisto, J. Meyers and J. Virtema, *Undecidable First-Order Theories of Affine
Geometries* (§2.4, p. 7)][kuusisto2013undecidable]. -/
abbrev tileLanguage (S : List (Fin 4 → ℕ)) : Language := ⟨fun _ => Empty, TileRelation S⟩

variable {S : List (Fin 4 → ℕ)} {A : Type*}

/-- **Expansion by tile predicates.** On a type `A` with binary relations `H` and `V`, the
structure of `tileLanguage S` that interprets `H` and `V` by the given relations and each `P t`
by the given subset `P t` of `A`. No condition is imposed on the subsets.

Source: [A. Kuusisto, J. Meyers and J. Virtema, *Undecidable First-Order Theories of Affine
Geometries* (§2.4, p. 7)][kuusisto2013undecidable]. -/
@[expose, instance_reducible] def tileExpansion (H V : A → A → Prop) (P : {t // t ∈ S} → Set A) :
    (tileLanguage S).Structure A where
  RelMap | .horizontal => fun x => H (x 0) (x 1)
         | .vertical => fun x => V (x 0) (x 1)
         | .tile t => fun x => x 0 ∈ P t

private abbrev TermAt (S : List (Fin 4 → ℕ)) (n : ℕ) := (tileLanguage S).Term (Empty ⊕ Fin n)
private abbrev bound {n : ℕ} (i : Fin n) : TermAt S n := .var (.inr i)
private abbrev tileAtom {n : ℕ} (t : {t // t ∈ S}) (x : TermAt S n) :=
  Relations.boundedFormula₁ (L := tileLanguage S) (TileRelation.tile t) x
private abbrev noPair {n : ℕ} (ps : List ({t // t ∈ S} × {t // t ∈ S})) (x y : TermAt S n) :
    (tileLanguage S).BoundedFormula Empty n :=
  (ps.map fun p => (tileAtom p.1 x ⊓ tileAtom p.2 y).not).foldr (· ⊓ ·) ⊤

/-- **The tile-matching sentence.** For a list `S` of tiles, the conjunction of four sentences:
every element satisfies `P t` for some tile `t` in `S`; no element satisfies both `P t` and
`P t'` for distinct tiles `t` and `t'` in `S`; whenever `H x y`, no tiles `t` and `t'` in `S`
with right colour `t 1` different from left colour `t' 3` have `P t x` and `P t' y`; and
whenever `V x y`, no tiles `t` and `t'` in `S` with top colour `t 0` different from bottom
colour `t' 2` have `P t x` and `P t' y`. Each disjunction and conjunction over tiles is taken
along the list `S`.

Source: [A. Kuusisto, J. Meyers and J. Virtema, *Undecidable First-Order Theories of Affine
Geometries* (§2.4, p. 7, and Lemma 2.5, p. 8)][kuusisto2013undecidable]; the source asserts
that such a sentence can be computed, and this explicit sentence is derived here. -/
def tileSentence (S : List (Fin 4 → ℕ)) : (tileLanguage S).Sentence :=
  ((S.attach.map fun t => tileAtom t (bound (0 : Fin 1))).foldr (· ⊔ ·) ⊥).alls ⊓
    (noPair ((S.attach ×ˢ S.attach).filter fun p => p.1 ≠ p.2) (bound (0 : Fin 1))
      (bound 0)).alls ⊓
    ((Relations.boundedFormula₂ (L := tileLanguage S) TileRelation.horizontal
      (bound (0 : Fin 2)) (bound 1)).imp
      (noPair ((S.attach ×ˢ S.attach).filter fun p => p.1.1 1 ≠ p.2.1 3) (bound 0)
        (bound 1))).alls ⊓
    ((Relations.boundedFormula₂ (L := tileLanguage S) TileRelation.vertical
      (bound (0 : Fin 2)) (bound 1)).imp
      (noPair ((S.attach ×ˢ S.attach).filter fun p => p.1.1 0 ≠ p.2.1 2) (bound 0)
        (bound 1))).alls

section Eval

variable (H V : A → A → Prop) (P : {t // t ∈ S} → Set A)

private theorem realize_tileAtom {n : ℕ} (t : {t // t ∈ S}) (i : Fin n) (xs : Fin n → A) :
    @BoundedFormula.Realize _ A (tileExpansion H V P) _ _ (tileAtom t (bound i)) default xs ↔
      xs i ∈ P t :=
  Iff.rfl

private theorem realize_horizontal {n : ℕ} (i j : Fin n) (xs : Fin n → A) :
    @BoundedFormula.Realize _ A (tileExpansion H V P) _ _
      (Relations.boundedFormula₂ (L := tileLanguage S) TileRelation.horizontal (bound i)
        (bound j)) default xs ↔ H (xs i) (xs j) :=
  Iff.rfl

private theorem realize_vertical {n : ℕ} (i j : Fin n) (xs : Fin n → A) :
    @BoundedFormula.Realize _ A (tileExpansion H V P) _ _
      (Relations.boundedFormula₂ (L := tileLanguage S) TileRelation.vertical (bound i)
        (bound j)) default xs ↔ V (xs i) (xs j) :=
  Iff.rfl

private theorem realize_cover (xs : Fin 1 → A) :
    @BoundedFormula.Realize _ A (tileExpansion H V P) _ _
      ((S.attach.map fun t => tileAtom t (bound (0 : Fin 1))).foldr (· ⊔ ·) ⊥) default xs ↔
      ∃ t, xs 0 ∈ P t := by
  let := tileExpansion H V P
  rw [BoundedFormula.realize_foldr_sup]
  constructor
  · rintro ⟨φ, hφ, h⟩
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hφ
    exact ⟨t, (realize_tileAtom H V P t 0 xs).mp h⟩
  · rintro ⟨t, ht⟩
    exact ⟨_, List.mem_map.mpr ⟨t, List.mem_attach _ _, rfl⟩,
      (realize_tileAtom H V P t 0 xs).mpr ht⟩

private theorem realize_noPair {n : ℕ} (ps : List ({t // t ∈ S} × {t // t ∈ S})) (i j : Fin n)
    (xs : Fin n → A) :
    @BoundedFormula.Realize _ A (tileExpansion H V P) _ _ (noPair ps (bound i) (bound j))
      default xs ↔ ∀ p ∈ ps, ¬(xs i ∈ P p.1 ∧ xs j ∈ P p.2) := by
  let := tileExpansion H V P
  rw [BoundedFormula.realize_foldr_inf, List.forall_mem_map]
  simp only [BoundedFormula.realize_not, BoundedFormula.realize_inf, realize_tileAtom]

private theorem eval_tileSentence :
    @Sentence.Realize _ A (tileExpansion H V P) (tileSentence S) ↔
      (((∀ x : Fin 1 → A, ∃ t, x 0 ∈ P t) ∧
        (∀ x : Fin 1 → A, ∀ t t' : {t // t ∈ S}, t ≠ t' → ¬(x 0 ∈ P t ∧ x 0 ∈ P t'))) ∧
        (∀ x : Fin 2 → A, H (x 0) (x 1) → ∀ t t' : {t // t ∈ S}, t.1 1 ≠ t'.1 3 →
          ¬(x 0 ∈ P t ∧ x 1 ∈ P t'))) ∧
        (∀ x : Fin 2 → A, V (x 0) (x 1) → ∀ t t' : {t // t ∈ S}, t.1 0 ≠ t'.1 2 →
          ¬(x 0 ∈ P t ∧ x 1 ∈ P t')) := by
  simp only [tileSentence, Sentence.Realize, Formula.realize_inf, BoundedFormula.realize_alls,
    BoundedFormula.realize_imp, realize_cover, realize_noPair, realize_horizontal,
    realize_vertical, List.mem_filter, List.mem_product, List.mem_attach, and_self, true_and,
    decide_eq_true_eq, Prod.forall]

end Eval

/-- **Tile matching is expressed by `tileSentence`.** For a list `S` of tiles, a type `A` with
binary relations `H` and `V`, and subsets `P t` of `A` for the tiles `t` in `S`, the expansion
`tileExpansion H V P` satisfies `tileSentence S` if and only if each element of `A` lies in
`P t` for exactly one tile `t` in `S`; whenever `H a b`, `a ∈ P t` and `b ∈ P t'`, the right
colour `t 1` equals the left colour `t' 3`; and whenever `V a b`, `a ∈ P t` and `b ∈ P t'`, the
top colour `t 0` equals the bottom colour `t' 2`. The list `S` may be empty. That the map
`S ↦ tileSentence S` is computable is not stated.

Source: [A. Kuusisto, J. Meyers and J. Virtema, *Undecidable First-Order Theories of Affine
Geometries* (§2.4, p. 7, and Lemma 2.5, p. 8)][kuusisto2013undecidable]: §2.4 gives the three
tiling conditions for a finite nonempty set of tiles, and Lemma 2.5 says that from the set of
tiles one can compute a first-order sentence such that a structure has an expansion meeting the
conditions exactly when it has an expansion satisfying that sentence. The ATLAS roadmap page *A
first-order sentence for tile matching* characterizes each expansion; for this explicit sentence
the characterization is derived here. -/
theorem realize_tileSentence_iff (H V : A → A → Prop) (P : {t // t ∈ S} → Set A) :
    @Sentence.Realize _ A (tileExpansion H V P) (tileSentence S) ↔
      (∀ a, ∃! t : {t // t ∈ S}, a ∈ P t) ∧
        (∀ a b, H a b → ∀ t t' : {t // t ∈ S}, a ∈ P t → b ∈ P t' → t.1 1 = t'.1 3) ∧
        (∀ a b, V a b → ∀ t t' : {t // t ∈ S}, a ∈ P t → b ∈ P t' → t.1 0 = t'.1 2) := by
  rw [eval_tileSentence]
  constructor
  · rintro ⟨⟨⟨hc, hd⟩, hh⟩, hv⟩
    refine ⟨fun a => ?_, fun a b hab t t' ha hb => ?_, fun a b hab t t' ha hb => ?_⟩
    · obtain ⟨t, ht⟩ := hc fun _ => a
      refine ⟨t, ht, fun t' ht' => ?_⟩
      by_contra h
      exact hd (fun _ => a) t' t h ⟨ht', ht⟩
    · by_contra h
      exact hh ![a, b] hab t t' h ⟨ha, hb⟩
    · by_contra h
      exact hv ![a, b] hab t t' h ⟨ha, hb⟩
  · rintro ⟨hu, hh, hv⟩
    refine ⟨⟨⟨fun x => (hu (x 0)).exists, fun x t t' htt' ⟨ht, ht'⟩ => ?_⟩,
      fun x hx t t' htt' ⟨ht, ht'⟩ => htt' (hh _ _ hx t t' ht ht')⟩,
      fun x hx t t' htt' ⟨ht, ht'⟩ => htt' (hv _ _ hx t t' ht ht')⟩
    exact htt' ((hu (x 0)).unique ht ht')

end MathlibExt.ModelTheory.TileMatchingSentence
