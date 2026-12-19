/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.LTL.FreezeDataWord
public import CSLibExt.Logics.LTL.OmegaWord

/-!
# Nested data LTL

Position formulas navigate along the whole word. Class formulas navigate along positions at
which the stored tuple occurs. The tuple consists of the data on a principal downset. Two such
tuples match when an order isomorphism of the downsets preserves the data, as in
`Freeze.PartialValuation.Equivalent`. For finite tree-ordered attributes this compares the
vectors along the respective chains, without requiring the same attribute names.

The paper takes finitely many propositions and attributes, and infinitely many data values.
The interpretation is defined more generally; `Satisfiable` imposes the paper's type assumptions.
The class quantifier uses the inclusive lower bound from the basic data LTL definition, so a
shift to position zero is allowed. We define both class fragments, without decision results.

See [Decker, Habermehl, Leucker and Thoma, §§2, 3 and 5](https://arxiv.org/abs/1404.6064v1).
-/

@[expose] public section

namespace Cslib.LTL.NestedData

universe u v d

/-- Every letter carries a set of propositions and one value per attribute. -/
abbrev Letter (AP : Type u) (Attr : Type v) (Data : Type d) := Set AP × (Attr → Data)

/-- A nonempty finite word or an infinite word of multi-attributed letters. -/
inductive Word (AP : Type u) (Attr : Type v) (Data : Type d) where
  /-- A finite word of length `n + 1`, including its initial position. -/
  | finite {n : ℕ} (letters : Fin (n + 1) → Letter AP Attr Data)
  /-- An infinite word with one letter at every natural-number position. -/
  | infinite (letters : ωSequence (Letter AP Attr Data))

variable {AP : Type u} {Attr : Type v} {Data : Type d}

namespace Word

/-- A natural-number index is in bounds if the word has a letter there. -/
def InBounds : Word AP Attr Data → ℕ → Prop
  | .finite (n := n) _, i => i < n + 1
  | .infinite _, _ => True

/-- Zero-based indices that are in bounds for `w`. -/
abbrev Position (w : Word AP Attr Data) := {i : ℕ // w.InBounds i}

/-- A nonempty word has position zero. -/
def first (w : Word AP Attr Data) : w.Position := ⟨0, by cases w <;> simp [InBounds]⟩

/-- Read a letter at an in-bounds position. -/
def letter : (w : Word AP Attr Data) → w.Position → Letter AP Attr Data
  | .finite w, ⟨i, h⟩ => w ⟨i, h⟩
  | .infinite w, i => w i.val

variable [PartialOrder Attr]

/-- Restrict the valuation at a position to the downset of the given attribute. -/
def datum (w : Word AP Attr Data) (i : w.Position) (x : Attr) :
    Freeze.PartialValuation Attr Data := ⟨x, fun a => (w.letter i).2 a⟩

/-- A position belongs to the stored tuple's class if some attribute's downset valuation
matches that tuple up to `Freeze.PartialValuation.Equivalent`. The attribute need not be the
root of the stored tuple. -/
def InClass (w : Word AP Attr Data) (r : Freeze.PartialValuation Attr Data)
    (i : w.Position) : Prop := ∃ x : Attr, r.Equivalent (w.datum i x)

/-- Changing the representative of the stored tuple does not change its class positions. -/
theorem inClass_congr (w : Word AP Attr Data) (i : w.Position)
    {r s : Freeze.PartialValuation Attr Data} (h : r.Equivalent s) :
    w.InClass r i ↔ w.InClass s i := by
  have equiv := Freeze.PartialValuation.equivalence (Attr := Attr) (Value := Data)
  exact ⟨fun ⟨x, hx⟩ => ⟨x, equiv.trans (equiv.symm h) hx⟩,
    fun ⟨x, hx⟩ => ⟨x, equiv.trans h hx⟩⟩

/-- The least class position strictly after `i`. The set can be empty. -/
def IsNextInClass (w : Word AP Attr Data) (r : Freeze.PartialValuation Attr Data)
    (i j : w.Position) : Prop := IsLeast {k | i < k ∧ w.InClass r k} j

/-- The greatest class position strictly before `i`. The set can be empty. -/
def IsPrevInClass (w : Word AP Attr Data) (r : Freeze.PartialValuation Attr Data)
    (i j : w.Position) : Prop := IsGreatest {k | k < i ∧ w.InClass r k} j

end Word

mutual

/-- Position formulas of nested data LTL. The grammar has propositional atoms, negation and
conjunction, whole-word next, previous, until and since, and a class quantifier that stores
an attribute's downset valuation and shifts by an integer before entering a class formula. -/
inductive PositionFormula (AP : Type u) (Attr : Type v) where
  /-- Test a proposition at the current position. -/
  | atom (p : AP)
  /-- Negate a position formula. -/
  | not (φ : PositionFormula AP Attr)
  /-- Conjoin two position formulas. -/
  | and (φ ψ : PositionFormula AP Attr)
  /-- Require an immediate successor that satisfies the operand. -/
  | next (φ : PositionFormula AP Attr)
  /-- Require an immediate predecessor that satisfies the operand. -/
  | prev (φ : PositionFormula AP Attr)
  /-- Strong until along positions of the whole word. -/
  | until (φ ψ : PositionFormula AP Attr)
  /-- Strong since along positions of the whole word. -/
  | since (φ ψ : PositionFormula AP Attr)
  /-- Bind the current downset valuation at `x`, then shift by the signed offset. -/
  | bindClass (x : Attr) (offset : ℤ) (φ : ClassFormula AP Attr)

/-- Class formulas of nested data LTL. The grammar has stored-tuple tests, negation and
conjunction, class-restricted next, previous, until and since, and embedded position formulas. -/
inductive ClassFormula (AP : Type u) (Attr : Type v) where
  /-- Test the stored tuple against the current downset valuation at `x`. -/
  | check (x : Attr)
  /-- Negate a class formula. -/
  | not (φ : ClassFormula AP Attr)
  /-- Conjoin two class formulas. -/
  | and (φ ψ : ClassFormula AP Attr)
  /-- Require the nearest strictly later class position to exist and satisfy the operand. -/
  | next (φ : ClassFormula AP Attr)
  /-- Require the nearest strictly earlier class position to exist and satisfy the operand. -/
  | prev (φ : ClassFormula AP Attr)
  /-- Strong until restricted to positions in the class. -/
  | until (φ ψ : ClassFormula AP Attr)
  /-- Strong since restricted to positions in the class. -/
  | since (φ ψ : ClassFormula AP Attr)
  /-- Evaluate a position formula without using the stored tuple. -/
  | position (φ : PositionFormula AP Attr)

end

variable [PartialOrder Attr]

mutual

/-- Truth of a position formula at the zero-based position `i`, following Decker et al.,
§§3 and 5. Atoms read the letter's propositions; negation and conjunction are Boolean.
Next and previous require the adjacent position to exist and satisfy the operand.
Until requires a witness of the right operand at or after `i` and the left operand on the
interval from `i` up to but excluding the witness. Since requires a witness at or before `i`
and the left operand strictly after the witness through `i`.
The class quantifier at attribute `x` stores the downset valuation at `i`, then evaluates
the class body at `i + offset`. This destination must be nonnegative and, in a finite word,
less than the word's length; the offset itself may be negative. The stored valuation does
not come from the destination. -/
def PositionFormula.SatisfiesAt (w : Word AP Attr Data) :
    PositionFormula AP Attr → w.Position → Prop
  | .atom p, i => p ∈ (w.letter i).1
  | .not φ, i => ¬ PositionFormula.SatisfiesAt w φ i
  | .and φ ψ, i => PositionFormula.SatisfiesAt w φ i ∧ PositionFormula.SatisfiesAt w ψ i
  | .next φ, i => ∃ j : w.Position, j.val = i.val + 1 ∧ PositionFormula.SatisfiesAt w φ j
  | .prev φ, i => ∃ j : w.Position, j.val + 1 = i.val ∧ PositionFormula.SatisfiesAt w φ j
  | .until φ ψ, i =>
    ∃ j, i ≤ j ∧ PositionFormula.SatisfiesAt w ψ j ∧
      ∀ k, i ≤ k → k < j → PositionFormula.SatisfiesAt w φ k
  | .since φ ψ, i =>
    ∃ j, j ≤ i ∧ PositionFormula.SatisfiesAt w ψ j ∧
      ∀ k, j < k → k ≤ i → PositionFormula.SatisfiesAt w φ k
  | .bindClass x offset φ, i =>
    ∃ j : w.Position, (j.val : ℤ) = (i.val : ℤ) + offset ∧
      ClassFormula.SatisfiesAt w φ j (w.datum i x)

/-- Truth of a class formula at position `i` with a stored downset valuation `r`, following
Decker et al., §§3 and 5. The test `check x` compares the downset valuation at `x` at this
position with `r` up to `Freeze.PartialValuation.Equivalent`. Negation and conjunction are Boolean;
an embedded position formula is evaluated at `i` without using `r`.
Class next and previous require the nearest strictly later or earlier class position to
exist and satisfy the operand. Class until requires a class position at or after `i`
satisfying the right operand, and tests the left operand at class positions from `i` up to
but excluding the witness. Class since requires a class position at or before `i` satisfying
the right operand, and tests the left operand at class positions strictly after the witness
through `i`. The starting position need not itself belong to the class. -/
def ClassFormula.SatisfiesAt (w : Word AP Attr Data) :
    ClassFormula AP Attr → w.Position → Freeze.PartialValuation Attr Data → Prop
  | .check x, i, r => (w.datum i x).Equivalent r
  | .not φ, i, r => ¬ ClassFormula.SatisfiesAt w φ i r
  | .and φ ψ, i, r => ClassFormula.SatisfiesAt w φ i r ∧ ClassFormula.SatisfiesAt w ψ i r
  | .next φ, i, r => ∃ j, w.IsNextInClass r i j ∧ ClassFormula.SatisfiesAt w φ j r
  | .prev φ, i, r => ∃ j, w.IsPrevInClass r i j ∧ ClassFormula.SatisfiesAt w φ j r
  | .until φ ψ, i, r =>
    ∃ j, i ≤ j ∧ w.InClass r j ∧ ClassFormula.SatisfiesAt w ψ j r ∧
      ∀ k, i ≤ k → k < j → w.InClass r k → ClassFormula.SatisfiesAt w φ k r
  | .since φ ψ, i, r =>
    ∃ j, j ≤ i ∧ w.InClass r j ∧ ClassFormula.SatisfiesAt w ψ j r ∧
      ∀ k, j < k → k ≤ i → w.InClass r k → ClassFormula.SatisfiesAt w φ k r
  | .position φ, i, _ => PositionFormula.SatisfiesAt w φ i

end

/-- Which direction of local class navigation a fragment permits. -/
inductive ClassDirection where
  /-- Disallow the class past operators (ND-LTL⁺). -/
  | future
  /-- Disallow the class future operators (ND-LTL⁻). -/
  | past

mutual

/-- A position formula is in `dir` when all its class subformulas obey that direction.
Position next, previous, until and since are allowed in both fragments. -/
def PositionFormula.InFragment (dir : ClassDirection) : PositionFormula AP Attr → Prop
  | .atom _ => True
  | .not φ | .next φ | .prev φ => PositionFormula.InFragment dir φ
  | .and φ ψ | .until φ ψ | .since φ ψ =>
    PositionFormula.InFragment dir φ ∧ PositionFormula.InFragment dir ψ
  | .bindClass _ _ φ => ClassFormula.InFragment dir φ

/-- A class formula is in `dir` if next and until occur only for `future`, and previous and since
only for `past`. This restriction also applies inside embedded position formulas. -/
def ClassFormula.InFragment (dir : ClassDirection) : ClassFormula AP Attr → Prop
  | .check _ => True
  | .not φ => ClassFormula.InFragment dir φ
  | .and φ ψ => ClassFormula.InFragment dir φ ∧ ClassFormula.InFragment dir ψ
  | .next φ => dir = .future ∧ ClassFormula.InFragment dir φ
  | .prev φ => dir = .past ∧ ClassFormula.InFragment dir φ
  | .until φ ψ => dir = .future ∧ ClassFormula.InFragment dir φ ∧ ClassFormula.InFragment dir ψ
  | .since φ ψ => dir = .past ∧ ClassFormula.InFragment dir φ ∧ ClassFormula.InFragment dir ψ
  | .position φ => PositionFormula.InFragment dir φ

end

/-- Embed ordinary future LTL in the position grammar, without class operators.
For the truth constant, the chosen atom `q` supplies the tautology `¬(q ∧ ¬q)`. -/
def PositionFormula.ofLTL (q : AP) : Cslib.LTL.Formula AP → PositionFormula AP Attr
  | .top => .not (.and (.atom q) (.not (.atom q)))
  | .atom p => .atom p
  | .not p => .not (PositionFormula.ofLTL q p)
  | .and p r => .and (PositionFormula.ofLTL q p) (PositionFormula.ofLTL q r)
  | .next p => .next (PositionFormula.ofLTL q p)
  | .until p r => .until (PositionFormula.ofLTL q p) (PositionFormula.ofLTL q r)

/-- On an infinite word, the ordinary LTL embedding preserves truth at each position. -/
theorem PositionFormula.satisfiesAt_ofLTL (q : AP) (w : ωSequence (Letter AP Attr Data))
    (p : Cslib.LTL.Formula AP) (i : ℕ) : (ofLTL q p).SatisfiesAt (.infinite w) ⟨i, trivial⟩ ↔
      Cslib.LTL.Word.SatisfiesAt (fun a b => b ∈ a.1) w i p := by
  induction p generalizing i with
  | top =>
    simp [ofLTL, SatisfiesAt, Cslib.LTL.Word.SatisfiesAt, Cslib.LTL.Word.Satisfies.top_iff]
  | atom p =>
    simp only [ofLTL, SatisfiesAt, Word.letter, Cslib.LTL.Word.SatisfiesAt,
      Cslib.LTL.Word.Satisfies.atom_iff, ωSequence.get_drop, Nat.add_zero]
  | not p ih =>
    simp only [ofLTL, SatisfiesAt, ih, Cslib.LTL.Word.SatisfiesAt,
      Cslib.LTL.Word.Satisfies.not_iff]
  | and p r hp hr =>
    simp only [ofLTL, SatisfiesAt, hp, hr, Cslib.LTL.Word.SatisfiesAt,
      Cslib.LTL.Word.Satisfies.and_iff]
  | next p ih =>
    simp only [ofLTL, SatisfiesAt, Cslib.LTL.Word.SatisfiesAt]
    rw [Cslib.LTL.Word.Satisfies.next_iff, Cslib.LTL.Word.satisfiesAt_drop, ← ih]
    constructor
    · rintro ⟨j, hj, hp⟩
      have he : j = (⟨i + 1, trivial⟩ : (Word.infinite w).Position) := Subtype.ext hj
      exact he ▸ hp
    · exact fun h => ⟨⟨i + 1, trivial⟩, rfl, h⟩
  | «until» p r hp hr =>
    change _ ↔ Cslib.LTL.Word.Satisfies (fun a b => b ∈ a.1) (w.drop i) (.until p r)
    rw [Cslib.LTL.Word.Satisfies.until_iff]
    simp only [Cslib.LTL.Word.satisfiesAt_drop, ofLTL, SatisfiesAt]
    constructor
    · rintro ⟨j, hij, hright, hleft⟩
      change i ≤ j.val at hij
      refine ⟨j.val - i, ?_, ?_⟩
      · have h := (hr j.val).mp hright
        have he : i + (j.val - i) = j.val := by omega
        simpa only [he] using h
      · intro k hk
        exact (hp (i + k)).mp (hleft ⟨i + k, trivial⟩
          (show i ≤ i + k by omega) (show i + k < j.val by omega))
    · rintro ⟨j, hright, hleft⟩
      refine ⟨⟨i + j, trivial⟩, (show i ≤ i + j by omega), (hr _).mpr hright, ?_⟩
      intro k hik hkj
      change i ≤ k.val at hik
      change k.val < i + j at hkj
      have he : i + (k.val - i) = k.val := by omega
      apply (hp k.val).mpr
      simpa only [he] using hleft (k.val - i) (by omega)

/-- A word models a position formula if it holds at the first position. -/
def PositionFormula.Models (φ : PositionFormula AP Attr) (w : Word AP Attr Data) : Prop :=
  φ.SatisfiesAt w w.first

/-- A position formula is satisfiable if it holds at position zero in some nonempty finite or
infinite word. Propositions and attributes are finite, the attribute order has linearly ordered
principal downsets, and the data domain is infinite. -/
def PositionFormula.Satisfiable (φ : PositionFormula AP Attr) (Data : Type d)
    [Finite AP] [Finite Attr] [Fact (Freeze.IsTreeQuasiOrder Attr)] [Infinite Data] : Prop :=
  ∃ w : Word AP Attr Data, φ.Models w

end Cslib.LTL.NestedData
