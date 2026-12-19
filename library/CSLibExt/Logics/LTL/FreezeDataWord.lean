/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.LTL.Syntax
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Interval.Set.Defs

/-!
# Freeze LTL with quasi-ordered attributes

The source takes a finite alphabet, a finite preordered attribute type and an infinite data
domain. The finite-word semantics itself does not need those cardinality assumptions. It also
does not require antisymmetry or the tree condition. An empty initial register gives a uniform
interpretation of sentences, even when there are no attributes.

## References

* Normann Decker and Daniel Thoma, *On Freeze LTL with Ordered Attributes*, FoSSaCS 2016,
  LNCS 9634, pp. 269–284, Section 2, <https://doi.org/10.1007/978-3-662-49630-5_16>.
  See also Section 2, pp. 5–6 of the extended version, <https://arxiv.org/abs/1504.06355v2>.
-/

@[expose] public section

namespace Cslib.LTL.Freeze

/-- **Freeze LTL formulas.** Letters from `Letter` are atoms. Negation, conjunction, next and
until use the constructor conventions of `Cslib.LTL.Formula`. The freeze constructor binds the
register for its subformula and the check constructor reads the register, each at an attribute
from `Attr`. There is no primitive truth constant in this grammar (Decker and Thoma, §2). -/
inductive Formula (Letter Attr : Type*) where
  | atom (a : Letter)
  | not (φ : Formula Letter Attr)
  | and (φ ψ : Formula Letter Attr)
  | next (φ : Formula Letter Attr)
  | until (φ ψ : Formula Letter Attr)
  | freeze (x : Attr) (φ : Formula Letter Attr)
  | check (x : Attr)

/-- **Partial data valuations.** Over a preordered type `Attr`, a partial valuation gives a value
at each attribute in the principal downset `Set.Iic root` of a chosen attribute `root`. -/
structure PartialValuation (Attr Value : Type*) [Preorder Attr] where
  /-- **Root.** The attribute whose principal downset is the domain of the valuation. -/
  root : Attr
  /-- **Stored values.** The data values on the principal downset of the root. -/
  values : Set.Iic root → Value

variable {Letter Attr Value : Type*}

/-- **Guarded sentences.** A freeze LTL formula is a sentence if every check occurs in the
scope of a freeze (Decker and Thoma, §2, after the semantic clauses). -/
def Formula.IsSentence : Formula Letter Attr → Prop
  | .atom _ | .freeze _ _ => True
  | .check _ => False
  | .not φ | .next φ => IsSentence φ
  | .and φ ψ | .until φ ψ => IsSentence φ ∧ IsSentence ψ

/-- **A freeze guards its body.** A formula with an outer freeze is a sentence. -/
theorem Formula.isSentence_freeze (x : Attr) (φ : Formula Letter Attr) :
    (Formula.freeze x φ).IsSentence := trivial

/-- **A bare check is unguarded.** A check alone is not a sentence. -/
theorem Formula.not_isSentence_check (x : Attr) :
    ¬ (Formula.check (Letter := Letter) x).IsSentence := id

/-- **Guardedness under next.** Applying next does not change whether a formula is a sentence. -/
theorem Formula.isSentence_next_iff {φ : Formula Letter Attr} :
    (Formula.next φ).IsSentence ↔ φ.IsSentence := Iff.rfl

variable [Preorder Attr]

/-- **Equivalence of partial data valuations.** Two partial valuations are equivalent if there is
an order isomorphism of their principal downsets that preserves the value at every attribute
(Decker and Thoma, §2, pp. 5–6 of the extended version). -/
def PartialValuation.Equivalent (r s : PartialValuation Attr Value) : Prop :=
  ∃ e : Set.Iic r.root ≃o Set.Iic s.root, ∀ a, r.values a = s.values (e a)

/-- **Equivalence laws for partial valuations.** Value-preserving order isomorphism of the
respective domains is reflexive, symmetric and transitive. -/
theorem PartialValuation.equivalence :
    Equivalence (Equivalent (Attr := Attr) (Value := Value)) where
  refl _ := ⟨OrderIso.refl _, fun _ => rfl⟩
  symm := by
    rintro r s ⟨e, h⟩
    exact ⟨e.symm, fun a => by simpa using (h (e.symm a)).symm⟩
  trans := by
    rintro r s t ⟨e, h⟩ ⟨f, k⟩
    exact ⟨e.trans f, fun a => (h a).trans (k (e a))⟩

/-- **Finite-word satisfaction at a position.** A word `w` of length `n + 1` carries a letter
and a valuation `Attr → Value` at each position, indexed from zero. An atom tests the current
letter, and negation and conjunction have their usual meanings. Next requires a successor in
`w`. For until, the right operand holds at a position $k \ge i$ of `w`, and the left operand
holds at every $j$ with $i \le j < k$, using the same register throughout. Freeze at $x$ replaces
the register for the body by the current valuation restricted to $\mathrm{cl}(x)$. A check at
$x$ fails on an empty register; otherwise for some $y$ below or equal to the stored root, the
restriction of the register to $\mathrm{cl}(y)$ is equivalent to the current valuation on
$\mathrm{cl}(x)$. No finiteness of the types or antisymmetry of the attribute order is required.
See Decker and Thoma, §2, “Semantics of LTL↓qo” (extended version, pp. 5–6). -/
def SatisfiesAt {n : ℕ} (w : Fin (n + 1) → Letter × (Attr → Value)) :
    Formula Letter Attr → Fin (n + 1) → Option (PartialValuation Attr Value) → Prop
  | .atom a, i, _ => (w i).1 = a
  | .not φ, i, r => ¬ SatisfiesAt w φ i r
  | .and φ ψ, i, r => SatisfiesAt w φ i r ∧ SatisfiesAt w ψ i r
  | .next φ, i, r => ∃ j : Fin (n + 1), j.val = i.val + 1 ∧ SatisfiesAt w φ j r
  | .until φ ψ, i, r =>
      ∃ k, i ≤ k ∧ SatisfiesAt w ψ k r ∧ ∀ j, i ≤ j → j < k → SatisfiesAt w φ j r
  | .freeze x φ, i, _ => SatisfiesAt w φ i (some ⟨x, fun a => (w i).2 a⟩)
  | .check _, _, none => False
  | .check x, i, some r =>
      ∃ y : Set.Iic r.root, PartialValuation.Equivalent
        ⟨y.val, fun a => r.values ⟨a, le_trans a.property y.property⟩⟩
        ⟨x, fun a => (w i).2 a⟩

namespace SatisfiesAt

variable {n : ℕ} {w : Fin (n + 1) → Letter × (Attr → Value)} {i : Fin (n + 1)}
  {r s : Option (PartialValuation Attr Value)} {φ ψ : Formula Letter Attr}

/-- **Letter test.** An atom holds exactly when it is the letter at the current position. -/
theorem atom_iff {a : Letter} : SatisfiesAt w (.atom a) i r ↔ (w i).1 = a := Iff.rfl

/-- **Negation.** Negation holds exactly when its operand does not, at the same position and
register. -/
theorem not_iff : SatisfiesAt w (.not φ) i r ↔ ¬ SatisfiesAt w φ i r := Iff.rfl

/-- **Conjunction.** Both operands are tested at the same position and register. -/
theorem and_iff : SatisfiesAt w (.and φ ψ) i r ↔ SatisfiesAt w φ i r ∧ SatisfiesAt w ψ i r :=
  Iff.rfl

/-- **Strong next.** Next holds exactly when an in-bounds immediate successor satisfies the
operand with the same register. -/
theorem next_iff : SatisfiesAt w (.next φ) i r ↔
    ∃ j : Fin (n + 1), j.val = i.val + 1 ∧ SatisfiesAt w φ j r := Iff.rfl

/-- **Strong until.** The right operand holds at a position $k$ at or after $i$, and the left
operand holds at all positions in $[i,k)$, with the same register. -/
theorem until_iff : SatisfiesAt w (.until φ ψ) i r ↔
    ∃ k, i ≤ k ∧ SatisfiesAt w ψ k r ∧ ∀ j, i ≤ j → j < k → SatisfiesAt w φ j r := Iff.rfl

/-- **Freezing a valuation.** The body is evaluated at the same position with the old register
replaced by the current valuation on the indicated principal downset. -/
theorem freeze_iff {x : Attr} : SatisfiesAt w (.freeze x φ) i r ↔
    SatisfiesAt w φ i (some ⟨x, fun a => (w i).2 a⟩) := Iff.rfl

/-- **Checking an empty register.** A check never holds with no stored valuation. -/
theorem not_check_none (x : Attr) : ¬ SatisfiesAt w (.check x) i none := id

/-- **Checking a stored valuation.** A check at $x$ holds exactly when there is a stored attribute
$y$ and an order isomorphism from $\mathrm{cl}(y)$ to $\mathrm{cl}(x)$ matching each of the
stored values at or below $y$ to its current value. -/
theorem check_some_iff {x : Attr} {d : PartialValuation Attr Value} :
    SatisfiesAt w (.check x) i (some d) ↔
      ∃ (y : Attr) (hy : y ≤ d.root) (e : Set.Iic y ≃o Set.Iic x),
        ∀ a : Set.Iic y, d.values ⟨a, le_trans a.property hy⟩ = (w i).2 (e a) := by
  constructor
  · rintro ⟨⟨y, hy⟩, e, h⟩
    exact ⟨y, hy, e, h⟩
  · rintro ⟨y, hy, e, h⟩
    exact ⟨⟨y, hy⟩, e, h⟩

/-- **Register independence of sentences.** At any position of a nonempty finite word, the truth
of a guarded sentence is the same for any two initial registers, including an empty one. -/
theorem iff_of_isSentence (h : φ.IsSentence) : SatisfiesAt w φ i r ↔ SatisfiesAt w φ i s := by
  induction φ generalizing i r s with
  | atom => rfl
  | not φ ih => exact not_congr (ih h)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ h.1) (ihψ h.2)
  | next φ ih =>
      exact exists_congr fun _ => and_congr Iff.rfl (ih h)
  | «until» φ ψ ihφ ihψ =>
      simp only [SatisfiesAt, ihφ h.1 (r := r) (s := s), ihψ h.2 (r := r) (s := s)]
  | freeze => rfl
  | check => exact h.elim

end SatisfiesAt

/-- **Sentence satisfaction on a word.** A nonempty finite data word satisfies a formula if it
is a sentence and holds at the first position with no register (Decker and Thoma, §2, after the
semantic clauses). `SatisfiesAt.iff_of_isSentence` shows that any initial register gives the same
truth value for a sentence. -/
def Satisfies {n : ℕ} (w : Fin (n + 1) → Letter × (Attr → Value))
    (φ : Formula Letter Attr) : Prop :=
  φ.IsSentence ∧ SatisfiesAt w φ 0 none

/-- **Sentence satisfaction at the first position.** For a guarded formula, word satisfaction
is equivalent to satisfaction at the first position with any initial register. -/
theorem satisfies_iff_at {n : ℕ} {w : Fin (n + 1) → Letter × (Attr → Value)}
    {φ : Formula Letter Attr} (h : φ.IsSentence) (r : Option (PartialValuation Attr Value)) :
    Satisfies w φ ↔ SatisfiesAt w φ 0 r :=
  (and_iff_right h).trans (SatisfiesAt.iff_of_isSentence h)

/-- **Finite-word satisfiability.** A formula is satisfiable over `Value` if it is a sentence
satisfied by some nonempty finite data word over the given letters and preordered attributes.
The definition applies in particular to the finite alphabet and attribute types and infinite
data domain of Decker and Thoma, §2. -/
def Satisfiable (Value : Type*) (φ : Formula Letter Attr) : Prop :=
  ∃ (n : ℕ) (w : Fin (n + 1) → Letter × (Attr → Value)), Satisfies w φ

/-- **An explicit word witnesses satisfiability.** A model of a formula gives satisfiability
over the data values of that word. -/
theorem satisfiable_of_satisfies {n : ℕ} {w : Fin (n + 1) → Letter × (Attr → Value)}
    {φ : Formula Letter Attr} (h : Satisfies w φ) : Satisfiable Value φ :=
  ⟨n, w, h⟩

/-- **Tree-quasi-ordering.** A preorder is tree-quasi-ordered if, for each attribute $z$, any two
attributes in the principal downset of $z$ are comparable (Decker and Thoma, §2, “Undecidability”).
No antisymmetry or global root is required. -/
def IsTreeQuasiOrder (Attr : Type*) [Preorder Attr] : Prop :=
  ∀ z : Attr, ∀ x y : Set.Iic z, x ≤ y ∨ y ≤ x

/-- **The forbidden fork.** A preorder is tree-quasi-ordered exactly when no two incomparable
attributes lie below a common attribute. -/
theorem isTreeQuasiOrder_iff_no_fork : IsTreeQuasiOrder Attr ↔
    ¬ ∃ x y z : Attr, x ≤ z ∧ y ≤ z ∧ ¬ x ≤ y ∧ ¬ y ≤ x := by
  classical
  constructor
  · intro h ⟨x, y, z, hx, hy, hxy, hyx⟩
    exact (h z ⟨x, hx⟩ ⟨y, hy⟩).elim hxy hyx
  · intro h z x y
    by_cases hxy : x ≤ y
    · exact Or.inl hxy
    by_cases hyx : y ≤ x
    · exact Or.inr hyx
    exact (h ⟨x, y, z, x.property, y.property, hxy, hyx⟩).elim

end Cslib.LTL.Freeze
