/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.CyclicProducts.Internal.Dots
public import CSLibExt.Complexity.Algebraic.CyclicProducts.Internal.Charges
import Mathlib.Tactic.Linarith

/-!
# Feeding the outputs back to the inputs

There is one external row and a finite list of internal profiles. The balance
equality matches each outgoing card to an internal profile. A nonterminal profile
gets words from the next step; a terminal one receives an inner-product index.
-/

set_option autoImplicit false

@[expose] public section

namespace Cslib.Complexity.Algebraic.CyclicProducts.Internal

open Finset

noncomputable section

/-- A network consists of a first row and a list of further rows that together form a verified
table. -/
structure Network where
  start : Row
  rest : List Row
  good : Verified (start :: rest)

namespace Network

variable (D : Network)

/-- An index selects a row after the first. -/
abbrev Index := Fin D.rest.length
/-- Retrieve the indexed row from the remaining list. -/
abbrev atRow := D.rest.get
/-- An index is internal if its row has a nonterminal source. -/
abbrev inside (i : D.Index) := (D.atRow i).source.terminal = false
/-- These indices select the nonterminal rows after the first. -/
abbrev InternalRow := {i : D.Index // D.inside i}
/-- These indices select the terminal rows after the first. -/
abbrev Leaf := {i : D.Index // ¬D.inside i}
/-- An active index selects the first row or an internal row. -/
abbrev Active := Option D.InternalRow

/-- Read the first row at `none` and the specified internal row at `some`. -/
def row : D.Active → Row
  | none => D.start
  | some i => D.atRow i.val

/-- Read the row at a leaf index. -/
abbrev leaf (i : D.Leaf) := D.atRow i.val
/-- A port specifies an active row and a card in that row. -/
abbrev Port := Σ i : D.Active, (D.row i).Atom
/-- The next profile is the child of the port's card. -/
abbrev next (j : D.Port) := ((D.row j.1).entry j.2).child
/-- Read the source profile of the indexed row. -/
abbrev source (i : D.Index) := (D.atRow i).source

/-- The first source has level three, zero weights, `freeSlots` positions and empty histograms. -/
theorem initial : D.start.source = ⟨3, ⟨0, 0, 0⟩, freeSlots, [], []⟩ :=
  Option.some.inj D.good.root

/-- Every indexed row belongs to the full table. -/
theorem member (i : D.Index) : D.atRow i ∈ D.start :: D.rest :=
  List.mem_cons_of_mem _ (List.get_mem _ i)

/-- Every active row of a network is admissible. -/
theorem active (i : D.Active) : (D.row i).Admissible := by
  cases i with
  | none =>
    apply Row.admissible_of_mem D.good List.mem_cons_self
    rw [D.initial]
    rfl
  | some i => exact Row.admissible_of_mem D.good (D.member i.val) i.property

/-- Every leaf of a network is a terminal row. -/
theorem terminal (i : D.Leaf) : (D.leaf i).Terminal := by
  refine ⟨Row.legal D.good (D.member i.val), ?_⟩
  have h := i.property
  exact Bool.eq_true_of_not_eq_false h

private theorem aggregate {R : Type} [AddCommMonoid R] (f : Row → R) :
    (∑ g : D.Active, f (D.row g)) + (∑ i : D.Leaf, f (D.leaf i)) =
      ((D.start :: D.rest).map f).sum := by
  rw [Fintype.sum_option, add_assoc, List.map_cons, List.sum_cons, ← Fin.sum_univ_fun_getElem]
  exact congrArg (f D.start + ·) (Fintype.sum_subtype_add_sum_subtype D.inside
    (fun i => f (D.atRow i)))

/-- For an additive commutative monoid, summing over active rows gives the full table sum when
the summand vanishes on terminal rows. -/
theorem sum_active {R : Type} [AddCommMonoid R] (f : Row → R)
    (h : ∀ r : Row, r.Terminal → f r = 0) :
    ∑ g : D.Active, f (D.row g) = ((D.start :: D.rest).map f).sum := by
  rw [← D.aggregate, sum_eq_zero (s := (univ : Finset D.Leaf)) (fun i _ => h _ (D.terminal i)),
    add_zero]

/-- For an additive commutative monoid, summing over leaves gives the full table sum when the
summand vanishes on admissible rows. -/
theorem sum_leaf {R : Type} [AddCommMonoid R] (f : Row → R)
    (h : ∀ r : Row, r.Admissible → f r = 0) :
    ∑ i : D.Leaf, f (D.leaf i) = ((D.start :: D.rest).map f).sum := by
  rw [← D.aggregate, sum_eq_zero (s := (univ : Finset D.Active)) (fun i _ => h _ (D.active i)),
    zero_add]

private theorem routing_sum (f : Profile → ℕ) : ∑ j : D.Port, f (D.next j) =
    ∑ i : D.Index, f (D.source i) := by
  let W (r : Row) := (r.cards.map (fun e => f e.child)).sum
  have hf : ∀ rs : List Row, (rs.map W).sum =
      ((rs.flatMap fun r => r.cards.map Card.child).map f).sum := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih => simp only [List.map_cons, List.sum_cons, List.flatMap_cons,
        List.map_append, List.sum_append, List.map_map, W, Function.comp_def] at *; rw [ih]
  have hl (r : Row) (h : r.Terminal) : W r = 0 := by
    have nil := List.isEmpty_iff.mp h.spec.1
    simp [W, nil]
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ i, W (D.row i) :=
      sum_congr rfl fun i _ => Fin.sum_univ_fun_getElem _ (fun e : Card => f e.child)
    _ = _ := by
      rw [D.sum_active W hl, hf, D.good.balanced]
      simpa only [List.drop_succ_cons, List.drop_zero, List.map_map, Function.comp_def,
        source, atRow, List.get_eq_getElem]
        using (Fin.sum_univ_fun_getElem D.rest (fun r => f r.source)).symm

/-- For each profile, match ports producing it bijectively with indices having it as source. -/
def fiber (p : Profile) : {j : D.Port // D.next j = p} ≃ {i : D.Index // D.source i = p} :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype, Fintype.card_subtype, card_eq_sum_ones, card_eq_sum_ones, sum_filter,
      sum_filter]
    exact D.routing_sum fun q => if q = p then 1 else 0)

/-- Combine the profile bijections into a bijection from ports to row indices. -/
def route : D.Port ≃ D.Index := Equiv.ofFiberEquiv D.fiber

/-- The row assigned to a port has the port's child profile as its source. -/
theorem routed (j : D.Port) : D.source (D.route j) = D.next j := Equiv.ofFiberEquiv_map D.fiber j

/-- No indexed row after the first has a root source. -/
theorem lower (i : D.Index) : (D.source i).root = false := by
  obtain ⟨j, rfl⟩ := D.route.surjective i
  rw [D.routed]
  have e := (D.active j.1).child_level
  unfold next Profile.root
  rw [((D.active j.1).card j.2).2.1, beq_eq_false_iff_ne]
  omega

/-- Each active row has aligned child histograms. -/
theorem aligned (g : D.Active) : (D.row g).Aligned := by
  intro j b
  have hc := (D.active g).card j
  rw [← hc.2.1]
  let k : D.Port := ⟨g, j⟩
  have good := (Row.shape_spec (Row.legal D.good (D.member (D.route k)))).2.2.2
  have ht : (D.atRow (D.route k)).checkHist b = true := by
    cases b
    · exact good.1
    · exact good.2
  unfold Row.checkHist at ht
  have h := D.lower (D.route k)
  simp only [h, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at ht
  have len : ((D.source (D.route k)).hist b).length =
      classes (D.source (D.route k)).level ((D.source (D.route k)).weight.label b) := ht.1.1
  rw [D.routed] at len
  exact len

/-- A deck chooses a hand for every active row. -/
abbrev Deck (n : ℕ) := ∀ g : D.Active, (D.row g).Hand n
/-- A place specifies an active row and one of its slots. -/
abbrev Places (n : ℕ) := Σ g : D.Active, (D.row g).Slots n
/-- Values on a face supply an input for each active row. -/
abbrev Values (n : ℕ) (s : Axis) := ∀ g : D.Active, (D.row g).Input n s
/-- A supply assigns an inventory on one face to every row after the first. -/
abbrev Supply (n : ℕ) (s : Axis) := ∀ i : D.Index, Inventory (D.source i) n s
/-- Stock assigns an inventory on one face to each internal row after the first. -/
abbrev Stock (n : ℕ) (s : Axis) := ∀ i : D.InternalRow, Inventory (D.source i.val) n s
/-- Fresh data form a grid for the first row. -/
abbrev Fresh (n : ℕ) := D.start.Grid n

variable {D} {n : ℕ} {s : Axis}

/-- Transport a face inventory along equality of profiles. -/
def restore {p q : Profile} (e : p = q) (a : Inventory p n s) : Inventory q n s :=
  e ▸ a

private theorem restore_meet {p q : Profile} (e : p = q)
    (x : Inventory p n .x) (y : Inventory p n .y)
    (z : Inventory p n .z) : Meet (restore e x) (restore e y) (restore e z) ↔ Meet x y z := by
  subst q; rfl

/-- Route the supplied inventories to their corresponding ports. -/
def wire (v : D.Supply n s) : D.Values n s :=
  fun g j => restore (D.routed ⟨g, j⟩) (v (D.route ⟨g, j⟩))

private theorem wire_meet (x : D.Supply n .x) (y : D.Supply n .y) (z : D.Supply n .z) :
    (∀ g i, Meet (wire x g i) (wire y g i) (wire z g i)) ↔ ∀ i, Meet (x i) (y i) (z i) := by
  simp only [wire, restore_meet]
  constructor
  · intro h i
    obtain ⟨⟨g, j⟩, rfl⟩ := D.route.surjective i
    exact h g j
  · exact fun h _ _ => h _

/-- Spread the input of the selected active row according to its hand in the deck. -/
def paint (a : D.Deck n) (v : D.Values n s) (g : D.Active) : (D.row g).Grid n :=
  (D.active g).spread (a g) (v g)

/-- Save the painted internal rows as certified stock in source order. -/
def save (a : D.Deck n) (v : D.Values n s) : D.Stock n s :=
  fun i => ⟨paint a v (some i) ∘ (D.active (some i)).order n,
    (D.active (some i)).certifies (D.lower i.val) (D.aligned _) s (v _) (a _)⟩

/-- Three stocks meet when their inventories meet at every internal row. -/
def stockMeet (x : D.Stock n .x) (y : D.Stock n .y) (z : D.Stock n .z) : Prop :=
  ∀ i, Meet (x i) (y i) (z i)

/-- Three fresh grids meet when their blocks link at level two in every slot. -/
def freshMeet (x y z : D.Fresh n) : Prop := ∀ j, link 2 (x j) (y j) (z j)

/-- Three decks and their inputs match when the painted blocks link at every active row and slot. -/
def matched (a b c : D.Deck n) (x : D.Values n .x) (y : D.Values n .y) (z : D.Values n .z) :=
  ∀ g j, link (D.row g).source.level (paint a x g j) (paint b y g j) (paint c z g j)

/-- Matching is equivalent to meeting both on the fresh grids and on the saved stocks. -/
theorem matched_iff (a b c : D.Deck n) (x : D.Values n .x) (y : D.Values n .y)
    (z : D.Values n .z) : matched a b c x y z ↔
      freshMeet (paint a x none) (paint b y none) (paint c z none) ∧
      stockMeet (save a x) (save b y) (save c z) := by
  have lev : (D.row none).source.level = 3 := by rw [row, D.initial]
  constructor
  · intro h
    have h0 := h none
    rw [lev] at h0
    exact ⟨h0, fun i j => h (some i) _⟩
  · rintro ⟨f, s⟩ ( _ | i) j
    · rw [lev]; exact f j
    · obtain ⟨k, rfl⟩ := ((D.active (some i)).order n).surjective j
      exact s i k

/-- With one common deck, the wired inputs match exactly when the supplies meet at every index. -/
theorem matched_self (a : D.Deck n) (x : D.Supply n .x) (y : D.Supply n .y)
    (z : D.Supply n .z) : matched a a a (wire x) (wire y) (wire z) ↔
      ∀ i, Meet (x i) (y i) (z i) := by
  rw [← wire_meet]
  exact forall_congr' fun g => (D.active g).spread_link _ _ _ _

end Network
end
end Cslib.Complexity.Algebraic.CyclicProducts.Internal
