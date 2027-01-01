/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionDefs
public import CSLibExt.Complexity.NPComplete.EyeWitlessDefs
public import CSLibExt.Complexity.NPComplete.NorinoriDefs
public import CSLibExt.Complexity.NPComplete.Norinori.Tile
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# Norinori in natural coordinates

We use pairs of natural numbers both when writing the output of the reduction and when
addressing the input of the verifier. The equivalence below retains the bounds on every
quantifier. A room can be certified connected by making all but at most one of its cells
point to a neighbour of smaller rank in the room.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Norinori.Board

open Tile SimpleGraph
open BkVPGRecognition (GridAdj)
open EyeWitless renaming eye → label

abbrev Cell := ℕ × ℕ
abbrev Index (i : NorinoriInstance) := Fin (rows i) × Fin (cols i)

def On (i : NorinoriInstance) (p : Cell) := p.1 < rows i ∧ p.2 < cols i

structure Solution (i : NorinoriInstance) (B : Cell → Prop) : Prop where
  mate : ∀ p, On i p → B p → ∃! q, On i q ∧ GridAdj p q ∧ B q
  pair : ∀ p, On i p → Two fun q => On i q ∧ label i q = label i p ∧ B q

variable {i : NorinoriInstance}

abbrev xy : Index i ↪ Cell := Fin.valEmbedding.prodMap Fin.valEmbedding

theorem index {p : Cell} (hp : On i p) : ∃ x : Index i, xy x = p :=
  ⟨(⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩), rfl⟩

private theorem one {P : Index i → Prop} [DecidablePred P] {Q : Cell → Prop}
    (e : ∀ x, P x ↔ Q (xy x)) :
    (Finset.univ.filter P).card = 1 ↔ ∃! q, On i q ∧ Q q := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨x, hx⟩
    have eq (y : Index i) : Q (xy y) ↔ y = x := by
      rw [← e, ← Finset.mem_singleton, ← hx]; simp
    refine ⟨xy x, ⟨⟨x.1.isLt, x.2.isLt⟩, (eq x).mpr rfl⟩, ?_⟩
    rintro q ⟨hon, hq⟩
    obtain ⟨y, rfl⟩ := index hon
    exact congrArg xy ((eq y).mp hq)
  · rintro ⟨q, ⟨hon, hq⟩, hu⟩
    obtain ⟨x, rfl⟩ := index hon
    refine ⟨x, Finset.ext fun y => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Finset.mem_singleton]
    exact ⟨fun hy => xy.injective (hu _ ⟨⟨y.1.isLt, y.2.isLt⟩, hy⟩), fun hy => hy.symm ▸ hq⟩

private theorem two {P : Index i → Prop} [DecidablePred P] {Q : Cell → Prop}
    (e : ∀ x, P x ↔ Q (xy x)) :
    (Finset.univ.filter P).card = 2 ↔ Two fun q => On i q ∧ Q q := by
  rw [Finset.card_eq_two]
  constructor
  · rintro ⟨x, y, ne, he⟩
    have eq (z : Index i) : Q (xy z) ↔ z = x ∨ z = y := by
      simpa [e] using (show z ∈ Finset.univ.filter P ↔ z ∈ ({x, y} : Finset (Index i)) by rw [he])
    refine ⟨xy x, xy y, xy.injective.ne ne, ⟨⟨x.1.isLt, x.2.isLt⟩, (eq x).mpr (.inl rfl)⟩,
      ⟨⟨y.1.isLt, y.2.isLt⟩, (eq y).mpr (.inr rfl)⟩, ?_⟩
    rintro q ⟨hon, hq⟩
    obtain ⟨z, rfl⟩ := index hon
    exact ((eq z).mp hq).imp (congrArg xy) (congrArg xy)
  · rintro ⟨p, q, ne, ⟨hp, bp⟩, ⟨hq, bq⟩, all⟩
    obtain ⟨x, rfl⟩ := index hp
    obtain ⟨y, rfl⟩ := index hq
    refine ⟨x, y, fun h => ne (congrArg xy h), Finset.ext fun z => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hz => (all _ ⟨⟨z.1.isLt, z.2.isLt⟩, hz⟩).imp
      (fun e => xy.injective e) (fun e => xy.injective e), ?_⟩
    rintro (rfl | rfl) <;> assumption

theorem feasible_iff : NorinoriFeasible i ↔ ∃ B, Solution i B := by
  classical
  have side (x y : Index i) : (Grid i).Adj x y ↔ GridAdj (xy x) (xy y) := by
    simp only [Grid, boxProd_adj, pathGraph_adj, Fin.ext_iff]
    exact or_comm.trans (or_congr and_comm and_comm)
  have test (b : ℕ → ℕ → Bool) :
      ((∀ x : Index i, b x.1 x.2 = true →
        (Finset.univ.filter fun y => (Grid i).Adj x y ∧ b y.1 y.2 = true).card = 1) ∧
        ∀ x : Index i,
          (Finset.univ.filter fun y => region i y = region i x ∧ b y.1 y.2 = true).card = 2) ↔
        Solution i (fun p => b p.1 p.2 = true) := by
    constructor
    · rintro ⟨hm, hr⟩
      constructor
      · intro p hp bp
        obtain ⟨x, rfl⟩ := index hp
        exact (one (fun y => and_congr_left' (side x y))).mp (hm _ bp)
      · intro p hp
        obtain ⟨x, rfl⟩ := index hp
        exact (two (fun _ => Iff.rfl)).mp (hr x)
    · intro h
      have onBoard (x : Index i) : On i (xy x) := ⟨x.1.isLt, x.2.isLt⟩
      exact ⟨fun x bx => (one fun y => and_congr_left' (side x y)).mpr
        (h.mate _ (onBoard x) bx), fun x => (two fun _ => Iff.rfl).mpr (h.pair _ (onBoard x))⟩
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨_, (test b).mp hb⟩
  · rintro ⟨B, h⟩
    refine ⟨fun x y => decide (B (x, y)), (test (fun x y => decide (B (x, y)))).mpr ?_⟩
    simpa using h

abbrev Room (i : NorinoriInstance) (k : ℕ) := {x : Index i // region i x = k}

abbrev graph (i : NorinoriInstance) (k : ℕ) := (Grid i).induce {x | region i x = k}

def Lower (i : NorinoriInstance) (d : Cell → ℕ) (p : Cell) :=
  ∃ q, On i q ∧ GridAdj p q ∧ label i q = label i p ∧ d q < d p

def Ranked (i : NorinoriInstance) (d : Cell → ℕ) :=
  ∀ p, On i p → ∀ q, On i q → label i p = label i q → p = q ∨ Lower i d p ∨ Lower i d q

private theorem step {d : Cell → ℕ} {k : ℕ} (x : Room i k) (h : Lower i d (xy x.val)) :
    ∃ y : Room i k, (graph i k).Adj x y ∧ d (xy y.val) < d (xy x.val) := by
  obtain ⟨q, hq, he, hl, hd⟩ := h
  obtain ⟨y, rfl⟩ := index hq
  refine ⟨⟨y, hl.trans x.property⟩, ?_, hd⟩
  change (Grid i).Adj x.val y
  simp only [Grid, boxProd_adj, pathGraph_adj, Fin.ext_iff]
  exact (or_comm.trans (or_congr and_comm and_comm)).mpr he

theorem ranked_connected {d : Cell → ℕ} (h : Ranked i d) (k : ℕ) (x y : Room i k) :
    (graph i k).Reachable x y := by
  rcases h (xy x.val) ⟨x.val.1.isLt, x.val.2.isLt⟩ (xy y.val) ⟨y.val.1.isLt, y.val.2.isLt⟩
    (x.property.trans y.property.symm) with he | hx | hy
  · exact (Subtype.ext (xy.injective he) : x = y) ▸ Reachable.refl _
  · obtain ⟨z, he, hd⟩ := step x hx
    exact he.reachable.trans (ranked_connected h k z y)
  · obtain ⟨z, he, hd⟩ := step y hy
    exact (ranked_connected h k x z).trans he.symm.reachable
termination_by d (xy x.val) + d (xy y.val)

theorem exists_ranks (hw : WellFormed i) :
    ∃ d : Cell → ℕ, Ranked i d ∧ ∀ p, d p ≤ rows i * cols i := by
  classical
  have rooms (k : ℕ) : ∃ f : Cell → ℕ, (∀ p, f p ≤ rows i * cols i) ∧
      ∀ x y : Room i k, x = y ∨ Lower i f (xy x.val) ∨ Lower i f (xy y.val) := by
    by_cases hr : Nonempty (Room i k)
    · let c : (graph i k).Connected := ⟨hw.2.2.2 k⟩
      let root := Classical.choice hr
      let f (p : Cell) := if h : ∃ x : Room i k, xy x.val = p then
        (graph i k).dist root h.choose else 0
      have eq (x : Room i k) : f (xy x.val) = (graph i k).dist root x := by
        have hx : ∃ y : Room i k, xy y.val = xy x.val := ⟨x, rfl⟩
        dsimp only [f]
        rw [dite_eq_left hx, show hx.choose = x from
          Subtype.ext (xy.injective hx.choose_spec)]
      have low (x : Room i k) (hne : x ≠ root) : Lower i f (xy x.val) := by
        obtain ⟨z, hz, he⟩ := exists_parent c hne
        change (Grid i).Adj x.val z.val at hz
        simp only [Grid, boxProd_adj, pathGraph_adj, Fin.ext_iff] at hz
        exact ⟨xy z.val, ⟨z.val.1.isLt, z.val.2.isLt⟩,
          (or_comm.trans (or_congr and_comm and_comm)).mp hz, z.property.trans x.property.symm,
          by rw [eq, eq, ← he]; exact Nat.lt_succ_self _⟩
      refine ⟨f, ?_, ?_⟩
      · intro p
        by_cases hp : ∃ x : Room i k, xy x.val = p
        · obtain ⟨x, rfl⟩ := hp
          obtain ⟨w, hpath, len⟩ := c.exists_path_of_dist root x
          have hle := Fintype.card_le_of_injective (Subtype.val : Room i k → Index i)
            Subtype.val_injective
          rw [eq, ← len]
          simp only [Index, Fintype.card_prod, Fintype.card_fin] at hle
          exact hpath.length_lt.le.trans hle
        · simp only [f, dite_eq_right hp, Nat.zero_le]
      · intro x y
        by_cases hx : x = root
        · by_cases hy : y = root
          · exact .inl (hx.trans hy.symm)
          · exact .inr (.inr (low y hy))
        · exact .inr (.inl (low x hx))
    · exact ⟨fun _ => 0, fun _ => Nat.zero_le _, fun x => (hr ⟨x⟩).elim⟩
  choose f hbound hf using rooms
  let d (p : Cell) := f (label i p) p
  have lower {k : ℕ} {p : Cell} (h : label i p = k) (hl : Lower i (f k) p) : Lower i d p := by
    obtain ⟨q, hq, e, l, lt⟩ := hl
    exact ⟨q, hq, e, l, by simpa only [d, l, h]⟩
  refine ⟨d, ?_, fun p => hbound _ p⟩
  intro p hp q hq e
  obtain ⟨x, rfl⟩ := index hp
  obtain ⟨y, rfl⟩ := index hq
  rcases hf (label i (xy x)) ⟨x, rfl⟩ ⟨y, e.symm⟩ with he | hx | hy
  · exact .inl (congrArg (fun z : Room i _ => xy z.val) he)
  · exact .inr (.inl (lower rfl hx))
  · exact .inr (.inr (lower e.symm hy))

end MetaMathlibExt.Complexity.NPComplete.Norinori.Board
