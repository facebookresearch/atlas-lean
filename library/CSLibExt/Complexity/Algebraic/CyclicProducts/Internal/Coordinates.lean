/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.CyclicProducts.Internal.Network
import Mathlib.Tactic.Linarith

/-!
# Grouping terminal coordinates into a rectangular product

The first zero-weight face of each terminal row, in x, y, z order, determines
which matrix dimension gets its inner-product coordinate.
-/

set_option autoImplicit false

@[expose] public section

namespace Cslib.Complexity.Algebraic.CyclicProducts.Internal.Network

open Finset

noncomputable section

variable (D : Network)

/-- The owner of a leaf is its first zero-weight face in x, y, z order. -/
def owner (i : D.Leaf) :=
  let w := (D.leaf i).source.weight
  if w.x = 0 then Axis.x else if w.y = 0 then .y else .z

/-- A dimension chooses one packet for each leaf owned by the specified face. -/
abbrev Dimension (n : ℕ) (s : Axis) := (i : {i : D.Leaf // D.owner i = s}) → (D.leaf i.val).Packet n

/-- The first dimension counts choices of packets for y-owned leaves. -/
abbrev A (n : ℕ) := Fintype.card (D.Dimension n .y)
/-- The second dimension counts choices of packets for z-owned leaves. -/
abbrev B (n : ℕ) := Fintype.card (D.Dimension n .z)
/-- The third dimension counts choices of packets for x-owned leaves. -/
abbrev C (n : ℕ) := Fintype.card (D.Dimension n .x)

/-- An output assigns a packet to each leaf. -/
abbrev Outputs (n : ℕ) := (i : D.Leaf) → (D.leaf i).Packet n

/-- The packet count of every leaf is positive for every repetition count. -/
theorem packet_pos (n : ℕ) (i : D.Leaf) : 0 < Fintype.card ((D.leaf i).Packet n) := by
  let r := D.leaf i
  have t := D.terminal i
  have e : Fintype.card (r.Packet n) = (deals r.freq n).card *
      ∏ j, Fintype.card (r.Alphabet j) ^ (r.freq j * n) := marked_count r.freq n r.Alphabet
  rw [e]
  exact Nat.mul_pos (card_pos.mpr ⟨_, (idDeal r.freq n).property⟩)
    (prod_pos fun j _ => pow_pos (t.size j) _)

private theorem positive (n : ℕ) (s : Axis) : 0 < Fintype.card (D.Dimension n s) := by
  rw [Fintype.card_pi]
  exact prod_pos fun i _ => D.packet_pos n i.val

/-- The product of the three dimensions is positive for every repetition count. -/
theorem volume_pos (n : ℕ) : 0 < D.A n * D.B n * D.C n :=
  Nat.mul_pos (Nat.mul_pos (D.positive n .y) (D.positive n .z)) (D.positive n .x)

/-- Decode a dimension index and read the packet at a leaf owned by that face. -/
def unpack {n : ℕ} {s : Axis} (i : D.Leaf) (h : D.owner i = s)
    (x : Fin (Fintype.card (D.Dimension n s))) : (D.leaf i).Packet n :=
  (Fintype.equivFin (D.Dimension n s)).symm x ⟨i, h⟩

private theorem all_eq {n : ℕ} {s : Axis} (a b : Fin (Fintype.card (D.Dimension n s))) :
    (∀ i, ∀ h : D.owner i = s, D.unpack i h a = D.unpack i h b) ↔ a = b := by
  constructor
  · intro h
    exact (Fintype.equivFin (D.Dimension n s)).symm.injective (funext fun i => h i.val i.property)
  · rintro rfl; exact fun _ _ => rfl

/-- Choose one packet of the specified leaf. -/
def sample {n : ℕ} (i : D.Leaf) : (D.leaf i).Packet n :=
  Classical.choice (Fintype.card_pos_iff.mp (D.packet_pos n i))

/-- Use the two x-face coordinates for y- and z-owned leaves, sampling the rest. -/
def forX {n : ℕ} (x : Fin (D.A n) × Fin (D.B n)) : D.Outputs n := fun i =>
  if h : D.owner i = .y then D.unpack i h x.1
  else if j : D.owner i = .z then D.unpack i j x.2 else D.sample i

/-- Use the two y-face coordinates for z- and x-owned leaves, sampling the rest. -/
def forY {n : ℕ} (x : Fin (D.B n) × Fin (D.C n)) : D.Outputs n := fun i =>
  if h : D.owner i = .z then D.unpack i h x.1
  else if j : D.owner i = .x then D.unpack i j x.2 else D.sample i

/-- Use the two z-face coordinates for x- and y-owned leaves, sampling the rest. -/
def forZ {n : ℕ} (x : Fin (D.C n) × Fin (D.A n)) : D.Outputs n := fun i =>
  if h : D.owner i = .x then D.unpack i h x.1
  else if j : D.owner i = .y then D.unpack i j x.2 else D.sample i

variable {D} {n : ℕ} {s : Axis}

/-- Combine internal stock with the inventories emitted by leaf packets to form a supply. -/
def gather (v : D.Stock n s) (w : D.Outputs n) : D.Supply n s := fun i =>
  if h : D.inside i then v ⟨i, h⟩ else (D.terminal ⟨i, h⟩).send s (w ⟨i, h⟩)

/-- At every leaf the two outputs other than its owner's must agree. -/
def AcceptOutputs (x y z : D.Outputs n) : Prop := ∀ i,
  (D.owner i = .x → y i = z i) ∧ (D.owner i = .y → z i = x i) ∧ (D.owner i = .z → x i = y i)

/-- Gathered supplies meet at all indices exactly when the stocks meet and the outputs agree as
required by `AcceptOutputs`. -/
theorem gather_meet (u : D.Stock n .x) (v : D.Stock n .y) (w : D.Stock n .z)
    (x y z : D.Outputs n) :
    (∀ i, Meet (gather u x i) (gather v y i) (gather w z i)) ↔
      D.stockMeet u v w ∧ AcceptOutputs x y z := by
  have iff (i : D.Leaf) : Meet ((D.terminal i).send .x (x i)) ((D.terminal i).send .y (y i))
      ((D.terminal i).send .z (z i)) ↔
      (D.owner i = .x → y i = z i) ∧ (D.owner i = .y → z i = x i) ∧
      (D.owner i = .z → x i = y i) := by
    rw [(D.terminal i).encodes]
    unfold owner
    dsimp only
    split_ifs <;> simp
  constructor
  · intro h
    constructor
    · intro i
      have hv := h i.val
      simpa only [gather, dite_eq_left i.property] using hv
    · intro i
      apply (iff i).mp
      simpa only [gather, dite_eq_right i.property] using h i.val
  · rintro ⟨hs, ho⟩ i
    by_cases h : D.inside i
    · simpa only [gather, dite_eq_left h] using hs ⟨i, h⟩
    · simpa only [gather, dite_eq_right h] using (iff ⟨i, h⟩).mpr (ho ⟨i, h⟩)

/-- The three decoded outputs are accepted exactly when each second coordinate equals the next
first coordinate cyclically. -/
theorem coordinate_eq (x : Fin (D.A n) × Fin (D.B n)) (y : Fin (D.B n) × Fin (D.C n))
    (z : Fin (D.C n) × Fin (D.A n)) :
    AcceptOutputs (D.forX x) (D.forY y) (D.forZ z) ↔
      x.2 = y.1 ∧ y.2 = z.1 ∧ z.2 = x.1 := by
  have hx (i : D.Leaf) (e : D.owner i = .x) : D.forY y i = D.forZ z i ↔
      D.unpack i e y.2 = D.unpack i e z.1 := by
    have n : D.owner i ≠ .z := by rw [e]; decide
    simp only [forY, forZ, dite_eq_right n, dite_eq_left e]
  have hy (i : D.Leaf) (e : D.owner i = .y) : D.forZ z i = D.forX x i ↔
      D.unpack i e z.2 = D.unpack i e x.1 := by
    have n : D.owner i ≠ .x := by rw [e]; decide
    simp only [forZ, forX, dite_eq_right n, dite_eq_left e]
  have hz (i : D.Leaf) (e : D.owner i = .z) : D.forX x i = D.forY y i ↔
      D.unpack i e x.2 = D.unpack i e y.1 := by
    have n : D.owner i ≠ .y := by rw [e]; decide
    simp only [forX, forY, dite_eq_right n, dite_eq_left e]
  rw [← D.all_eq (n := n) (s := .z) x.2 y.1, ← D.all_eq (n := n) (s := .x) y.2 z.1,
    ← D.all_eq (n := n) (s := .y) z.2 x.1]
  constructor
  · intro h
    exact ⟨fun i e => (hz i e).mp ((h i).2.2 e), fun i e => (hx i e).mp ((h i).1 e),
      fun i e => (hy i e).mp ((h i).2.1 e)⟩
  · rintro ⟨a, b, c⟩ i
    exact ⟨fun e => (hx i e).mpr (b i e), fun e => (hy i e).mpr (c i e),
      fun e => (hz i e).mpr (a i e)⟩

private def Available (p : Profile) (n : ℕ) := ∃ (x : Inventory p n .x) (y : Inventory p n .y)
    (z : Inventory p n .z), Meet x y z

/-- Every network and repetition count admit three stocks that meet. -/
theorem stock_seed (D : Network) (n : ℕ) :
    ∃ (x : D.Stock n .x) (y : D.Stock n .y) (z : D.Stock n .z), stockMeet x y z := by
  have ok (k : ℕ) (i : D.Index) (hk : (D.source i).level ≤ k) : Available (D.source i) n := by
    induction k using Nat.strong_induction_on generalizing i
    rename_i k ih
    by_cases t : D.inside i
    · let g : D.Active := some ⟨i, t⟩
      have h := D.active g
      have h0 : 0 < (D.source i).level := h.spec.1
      have inner (a : (D.row g).Atom) : Available ((D.row g).entry a).child n := by
        let j := (⟨g, a⟩ : D.Port)
        change Available (D.next j) n
        rw [← D.routed j]
        apply ih (k - 1) (by omega)
        rw [D.routed]
        change ((D.row g).entry a).child.level ≤ _
        rw [(h.card a).2.1]
        exact Nat.sub_le_sub_right hk 1
      unfold Available at inner
      choose x y z H using inner
      let d := idDeal (D.row g).copies n
      refine ⟨⟨_, h.certifies (D.lower i) (D.aligned g) _ x d⟩,
        ⟨_, h.certifies (D.lower i) (D.aligned g) _ y d⟩,
        ⟨_, h.certifies (D.lower i) (D.aligned g) _ z d⟩, fun j => ?_⟩
      exact (h.spread_link d x y z).mpr H (h.order n j)
    · let j : D.Leaf := ⟨i, t⟩
      let w := D.sample (n := n) j
      have h := D.terminal j
      refine ⟨h.send .x w, h.send .y w, h.send .z w, (h.encodes w w w).mpr ?_⟩
      simp
  have all (i : D.InternalRow) := ok _ i.val le_rfl
  unfold Available at all
  choose x y z h using all
  exact ⟨x, y, z, h⟩

end
end Cslib.Complexity.Algebraic.CyclicProducts.Internal.Network
