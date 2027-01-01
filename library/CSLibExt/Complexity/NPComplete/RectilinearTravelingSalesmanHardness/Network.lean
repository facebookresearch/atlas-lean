/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Board
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestCyclicOrder

/-!
# Exact-one networks on the grid

A gate reads its neighbors in the directions of its occupied sides. Its local
predicate is that exactly one neighbor carries true. Connectivity of the signal
cells is expressed by testing predicates that are constant across each gate.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

open Equiv Equiv.Perm BitstringEncoding Cslib.Complexity.PermutationConsensus.ClosestSearch

@[expose] public section

/-- Neighboring grid location addressed by a tile arm. -/
def Tile.read (t : Tile) (i : t.shape.Arm) : Cell :=
  t.cell + step (t.shape.face t.rot i)

/-- Exactly one of the signals read by the gate is true. -/
def Tile.accepts (t : Tile) (v : Cell → Bool) : Prop := ∃! i, v (t.read i) = true

/-- A predicate has equal truth values on the signals read at a gate. -/
def Tile.constant (t : Tile) (v : Cell → Prop) : Prop :=
  ∀ i j, v (t.read i) ↔ v (t.read j)

/-- Connectivity and the bound on nonbinary gates for an indexed family.
Connectivity compares every pair of signals read by the gates. -/
structure Linked {X : Type*} (t : X → Tile) : Prop where
  /-- Every predicate constant across each gate is constant across all their inputs. -/
  connected : ∀ v, (∀ i, (t i).constant v) →
    ∀ i j a b, v ((t i).read a) ↔ v ((t j).read b)
  /-- Gates of arity other than two can share an input only at the same arm. -/
  isolated : ∀ i j a b, (t i).shape.arity ≠ 2 → (t j).shape.arity ≠ 2 →
    (t i).read a = (t j).read b → (⟨i, a⟩ : Ports t) = ⟨j, b⟩

end

namespace Panels

variable {X A : Type*} (p : Panels X A)

private theorem cell_label (i : X) (a : (p.tile i).shape.Arm) :
    p.cell (p.label ⟨i, a⟩) = (p.tile i).cell := by simp [cell]

/-- In a panel with finitely many arms, two labels belong to the same orbit
exactly when they belong to the same tile. This uses `finRotate_isCycleOn_univ`
on that tile's arms. -/
public theorem orbit [Finite A] (i j : A) : p.order.SameCycle i j ↔ p.cell i = p.cell j := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Perm.mul_apply, order_cell, ih]
  · obtain ⟨⟨x, a⟩, rfl⟩ := p.label.surjective i
    obtain ⟨⟨y, b⟩, rfl⟩ := p.label.surjective j
    rw [cell_label, cell_label]
    intro h
    obtain rfl := p.unique h
    obtain ⟨n, rfl⟩ := ((finRotate_isCycleOn_univ _).2 (Set.mem_univ a)
      (Set.mem_univ b)).exists_nat_pow_eq
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast]
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Perm.mul_apply, ih, order_label, pow_succ', Perm.mul_apply]

private theorem short (i : A) :
    p.order (p.order i) = i ∨ p.order (p.order (p.order i)) = i := by
  obtain ⟨⟨x, a⟩, rfl⟩ := p.label.surjective i
  have aux (m : Shape) : ∀ j : m.Arm,
      finRotate _ (finRotate _ j) = j ∨ finRotate _ (finRotate _ (finRotate _ j)) = j := by
    cases m <;> decide
  simp only [order_label]
  exact (aux _ a).imp (fun e => by rw [e]) (fun e => by rw [e])

private theorem binary (x : X) (a : (p.tile x).shape.Arm) (h : (p.tile x).shape.arity = 2) :
    p.order (p.order (p.label ⟨x, a⟩)) = p.label ⟨x, a⟩ ∧
      p.order (p.label ⟨x, a⟩) ≠ p.label ⟨x, a⟩ := by
  have aux (m : Shape) : ∀ j : m.Arm, m.arity = 2 →
      finRotate _ (finRotate _ j) = j ∧ finRotate _ j ≠ j := by cases m <;> decide
  have ⟨he, hn⟩ := aux _ a h
  simp only [order_label, he]
  exact ⟨trivial, fun e => hn (eq_of_heq (Sigma.mk.inj (p.label.injective e)).2)⟩

end Panels

namespace Facing

variable {X Y A : Type*} [Finite A] {g : Panels X A} {s : Panels Y A}

omit [Finite A] in
private theorem signal (h : Facing g s) (i : X) (a : (g.tile i).shape.Arm) :
    s.cell (g.label ⟨i, a⟩) = (g.tile i).read a := by
  rw [(h.match_arm _).1]
  unfold Panels.cell Panels.dir
  rw [g.label.symm_apply_apply]
  rfl

private theorem constant_on {p : Panels X A} {v : A → Prop}
    (h : ∀ a, v (p.order a) ↔ v a) {i j : A} (he : p.cell i = p.cell j) : v i ↔ v j := by
  obtain ⟨n, rfl⟩ := ((p.orbit i j).mpr he).exists_nat_pow_eq
  clear he
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, h, ih]

private theorem connected (h : Facing g s) (hk : Linked g.tile)
    (r : Setoid A) (hg : ∀ i, r i (g.order i)) (hs : ∀ i, r i (s.order i)) (i j : A) :
    r i j := by
  let v (c : Cell) := ∃ k, s.cell k = c ∧ r i k
  have aux (x) : v (s.cell x) ↔ r i x := by
    refine ⟨?_, fun hr => ⟨x, rfl, hr⟩⟩
    rintro ⟨k, he, hr⟩
    exact (constant_on (v := r i) (fun a =>
      ⟨fun ha => r.trans ha (r.symm (hs a)), fun ha => r.trans ha (hs a)⟩) he).mp hr
  have hv (x) (a) : v ((g.tile x).read a) ↔ r i (g.label ⟨x, a⟩) := by
    rw [← signal h, aux]
  have all (x) : (g.tile x).constant v := by
    intro a b
    rw [hv, hv]
    exact constant_on (p := g) (v := r i) (fun z =>
      ⟨fun hz => r.trans hz (r.symm (hg z)), fun hz => r.trans hz (hg z)⟩)
      (by simp [Panels.cell])
  obtain ⟨⟨x, a⟩, hx⟩ := g.label.surjective i
  obtain ⟨⟨y, b⟩, hy⟩ := g.label.surjective j
  have he := hk.connected v all x y a b
  rw [hv, hv, hx, hy] at he
  exact he.mp (r.refl i)

private theorem unique_gate (h : Facing g s) (hk : Linked g.tile) (i j : A)
    (hs : s.order.SameCycle i j)
    (hi : ¬ (g.order (g.order i) = i ∧ g.order i ≠ i))
    (hj : ¬ (g.order (g.order j) = j ∧ g.order j ≠ j)) : i = j := by
  obtain ⟨⟨x, a⟩, rfl⟩ := g.label.surjective i
  obtain ⟨⟨y, b⟩, rfl⟩ := g.label.surjective j
  rw [s.orbit, h.signal, h.signal] at hs
  exact congrArg g.label (hk.isolated x y a b (hi ∘ g.binary x a) (hj ∘ g.binary y b) hs)

private theorem assignment (h : Facing g s) :
    (∃ b, Assignment g.order s.order b) ↔ ∃ v, ∀ i, (g.tile i).accepts v := by
  classical
  constructor
  · rintro ⟨b, hs, hg⟩
    let v (c : Cell) := decide (∃ i, s.cell i = c ∧ b i)
    have hv (i) (a) : v ((g.tile i).read a) = true ↔ b (g.label ⟨i, a⟩) := by
      rw [← signal h]
      simp only [v, decide_eq_true_eq]
      exact ⟨fun ⟨_, he, hb⟩ => (constant_on hs he).mp hb, fun hb => ⟨_, rfl, hb⟩⟩
    refine ⟨v, fun i => ?_⟩
    obtain ⟨j, ⟨hj, hb⟩, hu⟩ := hg (g.label ⟨i, 0⟩)
    obtain ⟨⟨k, a⟩, rfl⟩ := g.label.surjective j
    rw [g.orbit, Panels.cell_label, Panels.cell_label] at hj
    obtain rfl := g.unique hj
    refine ⟨a, (hv _ _).mpr hb, fun d hd => ?_⟩
    have he := hu (g.label ⟨_, d⟩) ⟨(g.orbit _ _).mpr (by simp [Panels.cell]), (hv _ _).mp hd⟩
    exact eq_of_heq (Sigma.mk.inj (g.label.injective he)).2
  · rintro ⟨v, hv⟩
    refine ⟨fun i => v (s.cell i) = true, fun i => by simp only [s.order_cell], fun i => ?_⟩
    obtain ⟨⟨x, a⟩, rfl⟩ := g.label.surjective i
    obtain ⟨b, hb, hu⟩ := hv x
    refine ⟨g.label ⟨x, b⟩, ⟨(g.orbit _ _).mpr (by simp [Panels.cell]), ?_⟩, ?_⟩
    · simpa only [h.signal] using hb
    · rintro j ⟨he, hj⟩
      obtain ⟨⟨y, d⟩, rfl⟩ := g.label.surjective j
      rw [g.orbit, Panels.cell_label, Panels.cell_label] at he
      obtain rfl := g.unique he
      rw [h.signal] at hj
      rw [hu d hj]

omit [Finite A] in
/-- For facing panels with a finite nonempty set of arms, suppose the gate
inputs are connected and no signal meets two nonbinary gate arms. A list
covering the placed points with the sum of the piece sizes as its length
encodes a yes-instance exactly when a Boolean labeling of the grid satisfies
every gate. This uses `Passage.tour_iff_assignment`. -/
public theorem accepts_iff [Fintype A] [Nonempty A] (h : Facing g s) (hk : Linked g.tile)
    (l : List Diamond) (hl : l.length = ∑ i, (parts g s i).size)
    (hm : ∀ i, ∀ x ∈ (parts g s i).path.points,
      place (parts g s i).cell (parts g s i).rot x ∈ l) :
    rectilinearTravelingSalesmanDec (bitEncode (cloud l)) = true ↔
      ∃ v, ∀ i, (g.tile i).accepts v := by
  classical
  exact (Passage.tour_iff_assignment g.order s.order g.short (h.connected hk)
    (h.unique_gate hk) _ h.layout l hl hm).trans h.assignment

end Facing

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
