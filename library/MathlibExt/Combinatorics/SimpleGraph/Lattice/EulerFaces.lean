/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.HypercubicLattice
public import Mathlib.Data.Fin.VecNotation

import Lean.Elab.Tactic.NormCast
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

/-!
# Euler's formula for the grid graph `[-n, n]²`

The grid `[-n, n]²` has `(2n + 1)²` vertices, `2 · 2n (2n + 1)` edges, and `(2n)²` unit squares;
with the unbounded face this gives `V - E + F = 2`. The file also shows that the subgraph of `ℤ²`
induced on the box is connected, so the face count equals the cyclomatic number plus one.

## Main definitions

* `StatMech.Lattice.boxVerts n`, `StatMech.Lattice.boxEdges n`, `StatMech.Lattice.boxCells n`: the
  vertices, edges, and unit squares of the grid `[-n, n]²`.
* `StatMech.Lattice.boxFaceCount n`: the number of faces of the grid, counting the unbounded face.
* `StatMech.Lattice.boxInduce n`: the subgraph of `ℤ²` induced on `box 2 n`.

## Main results

* `StatMech.Lattice.box_euler`: `V + F = E + 2` for the grid.
* `StatMech.Lattice.box_faceCount_eq_cyclomatic_add_one`: `F = E + 1 - V + 1`.
* `StatMech.Lattice.boxInduce_connected`: the grid graph is connected.
-/

@[expose] public section

open Finset Set SimpleGraph

namespace StatMech

namespace Lattice

/-- The vertices of the grid `[-n, n]²`. -/
noncomputable def boxVerts (n : ℕ) : Finset (Site 2) :=
  (Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).image
    (fun p => ![p.1, p.2])

/-- The horizontal edges of the grid `[-n, n]²`. -/
noncomputable def hEdges (n : ℕ) : Finset (Sym2 (Site 2)) :=
  (Finset.Ico (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).image
    (fun p => s(![p.1, p.2], ![p.1 + 1, p.2]))

/-- The vertical edges of the grid `[-n, n]²`. -/
noncomputable def vEdges (n : ℕ) : Finset (Sym2 (Site 2)) :=
  (Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Ico (-(n : ℤ)) (n : ℤ)).image
    (fun p => s(![p.1, p.2], ![p.1, p.2 + 1]))

/-- The edges of the grid `[-n, n]²`. -/
noncomputable def boxEdges (n : ℕ) : Finset (Sym2 (Site 2)) := hEdges n ∪ vEdges n

/-- The unit squares of the grid `[-n, n]²`, labelled by their lower left corners. -/
noncomputable def boxCells (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Ico (-(n : ℤ)) (n : ℤ)

theorem mem_hEdges {n : ℕ} {e : Sym2 (Site 2)} :
    e ∈ hEdges n ↔ ∃ a b : ℤ, -(n : ℤ) ≤ a ∧ a < n ∧ -(n : ℤ) ≤ b ∧ b ≤ n ∧
      e = s(![a, b], ![a + 1, b]) := by
  unfold hEdges; rw [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hp
    exact ⟨p.1, p.2, hp.1.1, hp.1.2, hp.2.1, hp.2.2, rfl⟩
  · rintro ⟨a, b, h1, h2, h3, h4, rfl⟩
    exact ⟨(a, b), by
      rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc]; exact ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩

theorem mem_vEdges {n : ℕ} {e : Sym2 (Site 2)} :
    e ∈ vEdges n ↔ ∃ a b : ℤ, -(n : ℤ) ≤ a ∧ a ≤ n ∧ -(n : ℤ) ≤ b ∧ b < n ∧
      e = s(![a, b], ![a, b + 1]) := by
  unfold vEdges; rw [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Ico] at hp
    exact ⟨p.1, p.2, hp.1.1, hp.1.2, hp.2.1, hp.2.2, rfl⟩
  · rintro ⟨a, b, h1, h2, h3, h4, rfl⟩
    exact ⟨(a, b), by
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Ico]; exact ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩

theorem mem_box2' {n : ℕ} {x : Site 2} :
    x ∈ box 2 n ↔ (x 0).natAbs ≤ n ∧ (x 1).natAbs ≤ n := by
  constructor
  · intro h; exact ⟨h 0, h 1⟩
  · intro h i; fin_cases i
    · exact h.1
    · exact h.2

theorem adj_box_mem_boxEdges (n : ℕ) {x y : Site 2} (hx : x ∈ box 2 n) (hy : y ∈ box 2 n)
    (hadj : (hypercubicLattice 2).Adj x y) : s(x, y) ∈ boxEdges n := by
  rw [hypercubicLattice_adj, Fin.sum_univ_two] at hadj
  rw [mem_box2'] at hx hy
  have ex : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
  have ey : y = ![y 0, y 1] := by funext i; fin_cases i <;> rfl
  rw [boxEdges, Finset.mem_union]
  by_cases hc1 : (x 1 - y 1).natAbs = 0
  · have he1 : x 1 = y 1 := by omega
    have hd0 : (x 0 - y 0).natAbs = 1 := by omega
    left; rw [mem_hEdges]
    rcases Int.natAbs_eq_iff.mp hd0 with h | h
    · refine ⟨y 0, y 1, by omega, by omega, by omega, by omega, ?_⟩
      rw [ex, ey, Sym2.eq_swap]; congr 1; funext i; fin_cases i <;> simp <;> omega
    · refine ⟨x 0, x 1, by omega, by omega, by omega, by omega, ?_⟩
      rw [ex, ey]; congr 1; funext i; fin_cases i <;> simp <;> omega
  · have hd1 : (x 1 - y 1).natAbs = 1 := by omega
    have he0 : x 0 = y 0 := by omega
    right; rw [mem_vEdges]
    rcases Int.natAbs_eq_iff.mp hd1 with h | h
    · refine ⟨y 0, y 1, by omega, by omega, by omega, by omega, ?_⟩
      rw [ex, ey, Sym2.eq_swap]; congr 1; funext i; fin_cases i <;> simp <;> omega
    · refine ⟨x 0, x 1, by omega, by omega, by omega, by omega, ?_⟩
      rw [ex, ey]; congr 1; funext i; fin_cases i <;> simp <;> omega

theorem mem_boxEdges_iff (n : ℕ) (x y : Site 2) :
    s(x, y) ∈ boxEdges n ↔
      x ∈ box 2 n ∧ y ∈ box 2 n ∧ (hypercubicLattice 2).Adj x y := by
  constructor
  · intro h
    rw [boxEdges, Finset.mem_union, mem_hEdges, mem_vEdges] at h
    rcases h with h | h
    all_goals
      obtain ⟨a, b, h1, h2, h3, h4, heq⟩ := h
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [mem_box2', hypercubicLattice_adj, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;> omega
  · rintro ⟨hx, hy, hadj⟩; exact adj_box_mem_boxEdges n hx hy hadj

theorem icc_card_n (n : ℕ) : (Finset.Icc (-(n : ℤ)) (n : ℤ)).card = 2 * n + 1 := by
  rw [Int.card_Icc]
  have : (n : ℤ) + 1 - -(n : ℤ) = ((2 * n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]

theorem ico_card_n (n : ℕ) : (Finset.Ico (-(n : ℤ)) (n : ℤ)).card = 2 * n := by
  rw [Int.card_Ico]
  have : (n : ℤ) - -(n : ℤ) = ((2 * n : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]

theorem boxVerts_card (n : ℕ) : (boxVerts n).card = (2 * n + 1) ^ 2 := by
  unfold boxVerts
  rw [Finset.card_image_of_injective _ (fun p q h => by
    have h0 : (![p.1, p.2] : Site 2) 0 = (![q.1, q.2] : Site 2) 0 := by rw [h]
    have h1 : (![p.1, p.2] : Site 2) 1 = (![q.1, q.2] : Site 2) 1 := by rw [h]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact Prod.ext h0 h1)]
  rw [Finset.card_product, icc_card_n, sq]

theorem hEdges_card (n : ℕ) : (hEdges n).card = (2 * n) * (2 * n + 1) := by
  unfold hEdges
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_product, ico_card_n, icc_card_n]
  · intro p q h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e0 : p.1 = q.1 := by have := congrFun h1 0; simpa using this
      have e1 : p.2 = q.2 := by have := congrFun h1 1; simpa using this
      exact Prod.ext e0 e1
    · have a0 : p.1 = q.1 + 1 := by have := congrFun h1 0; simpa using this
      have b0 : p.1 + 1 = q.1 := by have := congrFun h2 0; simpa using this
      omega

theorem vEdges_card (n : ℕ) : (vEdges n).card = (2 * n + 1) * (2 * n) := by
  unfold vEdges
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_product, icc_card_n, ico_card_n]
  · intro p q h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e0 : p.1 = q.1 := by have := congrFun h1 0; simpa using this
      have e1 : p.2 = q.2 := by have := congrFun h1 1; simpa using this
      exact Prod.ext e0 e1
    · have a0 : p.2 = q.2 + 1 := by have := congrFun h1 1; simpa using this
      have b0 : p.2 + 1 = q.2 := by have := congrFun h2 1; simpa using this
      omega

theorem hEdges_disjoint_vEdges (n : ℕ) : Disjoint (hEdges n) (vEdges n) := by
  rw [Finset.disjoint_left]
  intro e he hv
  rw [mem_hEdges] at he; rw [mem_vEdges] at hv
  obtain ⟨a, b, _, _, _, _, rfl⟩ := he
  obtain ⟨c, d, _, _, _, _, heq⟩ := hv
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1b : b = d := by have := congrFun h1 1; simpa using this
    have e2b : b = d + 1 := by have := congrFun h2 1; simpa using this
    omega
  · have e1b : b = d + 1 := by have := congrFun h1 1; simpa using this
    have e2b : b = d := by have := congrFun h2 1; simpa using this
    omega

theorem boxEdges_card (n : ℕ) : (boxEdges n).card = 2 * ((2 * n) * (2 * n + 1)) := by
  rw [boxEdges, Finset.card_union_of_disjoint (hEdges_disjoint_vEdges n),
    hEdges_card, vEdges_card]
  ring

theorem boxCells_card (n : ℕ) : (boxCells n).card = (2 * n) ^ 2 := by
  unfold boxCells
  rw [Finset.card_product, ico_card_n, sq]

/-- The number of faces of the grid `[-n, n]²`: its unit squares and the unbounded face. -/
noncomputable def boxFaceCount (n : ℕ) : ℕ := (boxCells n).card + 1

theorem boxFaceCount_eq (n : ℕ) : boxFaceCount n = (2 * n) ^ 2 + 1 := by
  rw [boxFaceCount, boxCells_card]

/-- Euler's formula `V - E + F = 2` for the planar grid graph `[-n, n]²`, with faces counted
geometrically (unit squares plus the unbounded face). -/
theorem box_euler (n : ℕ) :
    (boxVerts n).card + boxFaceCount n = (boxEdges n).card + 2 := by
  rw [boxVerts_card, boxFaceCount_eq, boxEdges_card]
  ring

theorem box_euler_sub (n : ℕ) :
    ((boxVerts n).card : ℤ) - (boxEdges n).card + boxFaceCount n = 2 := by
  have h := box_euler n
  have : ((boxVerts n).card : ℤ) + (boxFaceCount n : ℤ) = ((boxEdges n).card : ℤ) + 2 := by
    exact_mod_cast h
  linarith

theorem box_faceCount_eq_cyclomatic_add_one (n : ℕ) :
    boxFaceCount n = (((boxEdges n).card + 1) - (boxVerts n).card) + 1 := by
  have h := box_euler n
  have hge : (boxVerts n).card ≤ (boxEdges n).card + 1 := by
    rw [boxVerts_card, boxEdges_card]; nlinarith [Nat.zero_le n]
  omega

/-- The subgraph of the square lattice induced on the box `[-n, n]²`. -/
abbrev boxInduce (n : ℕ) := (hypercubicLattice 2).induce (box 2 n)

theorem mem_box2 {n : ℕ} {a b : ℤ} (ha : a.natAbs ≤ n) (hb : b.natAbs ≤ n) :
    (![a, b] : Site 2) ∈ box 2 n := by
  intro i; fin_cases i
  · simpa using ha
  · simpa using hb

theorem boxInduce_adj {n : ℕ} {x y : Site 2} (hx : x ∈ box 2 n) (hy : y ∈ box 2 n)
    (hadj : (hypercubicLattice 2).Adj x y) :
    (boxInduce n).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hadj

theorem hadj_step (a b : ℤ) : (hypercubicLattice 2).Adj ![a, b] ![a + 1, b] := by
  simp [hypercubicLattice_adj, Fin.sum_univ_two]

theorem vadj_step (a b : ℤ) : (hypercubicLattice 2).Adj ![a, b] ![a, b + 1] := by
  simp [hypercubicLattice_adj, Fin.sum_univ_two]

/-- For $n \in \mathbb{N}$, suppose $f : \mathbb{Z} \to \mathbb{Z}^2$ maps $[-n,n]$ into
$[-n,n]^2$ and sends consecutive integers to adjacent lattice sites. Then for each integer $k$
with $|k| \le n$, $f(k)$ can reach $f(0)$ inside the box $[-n,n]^2$. -/
private theorem reach_to_zero {n : ℕ} (f : ℤ → Site 2)
    (hmem : ∀ k : ℤ, k.natAbs ≤ n → f k ∈ box 2 n)
    (hstep : ∀ k, (hypercubicLattice 2).Adj (f k) (f (k + 1)))
    (k : ℤ) (hk : k.natAbs ≤ n) :
    (boxInduce n).Reachable ⟨f k, hmem k hk⟩ ⟨f 0, hmem 0 (by simp)⟩ := by
  induction k using Int.induction_on with
  | zero => exact Reachable.refl _
  | succ i ih =>
    refine Reachable.trans (Adj.reachable ?_) (ih (by omega))
    exact (hstep i).symm
  | pred i ih =>
    refine Reachable.trans (Adj.reachable ?_) (ih (by omega))
    have step := hstep (-(i : ℤ) - 1)
    rwa [sub_add_cancel] at step

theorem reach_to_zero0 {n : ℕ} (b : ℤ) (hb : b.natAbs ≤ n) :
    ∀ a : ℤ, (ha : a.natAbs ≤ n) →
      (boxInduce n).Reachable ⟨![a, b], mem_box2 ha hb⟩
        ⟨![0, b], mem_box2 (by simp) hb⟩ := by
  exact reach_to_zero (fun a => ![a, b]) (fun _ ha => mem_box2 ha hb) (fun a => hadj_step a b)

theorem reach_to_zero1 {n : ℕ} (a : ℤ) (ha : a.natAbs ≤ n) :
    ∀ b : ℤ, (hb : b.natAbs ≤ n) →
      (boxInduce n).Reachable ⟨![a, b], mem_box2 ha hb⟩
        ⟨![a, 0], mem_box2 ha (by simp)⟩ := by
  exact reach_to_zero (fun b => ![a, b]) (fun _ hb => mem_box2 ha hb) (vadj_step a)

theorem reach_origin {n : ℕ} {a b : ℤ} (ha : a.natAbs ≤ n) (hb : b.natAbs ≤ n) :
    (boxInduce n).Reachable ⟨![a, b], mem_box2 ha hb⟩
      ⟨![0, 0], mem_box2 (by simp) (by simp)⟩ := by
  exact (reach_to_zero1 a ha b hb).trans (reach_to_zero0 0 (by simp) a ha)

theorem boxInduce_connected (n : ℕ) : (boxInduce n).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨![0, 0], mem_box2 (by simp) (by simp)⟩, ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨a, b, rfl⟩ : ∃ a b, x = ![a, b] :=
    ⟨x 0, x 1, by funext i; fin_cases i <;> rfl⟩
  exact (reach_origin (hx 0) (hx 1)).symm

end Lattice

end StatMech
