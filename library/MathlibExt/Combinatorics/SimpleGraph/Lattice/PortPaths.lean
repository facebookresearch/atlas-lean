/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.PortGrid
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Tactic.FinCases

/-!
# Paths of one label in a port grid

A label that occurs just once at each of two marks and nowhere at other marks
joins those marks. The proof counts incident edges, then applies the handshake
lemma to a connected component. Detached cycles of the same label are harmless.
-/

@[expose] public section

namespace StatMech.Lattice.PortGrid

open SimpleGraph

variable {α : Type*} {N w h : ℕ} {I : Site 2 → List α → Prop} {S : Finset (Site 2)}
  {g : PortGrid α}

/-- The incident labels at a point, in the order south, west, north, east. -/
def ports (g : PortGrid α) (p : Fin N × Fin N) : List α :=
  [g.south p.1 p.2, g.west p.1 p.2, g.south p.1 (p.2.val + 1),
    g.west (p.1.val + 1) p.2].filterMap id

/-- The edges bearing `a` in the square of side `N`. -/
def wire (g : PortGrid α) (a : α) (N : ℕ) : SimpleGraph (Fin N × Fin N) where
  Adj p q :=
    (q.1 = p.1 ∧ q.2.val + 1 = p.2.val ∧ g.south p.1 p.2 = some a) ∨
    (q.2 = p.2 ∧ q.1.val + 1 = p.1.val ∧ g.west p.1 p.2 = some a) ∨
    (p.1 = q.1 ∧ p.2.val + 1 = q.2.val ∧ g.south q.1 q.2 = some a) ∨
    (p.2 = q.2 ∧ p.1.val + 1 = q.1.val ∧ g.west q.1 q.2 = some a)
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun _ h => by simp at h⟩

theorem wire_le (g : PortGrid α) (a : α) (N : ℕ) : wire g a N ≤ pathGraph N □ pathGraph N := by
  intro p q h
  rw [boxProd_adj, pathGraph_adj, pathGraph_adj]
  rcases h with ⟨he, hv, _⟩ | ⟨he, hv, _⟩ | ⟨he, hv, _⟩ | ⟨he, hv, _⟩
  · exact .inr ⟨.inr hv, he.symm⟩
  · exact .inl ⟨.inr hv, he.symm⟩
  · exact .inr ⟨.inl hv, he⟩
  · exact .inl ⟨.inl hv, he⟩

theorem wire_label_unique {a b : α} {p q : Fin N × Fin N}
    (ha : (g.wire a N).Adj p q) (hb : (g.wire b N).Adj p q) : a = b := by
  simp only [wire] at ha hb
  grind

private def shift (p : Fin N × Fin N) : ℕ × ℕ := (p.1 + 1, p.2 + 1)

private lemma shift_inj : Function.Injective (shift (N := N)) := by
  intro p q h
  simpa [shift, Prod.ext_iff, Fin.ext_iff] using h

private def near (p : Fin N × Fin N) : Fin 4 → ℕ × ℕ :=
  ![(p.1.val + 1, p.2.val), (p.1.val, p.2.val + 1),
    (p.1.val + 1, p.2.val + 2), (p.1.val + 2, p.2.val + 1)]

private lemma near_inj (p : Fin N × Fin N) : Function.Injective (near p) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [near]

private def side (g : PortGrid α) (p : Fin N × Fin N) : Fin 4 → Option α :=
  ![g.south p.1 p.2, g.west p.1 p.2, g.south p.1 (p.2.val + 1), g.west (p.1.val + 1) p.2]

private lemma neighbor_side {p q : Fin N × Fin N} {a : α} (ha : (g.wire a N).Adj p q) :
    ∃ i, g.side p i = some a ∧ near p i = shift q := by
  rcases ha with ⟨he, hv, hc⟩ | ⟨he, hv, hc⟩ | ⟨he, hv, hc⟩ | ⟨he, hv, hc⟩
  · exact ⟨0, hc, by simp [near, shift, he, hv]⟩
  · exact ⟨1, hc, by simp [near, shift, he, hv]⟩
  · exact ⟨2, by simp [side, he, hv, hc], by simp [near, shift, he, hv]⟩
  · exact ⟨3, by simp [side, he, hv, hc], by simp [near, shift, he, hv]⟩

private lemma side_neighbor (hg : g.Valid I S (List.replicate w none) h)
    (hw : w ≤ N) (hh : h ≤ N) (p : Fin N × Fin N) (a : α) (i : Fin 4)
    (hc : g.side p i = some a) : ∃ q, (g.wire a N).Adj p q ∧ shift q = near p i := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := p
  fin_cases i
  · change g.south x y = some a at hc
    have hn : y ≠ 0 := by
      rintro rfl
      rw [hg.bottom, List.getD_eq_getElem?_getD, List.getElem?_getD_replicate_default_eq] at hc
      contradiction
    exact ⟨(⟨x, hx⟩, ⟨y - 1, by omega⟩), .inl ⟨rfl, by simp; omega, hc⟩,
      by simp [near, shift]; omega⟩
  · change g.west x y = some a at hc
    have hn : x ≠ 0 := by rintro rfl; rw [hg.left] at hc; contradiction
    exact ⟨(⟨x - 1, by omega⟩, ⟨y, hy⟩), .inr (.inl ⟨rfl, by simp; omega, hc⟩),
      by simp [near, shift]; omega⟩
  · change g.south x (y + 1) = some a at hc
    have hn : y + 1 < N := by
      by_contra! hn
      rw [(hg.outside x _ (.inr (hh.trans hn))).2.1] at hc
      contradiction
    exact ⟨(⟨x, hx⟩, ⟨y + 1, hn⟩), .inr (.inr (.inl ⟨rfl, rfl, hc⟩)), rfl⟩
  · change g.west (x + 1) y = some a at hc
    have hn : x + 1 < N := by
      by_contra! hn
      rw [(hg.outside _ y (.inl (by rw [List.length_replicate]; exact hw.trans hn))).1] at hc
      contradiction
    exact ⟨(⟨x + 1, hn⟩, ⟨y, hy⟩), .inr (.inr (.inr ⟨rfl, rfl, hc⟩)), rfl⟩

/-- A wire's degree counts its occurrences among the four ports. No port is lost
at the edges of a square containing the whole rectangle with empty bottom. -/
theorem degree_wire [DecidableEq α] (hg : g.Valid I S (List.replicate w none) h)
    (hw : w ≤ N) (hh : h ≤ N) (a : α) (p : Fin N × Fin N)
    [DecidableRel (g.wire a N).Adj] :
    (g.wire a N).degree p = (g.ports p).count a := by
  have hset : ((g.wire a N).neighborFinset p).image shift =
      (Finset.univ.filter fun i => g.side p i = some a).image (near p) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset]
    constructor
    · rintro ⟨q, hq, rfl⟩; exact neighbor_side hq
    · rintro ⟨i, hi, rfl⟩; exact side_neighbor hg hw hh p a i hi
  rw [← card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ shift_inj, hset,
    Finset.card_image_of_injective _ (near_inj p), Finset.card_filter, Fin.sum_univ_four,
    ports, List.count_filterMap]
  simp only [side, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.add_comm,
    Matrix.cons_val, Nat.add_assoc, Nat.add_left_comm, id_eq, List.countP_cons, List.countP_nil,
    beq_iff_eq, zero_add]
  congr!

/-- Route a label from a single occurrence at `p` to `q`, assuming that no other
marked site carries the label. Every interior vertex is unmarked and carries only
this label. No connectedness assumption is made on the entire label class. -/
theorem path_of_ports [DecidableEq α] (hg : g.Valid I S (List.replicate w none) h)
    (hw : w ≤ N) (hh : h ≤ N) (a : α) (p q : Fin N × Fin N) (hne : p ≠ q)
    (hp : (g.ports p).count a = 1)
    (ho : ∀ z : Fin N × Fin N, z ≠ p → z ≠ q → g.mark z.1 z.2 ≠ none → a ∉ g.ports z) :
    ∃ r : (pathGraph N □ pathGraph N).Walk p q, r.IsPath ∧
      (∀ e ∈ r.edges, e ∈ (g.wire a N).edgeSet) ∧
      ∀ z ∈ r.support, z ≠ p → z ≠ q → g.mark z.1 z.2 = none ∧ g.ports z = [a, a] := by
  classical
  have hu (z : Fin N × Fin N) (hz : z ≠ p) (hz' : z ≠ q) (ha : a ∈ g.ports z) :
      g.mark z.1 z.2 = none ∧ g.ports z = [a, a] := by
    have hn : g.mark z.1 z.2 = none := by_contra fun hm => ho z hz hz' hm ha
    have hc := hg.cell z.1 z.2
    rw [hn] at hc
    change g.ports z = [] ∨ ∃ b, g.ports z = [b, b] at hc
    refine ⟨hn, ?_⟩
    rcases hc with hem | ⟨b, hb⟩
    · simp [hem] at ha
    · have hab : a = b := by simpa [hb] using ha
      rwa [hab]
  have hr : (g.wire a N).Reachable p q := by
    apply jeb_two_odd_reachable_fin
    · rw [degree_wire hg hw hh, hp]; exact ⟨0, rfl⟩
    intro z hz hz'
    rw [degree_wire hg hw hh]
    by_cases ha : a ∈ g.ports z
    · rw [(hu z hz hz' ha).2]
      simp
    · rw [List.count_eq_zero_of_not_mem ha]; exact ⟨0, rfl⟩
  obtain ⟨r, hpath⟩ := hr.exists_isPath
  refine ⟨r.mapLe (wire_le g a N), hpath.mapLe _, ?_, ?_⟩
  · rw [Walk.edges_mapLe_eq_edges]
    exact fun _ he => r.edges_subset_edgeSet he
  rw [Walk.support_mapLe_eq_support]
  intro z hz hz₁ hz₂
  apply hu z hz₁ hz₂
  rw [← List.count_pos_iff, ← degree_wire hg hw hh, degree_pos_iff_exists_adj]
  obtain ⟨e, he, hze⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil
    (Walk.not_nil_of_ne hne)).mp hz
  induction e using Sym2.ind with
  | _ x y =>
    have hxy := (mem_edgeSet _).mp (r.edges_subset_edgeSet he)
    rcases Sym2.mem_iff.mp hze with rfl | rfl
    · exact ⟨_, hxy⟩
    · exact ⟨_, hxy.symm⟩

end StatMech.Lattice.PortGrid
