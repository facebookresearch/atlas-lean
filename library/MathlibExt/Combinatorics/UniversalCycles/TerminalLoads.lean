/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
import MathlibExt.Combinatorics.UniversalCycles.CommonNeighbors
import MathlibExt.Combinatorics.UniversalCycles.Vortex
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import MathlibExt.Combinatorics.UniversalCycles.LinkTerminal
import MathlibExt.Combinatorics.UniversalCycles.LinkCapacity

/-!
# What sparse terminal supports guarantee, and what they do not guarantee outside them
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Terminal opposite load for overlapping supports.** Let $r\ge2$. Each owner's support has at
most $M$ letters and each vertex set of size at least two lies in at most $Q$ indexed supports.
Only selected rows are required to have forward windows on their owner's support. For all rows,
require disjoint forward window families for distinct rows of the same owner, and require each
opposite to be the half-swap of its forward word. Each $r$-face then occurs in at most
$Q\lfloor\binom Mr/(r+1)\rfloor$ selected opposite rows.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight paths as links;
shared terminal support estimate)][glockJoosKuhnOsthus2020]. -/
public theorem shared_terminal_opposite_load {I J V : Type*} [Fintype I] [DecidableEq V]
    {r M Q : ℕ} (hr : 2 ≤ r) (K : I → Finset V) (size : ∀ i, (K i).card ≤ M)
    (thin : ∀ s : Finset V, 2 ≤ s.card → (Finset.univ.filter fun i ↦ s ⊆ K i).card ≤ Q)
    (D : Finset J) (link : J → I) (a b : J → (Fin (r + (r + 1) - 1) ↪ V))
    (host : ∀ j ∈ D, pathCopy r (r + 1) (a j) ⊆ (K (link j)).powersetCard r)
    (dj : ∀ i j, link i = link j → i ≠ j →
      Disjoint (pathCopy r (r + 1) (a i)) (pathCopy r (r + 1) (a j)))
    (swap : ∀ i j, b i j = a i ⟨if j.val < r then j.val + r else j.val - r, by
      have h := j.isLt; split_ifs <;> omega⟩) (s : Finset V) (hs : s.card = r) :
    (D.filter fun j ↦ s ∈ pathCopy r (r + 1) (b j)).card ≤ Q * (M.choose r / (r + 1)) := by
  classical
  let rows := D.filter fun j ↦ s ∈ pathCopy r (r + 1) (b j)
  let P := fun j ↦ pathCopy r (r + 1) (a j)
  have inside (j : J) (hj : j ∈ rows) : s ⊆ K (link j) := by
    obtain ⟨t, _, eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).2
    intro v hv
    obtain ⟨u, _, he⟩ := Finset.mem_image.mp (eq.symm ▸ hv)
    rw [← he, swap]
    obtain ⟨e, mem, vert⟩ := link_path_vertex_in_face (by omega) (a j) _
    exact (Finset.mem_powersetCard.mp (host j (Finset.mem_filter.mp hj).1 mem)).1 vert
  let owners := Finset.univ.filter fun i ↦ s ⊆ K i
  let group (i : I) := rows.filter (link · = i)
  have cover : rows ⊆ owners.biUnion group := fun j hj ↦ Finset.mem_biUnion.mpr
    ⟨link j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, inside j hj⟩,
      Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
  have per (i : I) : (group i).card ≤ M.choose r / (r + 1) := by
    have dis : (group i : Set J).PairwiseDisjoint P := fun j hj l hl ↦ dj j l
      ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hl).2.symm)
    have sub : (group i).biUnion P ⊆ (K i).powersetCard r := by
      intro e he; obtain ⟨j, hj, mem⟩ := Finset.mem_biUnion.mp he
      obtain ⟨hit, eq⟩ := Finset.mem_filter.mp hj
      exact eq ▸ host j (Finset.mem_filter.mp hit).1 mem
    have count := Finset.card_le_card sub
    rw [Finset.card_biUnion dis, Finset.card_powersetCard] at count
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos r)).mpr
    apply le_trans _ (Nat.choose_le_choose r (size i))
    simp only [P, card_path_copy (by omega : 0 < r), Finset.sum_const] at count
    exact count
  apply ((Finset.card_le_card cover).trans Finset.card_biUnion_le).trans
  have sum := Finset.sum_le_sum (s := owners) fun i _ ↦ per i
  exact sum.trans (by simpa using Nat.mul_le_mul_right (M.choose r / (r + 1)) (thin s (by omega)))

end MathlibExt.Combinatorics.UniversalCycles
