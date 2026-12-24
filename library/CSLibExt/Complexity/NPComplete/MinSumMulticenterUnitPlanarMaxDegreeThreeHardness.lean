/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.MinSumMulticenterUnitPlanarMaxDegreeThreeDefs
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Correctness
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.EmitGrid
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hardness of unit MIN-SUM MULTICENTER on subcubic planar graphs

Replace each vertex of the partial grid for dense SAT by a four-vertex path. Its ends
serve the two decreasing and the two increasing grid directions respectively. A dominating
set pays one vertex per path and one extra for each selected grid site. At unit lengths,
each continuous center can save at most one unit of distance relative to charging one at
every vertex. Attaining the resulting lower bound forces domination after rounding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinSumMulticenterUnitPlanarMaxDegreeThree

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity Cslib.Complexity.DenseSAT Cslib.Complexity.PolynomialEncoding
open MinSumMulticenter DominatingSetPartialGrid DominatingSetPartialGrid.Gadgets
open DominatingSetPartialGrid.Construction DominatingSetPartialGrid.Correctness
open DominatingSetPartialGrid.PadDense DominatingSetPartialGrid.EmitGrid
open DominatingSet (DominatingSetInstance DominatingSetFeasible)

/-! ### The unit distance budget -/

private def weighted (i : DominatingSetInstance) : MinSumMulticenterInstance :=
  (i.1, i.2.1.map fun e => (e.1, e.2, 1), List.replicate i.1 1, i.2.2, i.1 - i.2.2, 1)

private theorem weighted_graph (i : DominatingSetInstance) :
    Graph (weighted i) = DominatingSet.Graph i := by
  simp [Graph, weighted, Function.comp_def, DominatingSet.Graph]

private theorem unit_length {i : MinSumMulticenterInstance} (hl : ∀ e ∈ i.2.1, e.2.2 = 1)
    {a b : Fin i.1} (hab : (Graph i).Adj a b) : edgeLength i s(a, b) = 1 := by
  unfold edgeLength
  cases h : i.2.1.find? (fun e => decide (s(a, b).map Fin.val = s(e.1, e.2.1))) with
  | some e => exact hl e (List.mem_of_find?_eq_some h)
  | none =>
    rw [List.find?_eq_none] at h
    simp only [Graph, Karp.edgeGraph, SimpleGraph.fromRel_adj, List.mem_map,
      Prod.mk.injEq] at hab
    rcases hab.2 with ⟨e, he, ha, hb⟩ | ⟨e, he, hb, ha⟩ <;>
      exact (h e he (by simp [ha, hb, Sym2.eq_swap])).elim

private theorem unit_walk {i : MinSumMulticenterInstance} (hl : ∀ e ∈ i.2.1, e.2.2 = 1)
    {a b : Fin i.1} (w : (Graph i).Walk a b) : walkLength i w = w.length := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    unfold walkLength at *
    simp [unit_length hl h, ih, Nat.add_comm]

private def savings {N : ℕ} (p : Fin N × Fin N × ℝ) (v : Fin N) : ℝ :=
  (if v = p.1 then 1 - p.2.2 else 0) + (if v = p.2.1 then p.2.2 else 0)

private noncomputable def snap {N : ℕ} (p : Fin N × Fin N × ℝ) : Fin N :=
  if p.2.2 = 1 then p.2.1 else p.1

section
variable {i : MinSumMulticenterInstance} {v a b : Fin i.1} {r : ℝ}
  {p : Fin i.1 × Fin i.1 × ℝ}

private theorem saving_nonneg (hl : ∀ e ∈ i.2.1, e.2.2 = 1) (hp : OnGraph i p) :
    0 ≤ savings p v := by
  have ht : 0 ≤ p.2.2 ∧ p.2.2 ≤ 1 := by
    rcases hp with ⟨_, ht⟩ | ⟨ha, h₀, h₁⟩
    · simp [ht]
    · exact ⟨h₀, by simpa [unit_length hl ha] using h₁⟩
  unfold savings
  exact add_nonneg (ite_nonneg (sub_nonneg.mpr ht.2) le_rfl) (ite_nonneg ht.1 le_rfl)

private theorem via_end (w : (Graph i).Walk v a) {t : ℝ} (ht : 0 ≤ t)
    (hw : (w.length : ℝ) + t ≤ r) (h₀ : t = 0 → a = b) (ha : a = b ∨ (Graph i).Adj b a) :
    1 - r ≤ (if v = a then 1 - t else 0) ∧ (r ≤ 1 → v = b ∨ (Graph i).Adj b v) := by
  have hpos : v ≠ a → (1 : ℝ) ≤ w.length := by
    intro hv
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => hv (w.eq_of_length_eq_zero h))
  constructor
  · split
    · linarith [Nat.cast_nonneg (α := ℝ) w.length]
    · rename_i h; linarith [hpos h]
  intro hr
  by_cases h : v = a
  · rwa [h]
  have hlen : (w.length : ℝ) = 1 := by linarith [hpos h]
  rw [← h₀ (by linarith)]
  exact .inr (w.adj_of_length_eq_one (by exact_mod_cast hlen)).symm

private theorem saving_bound (hl : ∀ e ∈ i.2.1, e.2.2 = 1) (hp : OnGraph i p)
    (hd : DistLE i v p r) :
    1 - r ≤ savings p v ∧ (r ≤ 1 → v = snap p ∨ (Graph i).Adj (snap p) v) := by
  rcases p with ⟨a, b, t⟩
  simp only [OnGraph, DistLE, savings, snap] at hp hd ⊢
  rcases hp with ⟨rfl, rfl⟩ | ⟨ha, ht, ht'⟩
  · have h : ∃ w : (Graph i).Walk v a, (w.length : ℝ) + 0 ≤ r := by
      rcases hd with ⟨w, hw⟩ | ⟨w, hw⟩
      · exact ⟨w, by rwa [unit_walk hl] at hw⟩
      · rw [unit_walk hl] at hw
        exact ⟨w, by linarith [Nat.cast_nonneg (α := ℝ) (edgeLength i s(a, a))]⟩
    obtain ⟨w, hw⟩ := h
    simpa using via_end w le_rfl hw (fun _ => rfl) (.inl rfl)
  · rw [unit_length hl ha, Nat.cast_one] at ht' hd
    have hadj : ∀ x, x = a ∨ x = b →
        (a = x ∨ (Graph i).Adj x a) ∧ (b = x ∨ (Graph i).Adj x b) := by
      rintro _ (rfl | rfl) <;> simp [ha, ha.symm]
    obtain ⟨h₁, h₂⟩ := hadj (if t = 1 then b else a) (by split <;> simp)
    rcases hd with ⟨w, hw⟩ | ⟨w, hw⟩
    · rw [unit_walk hl] at hw
      obtain ⟨h, hs⟩ := via_end w ht hw (by rintro rfl; simp) h₁
      exact ⟨le_add_of_le_of_nonneg h (ite_nonneg ht le_rfl), hs⟩
    · rw [unit_walk hl] at hw
      obtain ⟨h, hs⟩ := via_end w (sub_nonneg.mpr ht') hw
        (fun he => (ite_eq_left (show t = 1 by linarith)).symm) h₂
      rw [sub_sub_cancel] at h
      exact ⟨le_add_of_nonneg_of_le (ite_nonneg (sub_nonneg.mpr ht') le_rfl) h, hs⟩

end

private theorem unit_budget (i : MinSumMulticenterInstance) (k : ℕ) (hk : k ≤ i.1)
    (hw : ∀ v, weight i v = 1) (hl : ∀ e ∈ i.2.1, e.2.2 = 1)
    (hK : i.2.2.2.1 = k) (hB : i.2.2.2.2 = (i.1 - k, 1)) :
    MinSumMulticenterFeasible i ↔ ∃ S : Finset (Fin i.1), S.card ≤ k ∧
      ∀ v, v ∈ S ∨ ∃ u ∈ S, (Graph i).Adj u v := by
  classical
  simp only [MinSumMulticenterFeasible, hK, hw, Nat.cast_one, one_mul, hB, div_one,
    Nat.cast_sub hk]
  constructor
  · rintro ⟨P, hc, hp, r, hd, hr⟩
    have hle : ∀ v ∈ Finset.univ, 1 - r v ≤ ∑ p ∈ P, savings p v := by
      intro v _
      obtain ⟨p, h, d⟩ := hd v
      exact (saving_bound hl (hp p h) d).1.trans
        (Finset.single_le_sum (fun q hq => saving_nonneg hl (hp q hq)) h)
    have htot : (∑ v, ∑ p ∈ P, savings p v) = P.card := by
      rw [Finset.sum_comm]
      simp [savings, Finset.sum_add_distrib]
    -- The budget forces equality in every vertex's savings bound, so no radius exceeds one.
    have he := (Finset.sum_eq_sum_iff_of_le hle).mp (le_antisymm (Finset.sum_le_sum hle) (by
      rw [htot, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      linarith [show (P.card : ℝ) ≤ k by exact_mod_cast hc]))
    refine ⟨P.image snap, Finset.card_image_le.trans hc, fun v => ?_⟩
    have hrv : r v ≤ 1 := sub_nonneg.mp ((he v (Finset.mem_univ _)).symm ▸
      Finset.sum_nonneg (fun q hq => saving_nonneg hl (hp q hq)))
    obtain ⟨p, h, d⟩ := hd v
    rcases (saving_bound hl (hp p h) d).2 hrv with hv | hv
    · exact .inl (Finset.mem_image.mpr ⟨p, h, hv.symm⟩)
    · exact .inr ⟨_, Finset.mem_image_of_mem snap h, hv⟩
  · rintro ⟨S, hc, hd⟩
    obtain ⟨T, hST, hT⟩ := Finset.exists_superset_card_eq hc (by simpa using hk)
    let f := fun v : Fin i.1 => (v, v, (0 : ℝ))
    refine ⟨T.image f, Finset.card_image_le.trans hT.le, ?_,
      fun v => 1 - if v ∈ T then 1 else 0, fun v => ?_, ?_⟩
    · intro p hp
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
      exact .inl ⟨rfl, rfl⟩
    · by_cases h : v ∈ T
      · exact ⟨f v, Finset.mem_image_of_mem f h, .inl ⟨.nil, by simp [f, walkLength, h]⟩⟩
      obtain ⟨u, hu, ha⟩ := (hd v).resolve_left (fun hv => h (hST hv))
      exact ⟨f u, Finset.mem_image_of_mem f (hST hu),
        .inl ⟨.cons ha.symm .nil, by simp [f, unit_walk hl, h]⟩⟩
    · simp [Finset.sum_sub_distrib, hT]

private theorem weighted_iff (i : DominatingSetInstance) (hk : i.2.2 ≤ i.1) :
    MinSumMulticenterFeasible (weighted i) ↔ DominatingSetFeasible i := by
  have h := unit_budget (weighted i) i.2.2 hk (fun v => List.getD_replicate 1 v.isLt)
    (by intro e he; obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; rfl) rfl rfl
  rw [weighted_graph] at h
  exact h

/-! ### The particular drawing used by the emitter

Containment alone would not identify the coordinates used to choose the two ports.
Evaluate the two kinds of blocks in `Construction.gridInstance_isContained` explicitly.
-/

private theorem site_variable {n j r : ℕ} (hj : j < n) (hr : r < varV) :
    gridCoord n (varBase j + r) = (2 * (tileW : ℤ) * j + (varCoord r).1, (varCoord r).2) := by
  have h : varBase j + r < n * varV := by unfold varBase varV at *; omega
  rw [gridCoord, ite_eq_left h, varBase, Nat.mul_comm j varV]
  simp only [Nat.mul_add_div (show 0 < varV by decide), Nat.div_eq_of_lt hr, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private theorem site_tile {n c r : ℕ} (i : ℕ) (hc : c < 2 * n) (hr : r < tileV) :
    gridCoord n (tileBase n i c + r) =
      ((tileW : ℤ) * c + (tileCoord r).1, (tileH : ℤ) * i + (tileCoord r).2) := by
  rw [gridCoord, ite_eq_right (by unfold tileBase; omega)]
  have h : tileBase n i c + r - n * varV = tileV * (2 * n * i + c) + r := by
    rw [tileBase, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.mul_comm i, Nat.mul_comm _ tileV]
  simp only [h, Nat.mul_add_div (show 0 < tileV by decide), Nat.div_eq_of_lt hr, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div (show 0 < 2 * n by omega),
    Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc]

private theorem sites_adjacent {m n : ℕ} {bits : List Bool} {u v : ℕ}
    (h : (u, v) ∈ gridEdges m n bits) : isGridEdge (gridCoord n u) (gridCoord n v) = true := by
  rcases (mem_gridEdges_iff m n bits _).mp h with ⟨j, hj, h⟩ | ⟨i, _, c, hc, h⟩
  · simp only [varBlockEdges, List.mem_cons, List.mem_reverse, shiftEdges, List.mem_map,
      Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩
    · rw [show n * varV + 2 * j * tileV + tileV = tileBase n 0 (2 * j + 1) by
          simp [tileBase, Nat.add_mul, Nat.add_assoc],
        site_variable hj (by decide), site_tile 0 (by omega) (by decide)]
      simp only [varCoord_ports.2, tileCoord_ports.2.2.1, isGridEdge, decide_eq_true_eq,
        tileW, tileH]
      push_cast
      omega
    · rw [show n * varV + 2 * j * tileV = tileBase n 0 (2 * j) by simp [tileBase],
        site_variable hj (by decide), site_tile 0 (by omega) (by decide)]
      simp only [varCoord_ports.1, tileCoord_ports.2.2.1, isGridEdge, decide_eq_true_eq,
        tileW, tileH]
      push_cast
      omega
    · obtain ⟨hlt, hb, ha⟩ := varEdges_valid e he
      rw [site_variable hj (hlt.trans hb), site_variable hj hb]
      simpa only [isGridEdge, add_sub_add_left_eq_sub] using ha
  · rcases (mem_tileBlockEdges_iff m n i c _ _).mp h with ⟨e, he, h⟩ | ⟨hr, h⟩ | ⟨_, h⟩
    · obtain ⟨hlt, hb, ha⟩ := tileAllEdges_valid e (mem_tileAllEdges_of_config he)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [site_tile i hc (hlt.trans hb), site_tile i hc hb]
      simpa only [isGridEdge, add_sub_add_left_eq_sub] using ha
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [show tileBase n i c + tileV = tileBase n i (c + 1) by unfold tileBase; ring,
        site_tile i hc (by decide), site_tile i hr (by decide)]
      simp only [tileCoord_ports.1, tileCoord_ports.2.1, isGridEdge, decide_eq_true_eq, tileW]
      push_cast
      omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [site_tile i hc (by decide), site_tile (i + 1) hc (by decide)]
      simp only [tileCoord_ports.2.2.1, tileCoord_ports.2.2.2, isGridEdge, decide_eq_true_eq,
        tileH]
      push_cast
      omega

/-! ### Splitting each grid site into a path -/

private def level (n v : ℕ) : ℤ := (gridCoord n v).1 + (gridCoord n v).2

private def port (n u v : ℕ) : ℕ := if level n u < level n v then 3 else 0

private theorem port_cases (n u v : ℕ) : port n u v = 0 ∨ port n u v = 3 := by
  unfold port; split <;> simp

private def wire (n : ℕ) (e : ℕ × ℕ) : ℕ × ℕ :=
  (4 * e.1 + port n e.1 e.2, 4 * e.2 + port n e.2 e.1)

private def chain (v : ℕ) : List (ℕ × ℕ) :=
  [(4 * v, 4 * v + 1), (4 * v + 1, 4 * v + 2), (4 * v + 2, 4 * v + 3)]

private abbrev splitGrid (n : ℕ) (i : DominatingSetInstance) : DominatingSetInstance :=
  (4 * i.1, (List.range i.1).flatMap chain ++ i.2.1.map (wire n), i.1 + i.2.2)

private def home {N : ℕ} (x : Fin (4 * N)) : Fin N := ⟨x.val / 4, by omega⟩

private def atSite {N : ℕ} (v : Fin N) (t : Fin 4) : Fin (4 * N) :=
  ⟨4 * v.val + t.val, by omega⟩

@[simp] private theorem home_atSite {N : ℕ} (v : Fin N) (t : Fin 4) : home (atSite v t) = v := by
  ext; simp [home, atSite, Nat.mul_add_div, Nat.div_eq_of_lt t.isLt]

@[simp] private theorem slot_atSite {N : ℕ} (v : Fin N) (t : Fin 4) :
    (atSite v t).val % 4 = t.val := by simp [atSite, Nat.mod_eq_of_lt t.isLt]

private theorem mem_chain {v a b : ℕ} : (a, b) ∈ chain v ↔
    a / 4 = v ∧ b / 4 = v ∧ a % 4 + 1 = b % 4 := by
  simp only [chain, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega
  · rintro ⟨ha, hb, h⟩
    omega

private theorem mem_wire {n a b : ℕ} {es : List (ℕ × ℕ)} :
    (a, b) ∈ es.map (wire n) ↔ (a / 4, b / 4) ∈ es ∧
      a % 4 = port n (a / 4) (b / 4) ∧ b % 4 = port n (b / 4) (a / 4) := by
  constructor
  · intro h
    obtain ⟨⟨u, v⟩, he, heq⟩ := List.mem_map.mp h
    simp only [wire, Prod.mk.injEq] at heq
    have := port_cases n u v
    have := port_cases n v u
    rw [show a / 4 = u by omega, show b / 4 = v by omega]
    exact ⟨he, by omega, by omega⟩
  · rintro ⟨h, h₁, h₂⟩
    exact List.mem_map.mpr ⟨_, h, Prod.ext (by simpa [wire, ← h₁] using Nat.div_add_mod a 4)
      (by simpa [wire, ← h₂] using Nat.div_add_mod b 4)⟩

private theorem split_adj (n : ℕ) (i : DominatingSetInstance) (x y : Fin (4 * i.1)) :
    (DominatingSet.Graph (splitGrid n i)).Adj x y ↔
      (home x = home y ∧ (x.val % 4 + 1 = y.val % 4 ∨ y.val % 4 + 1 = x.val % 4)) ∨
      ((DominatingSet.Graph i).Adj (home x) (home y) ∧
        x.val % 4 = port n (home x) (home y) ∧ y.val % 4 = port n (home y) (home x)) := by
  simp only [DominatingSet.Graph, splitGrid, Karp.edgeGraph, SimpleGraph.fromRel_adj,
    List.mem_append, List.mem_flatMap, List.mem_range, mem_chain, mem_wire, home,
    ne_eq, Fin.ext_iff]
  constructor
  · rintro ⟨hne, (⟨_, _, h₁, h₂, h₃⟩ | ⟨h, h₁, h₂⟩) | (⟨_, _, h₁, h₂, h₃⟩ | ⟨h, h₁, h₂⟩)⟩
    · exact .inl ⟨h₁.trans h₂.symm, .inl h₃⟩
    · exact .inr ⟨⟨fun he => hne (by rw [he] at h₁ h₂; omega), .inl h⟩, h₁, h₂⟩
    · exact .inl ⟨h₂.trans h₁.symm, .inr h₃⟩
    · exact .inr ⟨⟨fun he => hne (by rw [he] at h₁ h₂; omega), .inr h⟩, h₂, h₁⟩
  · rintro (⟨he, h | h⟩ | ⟨⟨hne, h | h⟩, h₁, h₂⟩)
    · exact ⟨by omega, .inl (.inl ⟨_, by omega, rfl, he.symm, h⟩)⟩
    · exact ⟨by omega, .inr (.inl ⟨_, by omega, rfl, he, h⟩)⟩
    · exact ⟨by omega, .inl (.inr ⟨h, h₁, h₂⟩)⟩
    · exact ⟨by omega, .inr (.inr ⟨h, h₂, h₁⟩)⟩

private theorem split_simple {i : DominatingSetInstance} (hi : DominatingSet.WellFormed i)
    (n : ℕ) : DominatingSet.WellFormed (splitGrid n i) := by
  have hmem {a b : ℕ} (h : (a, b) ∈ (List.range i.1).flatMap chain) :
      a / 4 < i.1 ∧ a / 4 = b / 4 ∧ a % 4 + 1 = b % 4 := by
    obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp h
    obtain ⟨h₁, h₂, h₃⟩ := mem_chain.mp he
    exact ⟨h₁.symm ▸ List.mem_range.mp hv, h₁.trans h₂.symm, h₃⟩
  refine ⟨List.nodup_append.mpr ⟨List.nodup_flatMap.mpr ⟨?_, ?_⟩, hi.1.map ?_, ?_⟩, ?_⟩
  · intro v _; simp [chain]
  · apply List.nodup_range.imp
    rintro a b hab ⟨u, v⟩ hu hv
    exact hab ((mem_chain.mp hu).1.symm.trans (mem_chain.mp hv).1)
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [wire, Prod.mk.injEq] at h ⊢
    have := port_cases n a b
    have := port_cases n b a
    have := port_cases n c d
    have := port_cases n d c
    omega
  · rintro ⟨a, b⟩ ha _ hb rfl
    exact (hi.2 _ (mem_wire.mp hb).1).2.2.1 (hmem ha).2.1
  · rintro ⟨a, b⟩ h
    change (a, b) ∈ (List.range i.1).flatMap chain ++ i.2.1.map (wire n) at h
    simp only [List.mem_append, mem_wire] at h ⊢
    rcases h with h | ⟨h, _, _⟩
    · obtain ⟨h₁, h₂, h₃⟩ := hmem h
      refine ⟨by omega, by omega, by omega, ?_⟩
      rintro (hr | ⟨hr, _⟩)
      · have := hmem hr; omega
      · exact (hi.2 _ hr).2.2.1 h₂.symm
    · obtain ⟨hu, hv, hne, hn⟩ := hi.2 _ h
      dsimp only at hu hv hne hn
      refine ⟨by omega, by omega, by omega, ?_⟩
      rintro (hr | ⟨hr, _⟩)
      · exact hne (hmem hr).2.1.symm
      · exact hn hr

section
variable {n : ℕ} {i : DominatingSetInstance}

private theorem extend_cover (hs : DominatingSetFeasible i) (n : ℕ) :
    DominatingSetFeasible (splitGrid n i) := by
  classical
  obtain ⟨S, hc, hd⟩ := hs
  -- Choose both ends at a selected site. Else cover the end opposite a selected neighbor.
  let left (v : Fin i.1) := ∃ u ∈ S, (DominatingSet.Graph i).Adj u v ∧ port n v u = 0
  let pick (v : Fin i.1) := atSite v (if v ∈ S then 0 else if left v then 2 else 1)
  let T := Finset.univ.image pick ∪ S.image (fun v => atSite v 3)
  have both : ∀ u ∈ S, atSite u 0 ∈ T ∧ atSite u 3 ∈ T := by
    intro u hu
    have hp : pick u ∈ T := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))
    exact ⟨by simpa [pick, hu] using hp, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)⟩
  refine ⟨T, (Finset.card_union_le _ _).trans ?_, fun x => ?_⟩
  · exact Nat.add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans hc)
  change x ∈ T ∨ ∃ y ∈ T, (DominatingSet.Graph (splitGrid n i)).Adj y x
  let v := home x
  have localCover (t : Fin 4) (ht : atSite v t ∈ T)
      (h : t.val ≤ x.val % 4 + 1 ∧ x.val % 4 ≤ t.val + 1) :
      x ∈ T ∨ ∃ y ∈ T, (DominatingSet.Graph (splitGrid n i)).Adj y x := by
    by_cases he : t.val = x.val % 4
    · have hx : atSite v t = x := by ext; unfold atSite v home; dsimp; omega
      exact .inl (hx ▸ ht)
    refine .inr ⟨_, ht, (split_adj n i _ _).mpr (.inl ?_)⟩
    rw [home_atSite, slot_atSite]
    exact ⟨rfl, by omega⟩
  have cross (u : Fin i.1) (hu : u ∈ S) (ha : (DominatingSet.Graph i).Adj u v)
      (hp : x.val % 4 = port n v u) :
      ∃ y ∈ T, (DominatingSet.Graph (splitGrid n i)).Adj y x := by
    rcases port_cases n u v with h | h
    · refine ⟨_, (both u hu).1, (split_adj n i _ _).mpr (.inr ?_)⟩
      rw [home_atSite, slot_atSite]; exact ⟨ha, h.symm, hp⟩
    · refine ⟨_, (both u hu).2, (split_adj n i _ _).mpr (.inr ?_)⟩
      rw [home_atSite, slot_atSite]; exact ⟨ha, h.symm, hp⟩
  by_cases hv : v ∈ S
  · by_cases h : x.val % 4 ≤ 1
    · exact localCover 0 (both v hv).1 (by simp; omega)
    · exact localCover 3 (both v hv).2 (by simp; omega)
  have hp : pick v ∈ T := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  by_cases hl : left v
  · by_cases h : x.val % 4 = 0
    · obtain ⟨u, hu, ha, he⟩ := hl
      exact .inr (cross u hu ha (h.trans he.symm))
    · exact localCover 2 (by simpa [pick, hv, hl] using hp) (by simp; omega)
  · by_cases h : x.val % 4 = 3
    · obtain ⟨u, hu, ha⟩ := (hd v).resolve_left hv
      exact .inr (cross u hu ha (h.trans ((port_cases n v u).resolve_left
        (fun he => hl ⟨u, hu, ha, he⟩)).symm))
    · exact localCover 1 (by simpa [pick, hv, hl] using hp) (by simp; omega)

private theorem project_cover (hs : DominatingSetFeasible (splitGrid n i)) :
    DominatingSetFeasible i := by
  classical
  obtain ⟨T, hc, hd⟩ := hs
  -- Each path needs a local choice for its middle. A chosen end cannot cover the farther
  -- middle vertex, so every path that helps a neighbor contributes at least two choices.
  let fiber (v : Fin i.1) := T.filter fun x => home x = v
  let S := Finset.univ.filter fun v => 1 < (fiber v).card
  have near (v : Fin i.1) (t : Fin 4) :
      (∃ x ∈ fiber v, x.val % 4 ≤ t.val + 1 ∧ t.val ≤ x.val % 4 + 1) ∨
      ∃ x ∈ T, (DominatingSet.Graph i).Adj (home x) v ∧
        x.val % 4 = port n (home x) v ∧ t.val = port n v (home x) := by
    rcases hd (atSite v t) with h | ⟨x, hx, h⟩
    · exact .inl ⟨_, Finset.mem_filter.mpr ⟨h, home_atSite v t⟩, by simp⟩
    rw [split_adj, home_atSite, slot_atSite] at h
    rcases h with ⟨he, h⟩ | h
    · exact .inl ⟨x, Finset.mem_filter.mpr ⟨hx, he⟩, by omega⟩
    · exact .inr ⟨x, hx, h⟩
  have middle (v : Fin i.1) (t : Fin 4) (ht : t.val = 1 ∨ t.val = 2) :
      ∃ x ∈ fiber v, x.val % 4 ≤ t.val + 1 ∧ t.val ≤ x.val % 4 + 1 := by
    apply (near v t).resolve_right
    rintro ⟨x, _, _, _, he⟩
    have := port_cases n v (home x); omega
  have two {x : Fin (4 * i.1)} (hx : x ∈ T) (he : x.val % 4 = 0 ∨ x.val % 4 = 3) :
      home x ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.one_lt_card.mpr
      ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩, ?_⟩⟩
    rcases he with he | he
    · obtain ⟨y, hy, h⟩ := middle (home x) 2 (by decide)
      exact ⟨y, hy, fun hxy => by subst y; norm_num at h; omega⟩
    · obtain ⟨y, hy, h⟩ := middle (home x) 1 (by decide)
      exact ⟨y, hy, fun hxy => by subst y; norm_num at h; omega⟩
  refine ⟨S, ?_, fun v => ?_⟩
  · have hsum : i.1 + S.card ≤ T.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := home) (t := Finset.univ)
        (s := T) (fun _ _ => Finset.mem_univ _)]
      have he : i.1 + S.card = ∑ v : Fin i.1, (1 + if 1 < (fiber v).card then 1 else 0 : ℕ) := by
        simp [Finset.sum_add_distrib, S]
      rw [he]
      apply Finset.sum_le_sum
      intro v _
      obtain ⟨x, hx, _⟩ := middle v 1 (by decide)
      have := Finset.card_pos.mpr (show (fiber v).Nonempty from ⟨x, hx⟩)
      change _ ≤ (fiber v).card
      split <;> omega
    exact Nat.le_of_add_le_add_left (hsum.trans hc)
  · have external {t : Fin 4} (h : ∃ x ∈ T, (DominatingSet.Graph i).Adj (home x) v ∧
        x.val % 4 = port n (home x) v ∧ t.val = port n v (home x)) :
        ∃ u ∈ S, (DominatingSet.Graph i).Adj u v := by
      obtain ⟨x, hx, ha, he, _⟩ := h
      exact ⟨_, two hx (by rw [he]; exact port_cases ..), ha⟩
    rcases near v 0 with ⟨x, hx, h⟩ | h
    · rcases near v 3 with ⟨y, hy, h'⟩ | h'
      · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.one_lt_card.mpr
          ⟨x, hx, y, hy, by intro he; subst y; norm_num at h h'; omega⟩⟩)
      · exact .inr (external h')
    · exact .inr (external h)

end

/-! ### Unit lattice segments do not cross

The only lattice points at coordinatewise distance less than one from a point of a unit
segment are its endpoints or a subset of them. An interior point is near both endpoints,
so any other unit segment through it would have to be the same edge.
-/

private def plane (z : ℤ × ℤ) : ℝ × ℝ := (z.1, z.2)

private def nearPoint (p : ℝ × ℝ) (z : ℤ × ℤ) : Prop :=
  ((z.1 : ℝ) - 1 < p.1 ∧ p.1 < z.1 + (1 : ℝ)) ∧
  ((z.2 : ℝ) - 1 < p.2 ∧ p.2 < z.2 + (1 : ℝ))

private theorem near_ends {a b : ℤ} {p t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hp : p = a + t * ((b : ℝ) - a)) (h : (a - b).natAbs ≤ 1) :
    ((a : ℝ) - 1 < p ∧ p < a + (1 : ℝ)) ∧ ((b : ℝ) - 1 < p ∧ p < b + (1 : ℝ)) := by
  have : b = a ∨ b = a + 1 ∨ b = a - 1 := by omega
  rcases this with rfl | rfl | rfl <;> push_cast at * <;> constructor <;> constructor <;> linarith

private theorem between_ends {a b z : ℤ} {p t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hp : p = a + t * ((b : ℝ) - a)) (hz : (z : ℝ) - 1 < p ∧ p < z + (1 : ℝ)) :
    (a ≤ z ∧ z ≤ b) ∨ (b ≤ z ∧ z ≤ a) := by
  rcases le_total (a : ℝ) b with h | h
  · have h₁ := mul_nonneg ht (sub_nonneg.mpr h)
    have h₂ := mul_le_of_le_one_left (sub_nonneg.mpr h) ht'
    have h₃ : a < z + 1 := by exact_mod_cast (show (a : ℝ) < z + (1 : ℝ) by linarith)
    have h₄ : z - 1 < b := by exact_mod_cast (show (z : ℝ) - 1 < b by linarith)
    omega
  · have h₁ := mul_nonneg ht (sub_nonneg.mpr h)
    have h₂ := mul_le_of_le_one_left (sub_nonneg.mpr h) ht'
    have h₃ : b < z + 1 := by exact_mod_cast (show (b : ℝ) < z + (1 : ℝ) by linarith)
    have h₄ : z - 1 < a := by exact_mod_cast (show (z : ℝ) - 1 < a by linarith)
    omega

private theorem near_endpoint {a b z : ℤ × ℤ} {p : ℝ × ℝ} (he : isGridEdge a b = true)
    (h : p ∈ SimpleGraph.Segment (plane a) (plane b)) (hz : nearPoint p z) : z = a ∨ z = b := by
  obtain ⟨t, ht, ht', h₁, h₂⟩ := h
  have hx := between_ends ht ht' (a := a.1) (b := b.1) h₁ hz.1
  have hy := between_ends ht ht' (a := a.2) (b := b.2) h₂ hz.2
  simp only [isGridEdge, decide_eq_true_eq] at he
  rw [Prod.ext_iff, Prod.ext_iff]
  omega

private theorem grid_planar {V : Type} {G : SimpleGraph V} (f : V → ℤ × ℤ)
    (hf : Function.Injective f) (he : ∀ {a b}, G.Adj a b → isGridEdge (f a) (f b) = true) :
    G.IsPlanar := by
  have hi : Function.Injective (plane ∘ f) := by
    intro a b h
    apply hf
    simpa [plane, Prod.ext_iff] using h
  refine .inr ⟨_, hi, fun _ _ h => hi.ne h.ne, ?_⟩
  intro a b c d hab hcd hn p hp
  have first (h : p ∈ SimpleGraph.Segment (plane (f a)) (plane (f b))) :
      p = plane (f a) ∨ p = plane (f b) := by
    obtain ⟨t, ht, ht', h₁, h₂⟩ := h
    rcases ht.eq_or_lt with h | h
    · subst t; left; exact Prod.ext (by simpa using h₁) (by simpa using h₂)
    rcases ht'.eq_or_lt with h' | h'
    · subst t; right; exact Prod.ext (by simpa using h₁) (by simpa using h₂)
    have hs := he hab
    simp only [isGridEdge, decide_eq_true_eq] at hs
    have hx := near_ends h h' (a := (f a).1) (b := (f b).1) h₁ (by omega)
    have hy := near_ends h h' (a := (f a).2) (b := (f b).2) h₂ (by omega)
    have ha := near_endpoint (he hcd) (z := f a) hp.2 ⟨hx.1, hy.1⟩
    have hb := near_endpoint (he hcd) (z := f b) hp.2 ⟨hx.2, hy.2⟩
    simp only [hf.eq_iff] at ha hb
    exfalso
    apply hn
    rcases ha with rfl | rfl <;> rcases hb with h | h <;>
      first | exact (hab.ne h.symm).elim | exact h ▸ rfl | rw [h, Set.pair_comm]
  obtain ⟨h, h'⟩ := hp
  have h₀ := first h
  refine ⟨h₀, ?_⟩
  rcases h₀ with rfl | rfl
  · exact (near_endpoint (he hcd) (z := f a) h' (by simp [nearPoint, plane])).imp
      (congrArg plane) (congrArg plane)
  · exact (near_endpoint (he hcd) (z := f b) h' (by simp [nearPoint, plane])).imp
      (congrArg plane) (congrArg plane)

/-! ### The drawing and the degree bound

The difference of the original coordinates determines a row. In a row their sum has
fixed parity, so successive sites are at least six units apart after scaling. Each grid
wire now runs vertically for one unit, between the ends of two horizontal paths.
-/

private def loc {N : ℕ} (n : ℕ) (x : Fin (4 * N)) : ℤ × ℤ :=
  (3 * level n (home x) + (x.val % 4 : ℕ),
    (gridCoord n (home x)).1 - (gridCoord n (home x)).2)

private theorem loc_injective {N : ℕ} (n : ℕ) : Function.Injective (loc (N := N) n) := by
  intro x y h
  simp only [loc, level, Prod.mk.injEq] at h
  have he : gridCoord n (home x) = gridCoord n (home y) := Prod.ext (by omega) (by omega)
  have hh := gridCoord_injective n he
  rw [he] at h
  change x.val / 4 = y.val / 4 at hh
  omega

private def neighbors (z : ℤ × ℤ) (t : ℕ) : Finset (ℤ × ℤ) :=
  {if t = 3 then (z.1 - 1, z.2) else (z.1 + 1, z.2),
    if t = 0 ∨ t = 3 then (z.1, z.2 - 1) else (z.1 - 1, z.2), (z.1, z.2 + 1)}

private theorem loc_step {n : ℕ} {i : DominatingSetInstance}
    (hg : ∀ e ∈ i.2.1, isGridEdge (gridCoord n e.1) (gridCoord n e.2) = true)
    {x y : Fin (4 * i.1)} (h : (DominatingSet.Graph (splitGrid n i)).Adj x y) :
    isGridEdge (loc n x) (loc n y) = true ∧ loc n y ∈ neighbors (loc n x) (x.val % 4) := by
  rcases (split_adj n i x y).mp h with ⟨he, h⟩ | ⟨ha, hx, hy⟩
  · simp only [neighbors, loc, he, isGridEdge, decide_eq_true_eq, Finset.mem_insert,
      Finset.mem_singleton]
    split_ifs <;> simp only [Prod.mk.injEq, and_true] <;> omega
  · have he : isGridEdge (gridCoord n (home x)) (gridCoord n (home y)) = true := by
      rcases ha.2 with h | h
      · exact hg _ h
      · have hr := hg _ h
        simp only [isGridEdge, decide_eq_true_eq] at hr ⊢
        omega
    simp only [isGridEdge, decide_eq_true_eq] at he
    have step : (loc n x).1 = (loc n y).1 ∧ ((loc n x).2 - (loc n y).2).natAbs = 1 ∧
        (x.val % 4 = 0 ∨ x.val % 4 = 3) := by
      by_cases hxy : level n (home x) < level n (home y) <;>
        by_cases hyx : level n (home y) < level n (home x) <;>
        simp only [port, hxy, hyx, ↓reduceIte] at hx hy <;>
        simp only [loc, level] at hxy hyx ⊢ <;> omega
    simp only [neighbors, isGridEdge, decide_eq_true_eq, step.2.2, ↓reduceIte,
      Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    omega

open Classical in
private theorem split_geometry {n : ℕ} {i : DominatingSetInstance}
    (hg : ∀ e ∈ i.2.1, isGridEdge (gridCoord n e.1) (gridCoord n e.2) = true) :
    (DominatingSet.Graph (splitGrid n i)).IsPlanar ∧
      ∀ v, (DominatingSet.Graph (splitGrid n i)).degree v ≤ 3 := by
  refine ⟨grid_planar (loc n) (loc_injective n) (fun h => (loc_step hg h).1), fun v => ?_⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (Finset.card_le_card_of_injOn (t := neighbors (loc n v) (v.val % 4)) (loc n) ?_
    (loc_injective n).injOn).trans Finset.card_le_three
  intro x hx
  exact (loc_step hg ((SimpleGraph.mem_neighborFinset _ _ _).mp hx)).2

private theorem target_wf {n : ℕ} {i : DominatingSetInstance}
    (hi : DominatingSetPartialGrid.WellFormed i)
    (hg : ∀ e ∈ i.2.1, isGridEdge (gridCoord n e.1) (gridCoord n e.2) = true) :
    WellFormed (weighted (splitGrid n i)) := by
  let j := splitGrid n i
  have hs := split_simple hi.1 n
  have hp : 0 < j.2.2 ∧ j.2.2 < j.1 := by
    dsimp [j, splitGrid]; have := hi.2.1; have := hi.2.2.1; omega
  have hgeom := split_geometry hg
  refine ⟨⟨⟨?_, ?_⟩, List.length_replicate, hp.1, hp.2.le, Nat.sub_pos_of_lt hp.2,
    Nat.zero_lt_one⟩, ?_, ?_, ?_⟩
  · simpa [weighted, Function.comp_def] using hs.1
  · intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    simpa [weighted, Function.comp_def] using hs.2 a ha
  · exact fun _ h => (List.mem_replicate.mp h).2
  · intro e he; obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; rfl
  · rw [weighted_graph]; exact hgeom

/-! ### Polynomial time on the dense input

Only the sum of the grid coordinates is needed to choose a port. Shift this sum by six
so that the variable row, too, can be handled entirely by binary natural arithmetic.
-/

section
variable {α : Type} [BitstringEncoding α] {n u v : α → ℕ}

private theorem table_poly (hu : PolyRaw u) (g : ℕ → ℕ) (k : ℕ) (hk : ∀ a, u a < k) :
    PolyRaw (fun a => g (u a)) := by
  suffices h : ∀ m, PolyRaw (fun a => if u a < m then g (u a) else 0) from
    (h k).congr fun a => by rw [ite_eq_left (hk a)]
  intro m
  induction m with
  | zero => simpa using (PolyRaw.const (α := α) 0 (β := ℕ))
  | succ m ih =>
    refine (PolyRaw.ite ((hu.pair (.const m)).comp .natEq) (.const (g m)) ih).congr ?_
    intro a
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega | congr 1; omega

private theorem level_ge (n v : ℕ) : -6 ≤ level n v := by
  simp only [level, gridCoord]
  split
  · have h := varCoord_bounds ⟨v % varV, Nat.mod_lt _ (by decide)⟩
    have := Int.natCast_nonneg (v / varV)
    dsimp only [tileW] at h ⊢; omega
  · have h := tileCoord_bounds ⟨(v - n * varV) % tileV, Nat.mod_lt _ (by decide)⟩
    have := Int.natCast_nonneg ((v - n * varV) / tileV / (2 * n))
    dsimp only [tileW, tileH] at h ⊢; omega

private theorem level_poly (hn : PolyRaw n) (hv : PolyRaw v) :
    PolyRaw (fun a => (level (n a) (v a) + 6).toNat) := by
  have md : PolyRaw (fun p : ℕ × ℕ => p.1 % p.2) := BinaryNatArith.natMod_raw
  have hbase := hn.natMul (.const varV)
  have hvar := table_poly ((hv.pair (.const varV)).comp md)
    (fun r => ((varCoord r).1 + (varCoord r).2 + 6).toNat) varV
    (fun a => Nat.mod_lt _ (by dsimp; decide))
  have hsub := hv.natSub hbase
  have ht := hsub.natDiv (.const tileV)
  have hw := (PolyRaw.const 2).natMul hn
  have htile := table_poly ((hsub.pair (.const tileV)).comp md)
    (fun r => ((tileCoord r).1 + (tileCoord r).2 + 6).toNat) tileV
    (fun a => Nat.mod_lt _ (by dsimp; decide))
  refine (PolyRaw.ite ((hv.pair hbase).comp .natLt)
    (((PolyRaw.const (2 * tileW)).natMul (hv.natDiv (.const varV))).natAdd hvar)
    ((((PolyRaw.const tileW).natMul ((ht.pair hw).comp md)).natAdd
      ((PolyRaw.const tileH).natMul (ht.natDiv hw))).natAdd htile)).congr ?_
  intro a
  simp only [decide_eq_true_eq, level, gridCoord]
  split
  · have h := varCoord_bounds ⟨v a % varV, Nat.mod_lt _ (by decide)⟩
    dsimp only [tileW] at h ⊢; omega
  · have h := tileCoord_bounds ⟨(v a - n a * varV) % tileV, Nat.mod_lt _ (by decide)⟩
    dsimp only [tileW, tileH] at h ⊢; omega

private theorem port_poly (hn : PolyRaw n) (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw (fun a => port (n a) (u a) (v a)) := by
  refine (PolyRaw.ite (((level_poly hn hu).pair (level_poly hn hv)).comp .natLt)
    (.const 3) (.const 0)).congr ?_
  intro a
  have := level_ge (n a) (u a)
  have := level_ge (n a) (v a)
  simp only [decide_eq_true_eq, port]
  split_ifs <;> omega

end

private def source (w : List Bool) : DominatingSetInstance :=
  if (decodeCNF w).isEmpty then trivialYesInstance
  else gridInstance (decodeCNF w).length (w.length / 2) (paddedBits (w.length / 2) (decodeCNF w))

private theorem source_poly : PolyRaw source := by
  have hc : PolyCanonical DominatingSetInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat)
  have hd : FrameLoop.PolyDecodable DominatingSetInstance := by
    exact FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_prod
      (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
        FrameLoop.polyDecodable_nat)) FrameLoop.polyDecodable_nat)
  refine (PolyRaw.of_bits ((isPolyTime_padDense.comp isPolyTime_emitGrid).comp
    (PolyRaw.decodeElim hc hd PolyRaw.id trivialYesInstance))).congr ?_
  intro w
  have he : emitGrid (padDense w) = bitEncode (source w) := by
    by_cases h : (decodeCNF w).isEmpty = true
    · simp only [source, padDense, h, ↓reduceIte]; rfl
    · obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length (w := w) (by simpa using h)
      simp only [source, padDense, h, Bool.false_eq_true, ↓reduceIte, emitGrid,
        parseHeader_padded hn hm]
  simp [he, bitDecode_bitEncode]

private theorem clause_count (w : List Bool) (cur : Clause) :
    (decodeAux w cur).length ≤ w.length := by
  induction w, cur using decodeAux.induct <;> simp only [decodeAux, List.length_cons,
    List.length_nil] <;> omega

private theorem size_bound (w : List Bool) :
    (source w).1 ≤ 1 + (w.length * varV + w.length * (2 * w.length) * tileV) := by
  unfold source
  split
  · simp [trivialYesInstance]
  · refine le_trans ?_ (Nat.le_add_left _ _)
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (clause_count w [])
        (Nat.mul_le_mul_left _ (Nat.div_le_self _ _))))

private def output (w : List Bool) : MinSumMulticenterInstance :=
  weighted (splitGrid (w.length / 2) (source w))

open Polynomial in
private theorem ranges_poly (c : ℕ) :
    PolyRaw (fun w : List Bool => List.range (c * (source w).1)) := by
  refine PolyRaw.range ((PolyRaw.const c).natMul (source_poly.comp .fst))
    (C c * (1 + (X * C varV + X * (C 2 * X) * C tileV))) ?_
  intro w
  simp only [eval_mul, eval_C, eval_add, eval_one, eval_X]
  have h := PolyRaw.length_le_encode_list w
  exact Nat.mul_le_mul_left _ ((size_bound w).trans (Nat.add_le_add_left
    (Nat.add_le_add (Nat.mul_le_mul_right _ h)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul h (Nat.mul_le_mul_left _ h)))) _))

private theorem chain_poly : PolyRaw chain := by
  have h : PolyRaw (fun v : ℕ => 4 * v) := (PolyRaw.const 4).natMul .id
  have h' := fun k : ℕ => h.natAdd (.const k)
  exact (h.pair (h' 1)).cons (((h' 1).pair (h' 2)).cons (((h' 2).pair (h' 3)).singleton))

private theorem output_poly : PolyRaw output := by
  have hN : PolyRaw (fun w => 4 * (source w).1) := (PolyRaw.const 4).natMul (source_poly.comp .fst)
  have hK : PolyRaw (fun w => (source w).1 + (source w).2.2) :=
    (source_poly.comp .fst).natAdd (source_poly.comp .snd_snd)
  have hweights : PolyRaw (fun w => List.replicate (4 * (source w).1) (1 : ℕ)) := by
    refine (PolyRaw.listMap (f := fun _ _ => (1 : ℕ)) (ranges_poly 4) (.const 1)).congr ?_
    intro w; simp [List.map_const']
  have hr : PolyRaw (fun w => List.range (source w).1) := by simpa using ranges_poly 1
  have hc := PolyRaw.listFlatMap (f := fun _ => chain) hr (PolyRaw.snd.comp chain_poly)
  have he : PolyRaw (fun w => (source w).2.1) := source_poly.comp .snd_fst
  have hw : PolyRaw (fun w => (source w).2.1.map (wire (w.length / 2))) := by
    apply PolyRaw.listMap (f := fun w => wire (w.length / 2)) he
    have hn : PolyRaw (fun p : List Bool × (ℕ × ℕ) => p.1.length / 2) :=
      (PolyRaw.fst.comp .length).natDiv (.const 2)
    have hu : PolyRaw (fun p : List Bool × (ℕ × ℕ) => p.2.1) := .snd_fst
    have hv : PolyRaw (fun p : List Bool × (ℕ × ℕ) => p.2.2) := .snd_snd
    exact (((PolyRaw.const 4).natMul hu).natAdd (port_poly hn hu hv)).pair
      (((PolyRaw.const 4).natMul hv).natAdd (port_poly hn hv hu))
  have hlen := PolyRaw.listMap (f := fun _ e => (e.1, e.2, (1 : ℕ))) (hc.append hw)
    (PolyRaw.snd_fst.pair (PolyRaw.snd_snd.pair (.const 1)))
  exact hN.pair (hlen.pair (hweights.pair (hK.pair ((hN.natSub hK).pair (.const 1)))))

private theorem source_spec (w : List Bool) :
    DominatingSetPartialGrid.WellFormed (source w) ∧
    (∀ e ∈ (source w).2.1,
      isGridEdge (gridCoord (w.length / 2) e.1) (gridCoord (w.length / 2) e.2) = true) ∧
    (DominatingSetFeasible (source w) ↔ ∃ a, cnfSat (decodeCNF w) a) := by
  by_cases h : decodeCNF w = []
  · simp only [source, h, List.isEmpty_nil, ↓reduceIte]
    exact ⟨trivialYes_wellFormed, by simp [trivialYesInstance],
      fun _ => ⟨[], fun _ hc => by simp at hc⟩, fun _ => trivialYes_feasible⟩
  · have he : (decodeCNF w).isEmpty = false := by simp [h]
    obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length he
    simp only [source, he, Bool.false_eq_true, ↓reduceIte]
    exact ⟨gridInstance_wellFormed hm hn _, fun _ ha => sites_adjacent ha,
      gridInstance_feasible_iff hm hn (decodeCNF_clause_length_le w)⟩

private theorem dense_reduction : PolyManyOneRed denseSatDec
    minSumMulticenterUnitPlanarMaxDegreeThreeDec := by
  refine ⟨fun w => bitEncode (output w), output_poly.isPolyTime.comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun w => ?_⟩
  obtain ⟨hw, hg, hs⟩ := source_spec w
  have hk : (splitGrid (w.length / 2) (source w)).2.2 ≤
      (splitGrid (w.length / 2) (source w)).1 := by
    have := hw.2.2.1
    dsimp only [splitGrid]; omega
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, minSumMulticenterUnitPlanarMaxDegreeThreeDec, output,
    bitDecode_bitEncode, decide_eq_true_eq, weighted_iff _ hk, target_wf hw hg, true_and]
  exact hs.symm.trans ⟨fun h => extend_cover h _, project_cover⟩

/-- **SAT reduces to MIN-SUM MULTICENTER with unit weights and lengths on planar graphs of maximum
degree 3.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND51], comment; Kariv and Hakimi
(1979). -/
public theorem satDec_polyManyOneRed_minSumMulticenterUnitPlanarMaxDegreeThree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minSumMulticenterUnitPlanarMaxDegreeThreeDec :=
  (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans dense_reduction

end MetaMathlibExt.Complexity.NPComplete.MinSumMulticenterUnitPlanarMaxDegreeThree
