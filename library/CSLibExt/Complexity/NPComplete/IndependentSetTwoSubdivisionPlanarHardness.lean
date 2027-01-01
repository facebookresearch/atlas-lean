/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentSetTwoSubdivisionPlanarDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

/-!
# SAT reduces to independent set on planar 2-subdivisions

A row of tiles tests one clause. A pair of columns per variable carries the two possible
literal values. Picking one vertex in each of the two triangles in a tile forces a corner,
which transmits both a vertical and a horizontal implication. One missing edge lets a true
literal start the horizontal signal. Finally each edge becomes a path of length three.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetTwoSubdivisionPlanar

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity Cslib.Complexity.DenseSAT Cslib.Complexity.PolynomialEncoding
open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance Graph
  TriangleFreeIndependentSetFeasible)
open MinimumCutLinearArrangementTwoSubdivisionPlanar (twoSubdivisionEdges)
open DominatingSetPartialGrid.Construction DominatingSetPartialGrid.PadDense
open Finset

private abbrev Edge := ℕ × ℕ

private def Simple (m : ℕ) (es : List Edge) : Prop :=
  es.Nodup ∧ ∀ e ∈ es, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es

private def Free (es : List Edge) (s : ℕ → ℕ) : Prop :=
  ∀ e ∈ es, s e.1 + s e.2 ≤ 1

private def Picks (m : ℕ) (es : List Edge) (k : ℕ) : Prop :=
  ∃ s : ℕ → ℕ, (∀ i, s i ≤ 1) ∧ Free es s ∧ k ≤ ∑ i ∈ range m, s i

private def splitGraph (m : ℕ) (es : List Edge) (k : ℕ) : TriangleFreeIndependentSetInstance :=
  (m + 2 * es.length, twoSubdivisionEdges m es, k + es.length)

private theorem split_append (m : ℕ) (es : List Edge) (e : Edge) :
    twoSubdivisionEdges m (es ++ [e]) = twoSubdivisionEdges m es ++
      [(e.1, m + 2 * es.length), (m + 2 * es.length, m + 2 * es.length + 1),
        (m + 2 * es.length + 1, e.2)] := by
  simp [twoSubdivisionEdges, List.zipIdx_append]

private theorem simple_split {m : ℕ} {es : List Edge}
    (h : ∀ e ∈ es, e.1 < m ∧ e.2 < m) :
    Simple (m + 2 * es.length) (twoSubdivisionEdges m es) := by
  induction es using List.reverseRecOn with
  | nil => simp [Simple, twoSubdivisionEdges]
  | append_singleton es e ih =>
    obtain ⟨hu, hv⟩ := h e (by simp)
    obtain ⟨hd, hb⟩ := ih fun f hf => h f (by simp [hf])
    have absent (x y : ℕ) (hxy : m + 2 * es.length ≤ x ∨ m + 2 * es.length ≤ y) :
        (x, y) ∉ twoSubdivisionEdges m es := by
      intro hf
      obtain ⟨hx, hy, -⟩ := hb _ hf
      dsimp at hx hy
      omega
    rw [split_append]
    constructor
    · rw [List.nodup_append]
      refine ⟨hd, by simp; omega, ?_⟩
      intro f hf g hg heq
      subst g
      obtain ⟨hx, hy, -⟩ := hb _ hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> dsimp at hx hy <;> omega
    · intro f hf
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | rfl | rfl | rfl
      · obtain ⟨hx, hy, hn, hr⟩ := hb _ hf
        simp [hr]; omega
      all_goals
        simp only [List.length_append, List.length_cons, List.length_nil, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or]
        exact ⟨by omega, by omega, by omega, absent _ _ (by omega), by omega⟩

private theorem feasible_iff {m k : ℕ} {es : List Edge} (h : Simple m es) :
    TriangleFreeIndependentSetFeasible (m, es, k) ↔ Picks m es k := by
  classical
  constructor
  · rintro ⟨t, hk, ht⟩
    let s := fun i => if i ∈ t.image Fin.val then 1 else 0
    refine ⟨s, fun i => by unfold s; split <;> omega, ?_, ?_⟩
    · intro e he
      obtain ⟨_, _, hn, _⟩ := h.2 _ he
      unfold s
      split_ifs with ha hb <;> try omega
      obtain ⟨a, ha, ha'⟩ := mem_image.mp ha
      obtain ⟨b, hb, hb'⟩ := mem_image.mp hb
      have hab : a ≠ b := fun hab => hn (ha'.symm.trans ((congrArg Fin.val hab).trans hb'))
      rw [SimpleGraph.isIndepSet_iff] at ht
      exact (ht ha hb hab
        ⟨hab, Or.inl (by simpa [ha', hb'] using he)⟩).elim
    · have sub : t.image Fin.val ⊆ range m := by
        intro x hx
        obtain ⟨a, _, rfl⟩ := mem_image.mp hx
        exact mem_range.mpr a.isLt
      unfold s
      rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr sub,
        card_image_of_injective _ Fin.val_injective, Nat.cast_id]
      exact hk
  · rintro ⟨s, hs, hf, hk⟩
    refine ⟨univ.filter (fun a : Fin m => s a = 1), ?_, ?_⟩
    · rw [← Fin.sum_univ_eq_sum_range] at hk
      refine hk.trans (le_of_eq ?_)
      have he (a : Fin m) : s a = if s a = 1 then 1 else 0 := by have := hs a; split <;> omega
      exact (sum_congr rfl (fun a _ => he a)).trans (by simp [sum_boole])
    · rw [SimpleGraph.isIndepSet_iff]
      intro a ha b hb _ hab
      have ha' := (mem_filter.mp ha).2
      have hb' := (mem_filter.mp hb).2
      rcases hab.2 with he | he
      · have := hf (a.val, b.val) he
        dsimp at this
        omega
      · have := hf (b.val, a.val) he
        dsimp at this
        omega

-- If both old endpoints were picked, neither new vertex was picked, so deleting
-- the first endpoint costs no more than the missing contribution of the new pair.
private theorem split_step {m k u v : ℕ} {es : List Edge} (hu : u < m) (hv : v < m)
    (hb : ∀ e ∈ es, e.1 < m ∧ e.2 < m) :
    Picks (m + 2) (es ++ [(u, m), (m, m + 1), (m + 1, v)]) (k + 1) ↔
      Picks m (es ++ [(u, v)]) k := by
  simp only [Picks, Free, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true, sum_range_succ]
  constructor
  · rintro ⟨s, hs, ⟨he, h₁, h₂, h₃⟩, hk⟩
    let d := s u + s v - 1
    let t := fun i => s i - if u = i then d else 0
    have ht (i : ℕ) : t i ≤ s i := Nat.sub_le ..
    refine ⟨t, fun i => (ht i).trans (hs i), ⟨fun e h => (Nat.add_le_add (ht _) (ht _)).trans
      (he e h), (Nat.add_le_add_left (ht v) _).trans ?_⟩, ?_⟩
    · have := hs v
      simp [t, d]
      omega
    · have hc : (∑ i ∈ range m, t i) + d = ∑ i ∈ range m, s i := by
        conv_lhs => rhs; rw [← sum_ite_eq_of_mem (range m) u (fun _ => d) (mem_range.mpr hu)]
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        have := hs v
        unfold t d
        split
        · subst i; omega
        · omega
      have := hs u
      have := hs v
      unfold d at hc
      omega
  · rintro ⟨s, hs, ⟨he, huv⟩, hk⟩
    let t := fun i => if i < m then s i else if i = m then 1 - s u else s u
    have ht (i) (hi : i < m) : t i = s i := by simp [t, hi]
    have hm : t m = 1 - s u := by simp [t]
    have hm' : t (m + 1) = s u := by simp [t]
    have := hs u
    refine ⟨t, fun i => by unfold t; split_ifs <;> first | exact hs _ | omega,
      ⟨?_, ?_⟩, ?_⟩
    · intro e h
      rw [ht _ (hb _ h).1, ht _ (hb _ h).2]
      exact he e h
    · rw [ht _ hu, ht _ hv, hm, hm']
      omega
    · rw [hm, hm', sum_congr (s₂ := range m) rfl (fun i hi => ht i (mem_range.mp hi))]
      change k + 1 ≤ (∑ i ∈ range m, s i) + (1 - s u) + s u
      omega

private theorem split_picks {m : ℕ} {es : List Edge} (k : ℕ)
    (hb : ∀ e ∈ es, e.1 < m ∧ e.2 < m) (fs : List Edge)
    (hf : ∀ e ∈ fs, e.1 < m ∧ e.2 < m) :
    Picks (m + 2 * es.length) (fs ++ twoSubdivisionEdges m es) (k + es.length) ↔
      Picks m (fs ++ es) k := by
  induction es using List.reverseRecOn generalizing fs with
  | nil => simp [twoSubdivisionEdges]
  | append_singleton es e ih =>
    obtain ⟨hu, hv⟩ := hb e (by simp)
    have hs : ∀ f ∈ es, f.1 < m ∧ f.2 < m := fun f h => hb f (by simp [h])
    have ht := simple_split hs
    rw [split_append, ← List.append_assoc, List.length_append, List.length_singleton,
      Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_assoc, split_step (by omega) (by omega)]
    · have aux := ih hs (fs ++ [e]) (List.forall_mem_append.mpr ⟨hf, by
        intro f h; rw [List.mem_singleton.mp h]; exact ⟨hu, hv⟩⟩)
      simpa only [Picks, Free, List.forall_mem_append, and_assoc, and_left_comm, and_comm] using aux
    · intro f h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨h₁, h₂⟩ := hf f h
        omega
      · obtain ⟨h₁, h₂, -⟩ := ht.2 f h
        exact ⟨h₁, h₂⟩

/-! ### Laying out the tiles -/

-- Slots 0,1,2 and 3,4,5 are the two triangles, with inner vertices 2,5.
-- Slots 6,7,8,9 face west, east, north, south. Port 16 or 18 is in the next
-- column, and port 28 is in the next row.
private def core : List Edge :=
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (2, 5),
   (0, 8), (1, 8), (3, 6), (1, 7), (4, 7)]

private def table (hit down right gate : Bool) : List Edge :=
  core ++ (if hit then [] else [(0, 6)]) ++
    (if down then [(3, 9), (4, 9), (9, 28)] else []) ++
    (if right then [(7, 16)] else []) ++ (if gate then [(8, 18)] else [])

private def patterns := table false true true true

private def vertex (w i j r : ℕ) := (i * w + j) * 10 + r

private def place (w i j : ℕ) (e : Edge) : Edge :=
  (vertex w i j e.1, vertex w i j (if e.2 = 28 then w * 10 + 8 else e.2))

private def switches (m w : ℕ) (b : List Bool) (i j : ℕ) :=
  table (b.getD (i * w + j) false) (decide (i + 1 < m)) (decide (j + 1 < w))
    (decide (i = 0) && decide (j % 2 = 0))

private def block (m w : ℕ) (b : List Bool) (i j : ℕ) : List Edge :=
  (switches m w b i j).map (place w i j)

private def edges (m w : ℕ) (b : List Bool) : List Edge :=
  (List.range m).flatMap fun i => (List.range w).flatMap (block m w b i)

private theorem table_spec : ∀ hit down right gate : Bool,
    (table hit down right gate).Nodup ∧ ∀ e ∈ table hit down right gate,
      e ∈ patterns ∧ e.1 < 10 ∧ e.1 < e.2 ∧
      (e.2 < 10 ∨ (e.2 = 28 ∧ down) ∨ (e.2 = 16 ∧ right) ∨ (e.2 = 18 ∧ gate)) := by
  intro hit down right gate
  let ok := fun e : Edge => decide (e ∈ patterns ∧ e.1 < 10 ∧ e.1 < e.2 ∧
    (e.2 < 10 ∨ (e.2 = 28 ∧ down) ∨ (e.2 = 16 ∧ right) ∨ (e.2 = 18 ∧ gate)))
  have h : (table hit down right gate).Nodup ∧ (table hit down right gate).all ok = true := by
    unfold ok
    cases hit <;> cases down <;> cases right <;> cases gate <;> decide +kernel
  simpa only [ok, List.all_eq_true, decide_eq_true_eq] using h

private theorem cell_lt {w i j m : ℕ} (hi : i < m) (hj : j < w) : i * w + j < m * w := by
  have h := Nat.mul_le_mul_right w hi
  rw [Nat.succ_mul] at h
  omega

private theorem block_spec {m n i j : ℕ} {b : List Bool} (hi : i < m) (hj : j < 2 * n)
    {e : Edge} (he : e ∈ block m (2 * n) b i j) :
    vertex (2 * n) i j 0 ≤ e.1 ∧ e.1 < vertex (2 * n) i j 10 ∧ e.1 < e.2 ∧
      e.2 < m * (2 * n) * 10 := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
  obtain ⟨_, h₁, h₂, h₃⟩ := (table_spec _ _ _ _).2 f (show f ∈ table _ _ _ _ from hf)
  have hc := cell_lt hi hj
  simp only [decide_eq_true_eq, Bool.and_eq_true] at h₃
  simp only [place, vertex]
  rcases h₃ with h | ⟨h, hd⟩ | ⟨h, hr⟩ | ⟨h, _, hg⟩
  · split <;> omega
  · have hc' := cell_lt hd hj
    rw [Nat.succ_mul] at hc'
    split <;> omega
  · have hc' := cell_lt hi hr
    split <;> omega
  · have hc' := cell_lt hi (show j + 1 < 2 * n by omega)
    split <;> omega

private theorem edges_simple {m n : ℕ} (hn : 0 < n) (b : List Bool) :
    Simple (m * (2 * n) * 10) (edges m (2 * n) b) := by
  have bound (e) (he : e ∈ edges m (2 * n) b) : e.1 < e.2 ∧ e.2 < m * (2 * n) * 10 := by
    obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp he
    obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp h
    exact (block_spec (List.mem_range.mp hi) (List.mem_range.mp hj) h).2.2
  have clash {i j x y : ℕ} (hi : i < m) (hj : j < 2 * n) (hx : x < m) (hy : y < 2 * n)
      {e : Edge} (a : e ∈ block m (2 * n) b i j) (c : e ∈ block m (2 * n) b x y) :
      i * (2 * n) + j = x * (2 * n) + y := by
    obtain ⟨a₁, a₂, -⟩ := block_spec hi hj a
    obtain ⟨c₁, c₂, -⟩ := block_spec hx hy c
    unfold vertex at *
    omega
  constructor
  · refine List.nodup_flatMap.mpr ⟨?_, List.pairwise_lt_range.imp_of_mem ?_⟩
    · intro i hi
      refine List.nodup_flatMap.mpr ⟨?_, List.pairwise_lt_range.imp_of_mem ?_⟩
      · intro j hj
        unfold block switches
        apply (List.nodup_map_iff_inj_on (table_spec _ _ _ _).1).mpr
        intro a ha c hc h
        obtain ⟨_, _, _, ha'⟩ := (table_spec _ _ _ _).2 a ha
        obtain ⟨_, _, _, hc'⟩ := (table_spec _ _ _ _).2 c hc
        simp only [place, vertex, Prod.mk.injEq, Nat.add_left_cancel_iff] at h
        apply Prod.ext h.1
        split_ifs at h <;> omega
      · intro j y hj hy hlt e a c
        have := clash (List.mem_range.mp hi) (List.mem_range.mp hj) (List.mem_range.mp hi)
          (List.mem_range.mp hy) a c
        omega
    · intro i x hi hx hlt e a c
      obtain ⟨j, hj, a⟩ := List.mem_flatMap.mp a
      obtain ⟨y, hy, c⟩ := List.mem_flatMap.mp c
      have := clash (List.mem_range.mp hi) (List.mem_range.mp hj) (List.mem_range.mp hx)
        (List.mem_range.mp hy) a c
      have := cell_lt hlt (List.mem_range.mp hj)
      omega
  · intro e he
    obtain ⟨h, h'⟩ := bound _ he
    exact ⟨h.trans h', h', h.ne, fun hr => (bound _ hr).1.not_ge h.le⟩

private abbrev Board := ℕ → ℕ → ℕ → ℕ

private def readBoard (w : ℕ) (s : ℕ → ℕ) : Board := fun i j r => s (vertex w i j r)

private def Local (v : ℕ → ℕ) (hit : Bool) (down : Prop) : Prop :=
  v 0 + v 1 + v 2 ≤ 1 ∧ v 3 + v 4 + v 5 ≤ 1 ∧ v 2 + v 5 ≤ 1 ∧
  v 0 + v 8 ≤ 1 ∧ v 1 + v 8 ≤ 1 ∧ v 3 + v 6 ≤ 1 ∧ v 1 + v 7 ≤ 1 ∧ v 4 + v 7 ≤ 1 ∧
  (hit = false → v 0 + v 6 ≤ 1) ∧ (down → v 3 + v 9 ≤ 1 ∧ v 4 + v 9 ≤ 1)

private def Fits (m w : ℕ) (b : List Bool) (v : Board) : Prop :=
  ∀ i < m, ∀ j < w,
    Local (v i j) (b.getD (i * w + j) false) (i + 1 < m) ∧
    (i + 1 < m → v i j 9 + v (i + 1) j 8 ≤ 1) ∧
    (j + 1 < w → v i j 7 + v i (j + 1) 6 ≤ 1) ∧
    (i = 0 → j % 2 = 0 → v i j 8 + v i (j + 1) 8 ≤ 1)

private theorem triangle {a b c : ℕ} :
    a + b ≤ 1 ∧ a + c ≤ 1 ∧ b + c ≤ 1 ↔ a + b + c ≤ 1 := by omega

private theorem free_iff (m w : ℕ) (b : List Bool) (s : ℕ → ℕ) :
    Free (edges m w b) s ↔ Fits m w b (readBoard w s) := by
  simp only [Free, edges, List.forall_mem_flatMap, List.mem_range, Fits]
  apply forall_congr'; intro i
  apply forall_congr'; intro hi
  apply forall_congr'; intro j
  apply forall_congr'; intro hj
  have horiz (r : ℕ) : vertex w i j (10 + r) = vertex w i (j + 1) r := by
    unfold vertex; omega
  have vert : vertex w i j (w * 10 + 8) = vertex w (i + 1) j 8 := by
    unfold vertex; rw [Nat.succ_mul]; omega
  have token {α : Type} (f : α → Prop) (u : Bool) (xs ys : List α) :
      (∀ x ∈ (if u then xs else ys), f x) ↔
        (u = true → ∀ x ∈ xs, f x) ∧ (u = false → ∀ x ∈ ys, f x) := by cases u <;> simp
  simp only [block, switches, List.forall_mem_map, table, core, List.forall_mem_append,
    token, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    true_and, place, readBoard, Local]
  norm_num [Bool.and_eq_true, vert, show vertex w i j 16 = _ from horiz 6,
    show vertex w i j 18 = _ from horiz 8]
  constructor
  · rintro ⟨⟨⟨⟨⟨a, b', c, d, e, f, g, h, k, l, p, q⟩, hh⟩, hd⟩, hr⟩, hg⟩
    exact ⟨⟨triangle.mp ⟨a, b', c⟩, triangle.mp ⟨d, e, f⟩, g, h, k, l, p, q, hh,
      fun h' => ⟨(hd h').1, (hd h').2.1⟩⟩, fun h' => (hd h').2.2, hr,
      hg⟩
  · rintro ⟨⟨x, y, g, h, k, l, p, q, hh, hd⟩, hv, hr, hg⟩
    obtain ⟨a, b', c⟩ := triangle.mpr x
    obtain ⟨d, e, f⟩ := triangle.mpr y
    exact ⟨⟨⟨⟨⟨a, b', c, d, e, f, g, h, k, l, p, q⟩, hh⟩,
      fun h' => ⟨(hd h').1, (hd h').2, hv h'⟩⟩, hr⟩, hg⟩

private def writeBoard (w : ℕ) (v : Board) (k : ℕ) : ℕ := v (k / 10 / w) (k / 10 % w) (k % 10)

private theorem read_write {w i j r : ℕ} (hj : j < w) (hr : r < 10) (v : Board) :
    readBoard w (writeBoard w v) i j r = v i j r := by
  have hw : 0 < w := by omega
  simp only [readBoard, writeBoard, vertex, Nat.mul_comm (w * i + j) 10,
    Nat.mul_add_div (by decide : 10 > 0), Nat.div_eq_of_lt hr, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_comm i w, Nat.mul_add_div hw,
    Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]

/-! ### Saturation of the clique partition -/

private theorem chunks (f : ℕ → ℕ) (m w : ℕ) :
    ∑ k ∈ range (m * w), f k = ∑ i ∈ range m, ∑ j ∈ range w, f (i * w + j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private theorem chain (a b : ℕ → ℕ) {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ range n, (a i + b i) =
      a 0 + (∑ i ∈ range (n - 1), (b i + a (i + 1))) + b (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [sum_add_distrib, sum_range_succ' a, sum_range_succ b, sum_add_distrib]
  simp only [Nat.succ_sub_one]
  omega

private structure Score (x y : ℕ) (p : Prop) : Prop where
  le : x ≤ y
  eq : x = y ↔ p

private theorem Score.add {a b c d : ℕ} {p q : Prop} (h : Score a b p) (k : Score c d q) :
    Score (a + c) (b + d) (p ∧ q) := by
  refine ⟨Nat.add_le_add h.le k.le, ?_⟩
  rw [← h.eq, ← k.eq]
  have := h.le
  have := k.le
  omega

private theorem total {x : ℕ → ℕ} {y n : ℕ} {p : ℕ → Prop}
    (h : ∀ i < n, Score (x i) y (p i)) :
    Score (∑ i ∈ range n, x i) (n * y) (∀ i < n, p i) := by
  have le (i) (hi : i ∈ range n) : x i ≤ y := (h i (mem_range.mp hi)).le
  have count : (∑ _i ∈ range n, y) = n * y := by simp
  rw [← count]
  refine ⟨sum_le_sum le, (sum_eq_sum_iff_of_le le).trans ?_⟩
  simp only [mem_range]
  exact forall_congr' fun i => forall_congr' fun hi => (h i hi).eq

private theorem unitScore {x : ℕ} (hx : x ≤ 1) : Score x 1 (x = 1) := ⟨hx, Iff.rfl⟩

private def Full (m w : ℕ) (v : Board) : Prop :=
  (∀ i < m, ∀ j < w, v i j 0 + v i j 1 + v i j 2 = 1 ∧ v i j 3 + v i j 4 + v i j 5 = 1) ∧
  (∀ i < m, (v i 0 6 = 1 ∧ ∀ j < w - 1, v i j 7 + v i (j + 1) 6 = 1) ∧
    v i (w - 1) 7 = 1) ∧
  (∀ k < w / 2, v 0 (2 * k) 8 + v 0 (2 * k + 1) 8 = 1) ∧
  (∀ j < w, (∀ i < m - 1, v i j 9 + v (i + 1) j 8 = 1) ∧ v (m - 1) j 9 = 1)

-- Two triangles per cell, one horizontal pair per gap plus both end pins,
-- one vertical pair per gap plus an isolated bottom port, and n top pairs.
private def target (m n : ℕ) := m * (2 * n) * 4 + m + n

private theorem score {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {b : List Bool}
    {s : ℕ → ℕ} (hs : ∀ i, s i ≤ 1) (hf : Fits m (2 * n) b (readBoard (2 * n) s)) :
    Score (∑ k ∈ range (m * (2 * n) * 10), s k) (target m n)
      (Full m (2 * n) (readBoard (2 * n) s)) := by
  let w := 2 * n
  let v := readBoard w s
  have hw : 0 < w := by unfold w; omega
  have one (i j r : ℕ) : v i j r ≤ 1 := hs _
  let t := fun i j => (v i j 0 + v i j 1 + v i j 2) + (v i j 3 + v i j 4 + v i j 5)
  let x := fun i j => v i j 6 + v i j 7
  let y := fun i j => v i j 8 + v i j 9
  have ht : Score (∑ i ∈ range m, ∑ j ∈ range w, t i j) (m * (w * (1 + 1)))
      (∀ i < m, ∀ j < w, v i j 0 + v i j 1 + v i j 2 = 1 ∧ v i j 3 + v i j 4 + v i j 5 = 1) := by
    apply total; intro i hi; apply total; intro j hj
    have h := (hf i hi j hj).1
    exact (unitScore h.1).add (unitScore h.2.1)
  have hx : Score (∑ i ∈ range m, ∑ j ∈ range w, x i j) (m * (1 + (w - 1) * 1 + 1))
      (∀ i < m, (v i 0 6 = 1 ∧ ∀ j < w - 1, v i j 7 + v i (j + 1) 6 = 1) ∧
        v i (w - 1) 7 = 1) := by
    apply total; intro i hi
    unfold x
    rw [chain (fun j => v i j 6) (fun j => v i j 7) hw]
    refine ((unitScore (one _ _ _)).add (total ?_)).add (unitScore (one _ _ _))
    intro j hj
    exact unitScore ((hf i hi j (by change j < w; omega)).2.2.1 (by change j + 1 < w; omega))
  have hg : Score (∑ j ∈ range w, v 0 j 8) (n * 1)
      (∀ k < n, v 0 (2 * k) 8 + v 0 (2 * k + 1) 8 = 1) := by
    unfold w
    rw [Nat.mul_comm 2 n, chunks]
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.add_zero, Nat.mul_comm _ 2]
    apply total; intro k hk
    exact unitScore ((hf 0 hm (2 * k) (by omega)).2.2.2 rfl (by omega))
  let rest := fun j => (∑ i ∈ range (m - 1), (v i j 9 + v (i + 1) j 8)) + v (m - 1) j 9
  have hy : Score (∑ j ∈ range w, rest j) (w * ((m - 1) * 1 + 1))
      (∀ j < w, (∀ i < m - 1, v i j 9 + v (i + 1) j 8 = 1) ∧ v (m - 1) j 9 = 1) := by
    apply total; intro j hj
    refine (total ?_).add (unitScore (one _ _ _))
    intro i hi
    exact unitScore ((hf i (by omega) j hj).2.1 (by omega))
  have ey : (∑ i ∈ range m, ∑ j ∈ range w, y i j) =
      (∑ j ∈ range w, v 0 j 8) + ∑ j ∈ range w, rest j := by
    rw [sum_comm, ← sum_add_distrib]
    apply sum_congr rfl; intro j _
    unfold y rest
    rw [chain (fun i => v i j 8) (fun i => v i j 9) hm, Nat.add_assoc]
  have es : (∑ k ∈ range (m * w * 10), s k) =
      ∑ i ∈ range m, ∑ j ∈ range w, (t i j + (x i j + y i j)) := by
    rw [chunks, chunks]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    simp only [sum_range_succ, sum_range_zero, t, x, y, v, readBoard, vertex]
    omega
  have ek : target m n = m * (w * (1 + 1)) +
      (m * (1 + (w - 1) * 1 + 1) + (n * 1 + w * ((m - 1) * 1 + 1))) := by
    rw [show 1 + (w - 1) * 1 + 1 = w + 1 by omega, show (m - 1) * 1 + 1 = m by omega]
    unfold target w; ring
  rw [show 2 * n = w from rfl, es, ek]
  simp only [sum_add_distrib, Full, show w / 2 = n by unfold w; omega]
  rw [ey]
  exact ht.add (hx.add (hg.add hy))

/-! ### Propagation and extraction of an assignment -/

private def lit (x : ℕ → Bool) (j : ℕ) := x (j / 2) == decide (j % 2 = 0)

private def Accepts (m w : ℕ) (b : List Bool) : Prop :=
  ∃ x : ℕ → Bool, ∀ i < m, ∃ j < w, b.getD (i * w + j) false = true ∧ lit x j = true

-- The two inner vertices are adjacent. Thus at least one corner is selected,
-- even without first normalizing a selection that takes two corners.
private theorem propagate {v : ℕ → ℕ} {hit : Bool} {down : Prop}
    (hf : Local v hit down) (ht : v 0 + v 1 + v 2 = 1 ∧ v 3 + v 4 + v 5 = 1) :
    (down → v 9 = 1 → v 8 = 0) ∧
    (v 7 = 1 → v 6 = 0 ∨ (hit = true ∧ v 8 = 0)) := by
  obtain ⟨_, _, h, a, b, c, d, e, f, g⟩ := hf
  constructor
  · intro hd
    have := g hd
    omega
  · cases hit <;> simp at f ⊢ <;> omega

private theorem extract {m n : ℕ} {b : List Bool} {v : Board}
    (hm : 0 < m) (hn : 0 < n) (hf : Fits m (2 * n) b v) (ht : Full m (2 * n) v) :
    Accepts m (2 * n) b := by
  let x := fun k => decide (v 0 (2 * k) 8 = 0)
  have light (j : ℕ) (hj : j < 2 * n) (i : ℕ) (hi : i < m) (h : v i j 8 = 0) :
      lit x j = true := by
    induction i with
    | zero =>
      have pair := ht.2.2.1 (j / 2) (by omega)
      simp only [lit, x, beq_iff_eq, decide_eq_decide]
      by_cases hp : j % 2 = 0
      · rw [show 2 * (j / 2) = j by omega]; simp [hp, h]
      · rw [show 2 * (j / 2) + 1 = j by omega, h] at pair
        simp [hp]; omega
    | succ i ih =>
      have hlink := (ht.2.2.2 j hj).1 i (by omega)
      have hi' : i < m := by omega
      exact ih hi' ((propagate (hf i hi' j hj).1 (ht.1 i hi' j hj)).1 hi (by omega))
  refine ⟨x, fun i hi => ?_⟩
  obtain ⟨⟨west, link⟩, east⟩ := ht.2.1 i hi
  have reach (j : ℕ) (hj : j < 2 * n) (h : v i j 7 = 1) :
      ∃ k < 2 * n, b.getD (i * (2 * n) + k) false = true ∧ lit x k = true := by
    induction j with
    | zero =>
      rcases (propagate (hf i hi 0 hj).1 (ht.1 i hi 0 hj)).2 h with h' | ⟨hit, top⟩
      · omega
      exact ⟨0, hj, hit, light 0 hj i hi top⟩
    | succ j ih =>
      rcases (propagate (hf i hi _ hj).1 (ht.1 i hi _ hj)).2 h with h' | ⟨hit, top⟩
      · have := link j (by omega)
        exact ih (by omega) (by omega)
      exact ⟨j + 1, hj, hit, light _ hj i hi top⟩
  exact reach _ (by omega) east

private def choice (top left hit down : Bool) (r : ℕ) : ℕ :=
  let right := left || (top && hit)
  (match r with
  | 0 => top && right
  | 1 => top && !right
  | 2 => !top
  | 3 => !top && right
  | 4 => !top && !right
  | 5 => top
  | 6 => !left
  | 7 => right
  | 8 => !top
  | _ => !down || top).toNat

private theorem choice_ok (t l h d : Bool) :
    let v := choice t l h d
    Local v h (d = true) ∧ (v 0 + v 1 + v 2 = 1 ∧ v 3 + v 4 + v 5 = 1) := by
  cases t <;> cases l <;> cases h <;> cases d <;> simp [Local, choice]

private def flow (w : ℕ) (b : List Bool) (x : ℕ → Bool) (i : ℕ) : ℕ → Bool
  | 0 => false
  | j + 1 => flow w b x i j || (lit x j && b.getD (i * w + j) false)

private theorem flow_true {w i : ℕ} {b : List Bool} {x : ℕ → Bool}
    (h : ∃ j < w, b.getD (i * w + j) false = true ∧ lit x j = true) :
    flow w b x i w = true := by
  obtain ⟨j, hj, hit, on⟩ := h
  suffices ∀ k, j < k → flow w b x i k = true from this w hj
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rw [flow]
    by_cases he : j = k
    · subst k; rw [on, hit]; simp
    · simp [ih (by omega)]

private theorem lit_pair (x : ℕ → Bool) (j : ℕ) (hj : j % 2 = 0) :
    (!lit x j).toNat + (!lit x (j + 1)).toNat = 1 := by
  unfold lit
  rw [show (j + 1) / 2 = j / 2 by omega, show (j + 1) % 2 = 1 by omega, hj]
  cases x (j / 2) <;> rfl

private theorem realize {m n : ℕ} {b : List Bool} (hm : 0 < m) (hn : 0 < n)
    (h : Accepts m (2 * n) b) : Picks (m * (2 * n) * 10) (edges m (2 * n) b) (target m n) := by
  obtain ⟨x, hx⟩ := h
  let w := 2 * n
  let v : Board := fun i j => choice (lit x j) (flow w b x i j)
    (b.getD (i * w + j) false) (decide (i + 1 < m))
  let s := writeBoard w v
  let u := readBoard w s
  have hs (a) : s a ≤ 1 := by
    unfold s writeBoard v choice
    exact Bool.toNat_le _
  have read (i j r : ℕ) (hj : j < w) (hr : r < 10) : u i j r = v i j r := read_write hj hr v
  have cell (i j : ℕ) (hj : j < w) :
      Local (u i j) (b.getD (i * w + j) false) (i + 1 < m) ∧
      (u i j 0 + u i j 1 + u i j 2 = 1 ∧ u i j 3 + u i j 4 + u i j 5 = 1) := by
    have hc := choice_ok (lit x j) (flow w b x i j) (b.getD (i * w + j) false)
      (decide (i + 1 < m))
    simp (disch := omega) only [Local, read, v]
    simpa only [Local, decide_eq_true_eq] using hc
  have down (i j : ℕ) (hi : i + 1 < m) (hj : j < w) : u i j 9 + u (i + 1) j 8 = 1 := by
    rw [read _ _ _ hj (by decide), read _ _ _ hj (by decide)]
    simp [v, choice, hi]
    cases lit x j <;> rfl
  have right (i j : ℕ) (hj : j + 1 < w) : u i j 7 + u i (j + 1) 6 = 1 := by
    rw [read _ _ _ (by omega) (by decide), read _ _ _ hj (by decide)]
    change (flow w b x i (j + 1)).toNat + (!flow w b x i (j + 1)).toNat = 1
    cases flow w b x i (j + 1) <;> rfl
  have gate (i j : ℕ) (hj : j < w) (he : j % 2 = 0) : u i j 8 + u i (j + 1) 8 = 1 := by
    have hj' : j + 1 < w := by unfold w at *; omega
    rw [read _ _ _ hj (by decide), read _ _ _ hj' (by decide)]
    exact lit_pair _ _ he
  have hf : Fits m w b u := fun i _ j hj =>
    ⟨(cell i j hj).1, fun hd => (down i j hd hj).le, fun hr => (right i j hr).le,
      fun _ hg => (gate i j hj hg).le⟩
  refine ⟨s, hs, (free_iff ..).mpr hf, le_of_eq ((score hm hn hs hf).eq.mpr ?_).symm⟩
  change Full m w u
  have hw : 0 < w := by unfold w; omega
  refine ⟨fun i _ j hj => (cell i j hj).2, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨⟨?_, fun j hj => right i j (by omega)⟩, ?_⟩
    · rw [read _ _ _ hw (by decide)]
      rfl
    · rw [read _ _ _ (by omega) (by decide)]
      have east : flow w b x i w = true := flow_true (hx i hi)
      have h' : flow w b x i (w - 1 + 1) = true := by rwa [Nat.sub_add_cancel hw]
      rw [flow] at h'
      exact congrArg Bool.toNat h'
  · intro k hk
    exact gate 0 (2 * k) (by omega) (by omega)
  · intro j hj
    refine ⟨fun i hi => down i j (by omega) hj, ?_⟩
    rw [read _ _ _ hj (by decide)]
    simp [v, choice, show ¬m - 1 + 1 < m by omega]

private theorem padded_iff {φ : CNF} {n : ℕ} (hφ : ∀ c ∈ φ, c.length ≤ n) :
    Accepts φ.length (2 * n) (paddedBits n φ) ↔ ∃ a, cnfSat φ a := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(List.range n).map x, ?_⟩
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨j, hj, hit, h⟩ := hx i hi
    refine ⟨j / 2, _, (getD_paddedBits hφ hi hj).mp hit, ?_⟩
    rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some]
    exact congrArg some (beq_iff_eq.mp h)
  · rintro ⟨a, ha⟩
    refine ⟨fun k => a.getD k false, ?_⟩
    intro i hi
    have hc := List.getElem_mem hi
    obtain ⟨k, t, hk, ht⟩ := ha _ hc
    have hkn := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hk).choose (hφ _ hc)
    let j := 2 * k + if t then 0 else 1
    have hj : j < 2 * n := by unfold j; split <;> omega
    have hjk : j / 2 = k := by unfold j; split <;> omega
    have hjt : decide (j % 2 = 0) = t := by cases t <;> simp [j]
    refine ⟨j, hj, (getD_paddedBits hφ hi hj).mpr ?_, ?_⟩
    · rwa [hjk, hjt]
    · simp [lit, hjk, hjt, List.getD_eq_getElem?_getD, ht]

private theorem grid_iff {φ : CNF} {n : ℕ} (hm : 0 < φ.length) (hn : 0 < n)
    (hφ : ∀ c ∈ φ, c.length ≤ n) :
    Picks (φ.length * (2 * n) * 10) (edges φ.length (2 * n) (paddedBits n φ))
      (target φ.length n) ↔ ∃ a, cnfSat φ a := by
  rw [← padded_iff hφ]
  refine ⟨?_, realize hm hn⟩
  rintro ⟨s, hs, hf, hk⟩
  have fit := (free_iff ..).mp hf
  have h := score hm hn hs fit
  exact extract hm hn fit (h.eq.mp (le_antisymm h.le hk))

/-! ### A periodic straight-line drawing

The possible edges in each cell lie inside a box of width 17 and height 12. Only the
neighboring translates of the box can meet it. For each pair of edges in these boxes we
check separation on an axis or on a normal to one edge. The test is asymmetric: an open
segment must miss the other *closed* segment. Single points are included for unused ports.
-/

private abbrev Point := ℤ × ℤ
private abbrev Plane := ℝ × ℝ

private def offset : ℕ → Point
  | 0 => (-3, 3)
  | 1 => (3, 3)
  | 2 => (0, 1)
  | 3 => (-3, -3)
  | 4 => (3, -3)
  | 5 => (0, -1)
  | 6 => (-5, 0)
  | 7 => (5, 0)
  | 8 => (0, 5)
  | 9 => (0, -5)
  | 16 => (7, 0)
  | 18 => (12, 5)
  | _ => (0, -7)

private def center (i j : ℕ) : Point := (12 * j, -12 * i)
private def loc (w a : ℕ) : Point := center (a / 10 / w) (a / 10 % w) + offset (a % 10)

private def xy (a : Point) : Plane := (a.1, a.2)
private def line (a b : Point) (t : ℝ) : Plane :=
  ((a.1 : ℝ) + t * (b.1 - (a.1 : ℝ)), (a.2 : ℝ) + t * (b.2 - (a.2 : ℝ)))

private def proj (u a : Point) : ℤ := u.1 * a.1 + u.2 * a.2
private def normal (a b : Point) : Point := (a.2 - b.2, b.1 - a.1)

private def below (p q r s : ℤ) : Bool :=
  decide (p ≤ r ∧ p ≤ s ∧ q ≤ r ∧ q ≤ s ∧ (p ≠ q ∨ (p < r ∧ p < s)))

private def separates (u a b c d : Point) : Bool :=
  below (proj u a) (proj u b) (proj u c) (proj u d) ||
    below (-proj u a) (-proj u b) (-proj u c) (-proj u d)

private def apart (a b c d : Point) : Bool :=
  separates (1, 0) a b c d || separates (0, 1) a b c d ||
    separates (normal a b) a b c d || separates (normal c d) a b c d

private def nearby : List ℤ := [-1, 0, 1]
private def objects := patterns ++ (List.range 10).map fun r => (r, r)

private def testPair (e f : Edge) (i j : ℤ) : Bool :=
  let a := offset e.1
  let b := offset e.2
  let c := (12 * j, -12 * i) + offset f.1
  let d := (12 * j, -12 * i) + offset f.2
  (a == c && b == d) || apart a b c d

set_option maxHeartbeats 4000000 in
-- The kernel tests the 18 edge patterns against 28 objects at nine relative offsets.
private theorem separation :
    patterns.all (fun e => objects.all fun f => nearby.all fun i =>
      nearby.all (testPair e f i)) = true := by
  decide +kernel

private theorem below_ne {p q r s : ℤ} {t u : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (h : below p q r s = true) :
    (p : ℝ) + t * (q - (p : ℝ)) ≠ (r : ℝ) + u * (s - (r : ℝ)) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := of_decide_eq_true h
  have mix (z : ℤ) (hz : z ≤ r) (hz' : z ≤ s) : (z : ℝ) ≤ r + u * (s - (r : ℝ)) := by
    have a : (z : ℝ) ≤ r := by exact_mod_cast hz
    have b : (z : ℝ) ≤ s := by exact_mod_cast hz'
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr hu'),
      mul_nonneg (sub_nonneg.mpr b) hu]
  apply ne_of_lt
  rcases h₅ with hne | ⟨hr, hs⟩
  · rcases lt_or_gt_of_ne hne with hlt | hlt
    · have a : (p : ℝ) < q := by exact_mod_cast hlt
      apply lt_of_lt_of_le _ (mix q h₃ h₄)
      nlinarith
    · have a : (q : ℝ) < p := by exact_mod_cast hlt
      apply lt_of_lt_of_le _ (mix p h₁ h₂)
      nlinarith
  · have c : (p : ℝ) < r + u * (s - (r : ℝ)) := by
      apply lt_of_lt_of_le _ (mix (p + 1) hr hs)
      push_cast
      linarith
    nlinarith [mul_pos (sub_pos.mpr c) (sub_pos.mpr ht'),
      mul_nonneg (sub_nonneg.mpr (mix q h₃ h₄)) ht.le]

private theorem separate_ne {a b c d : Point} {t u : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (h : apart a b c d = true) : line a b t ≠ line c d u := by
  intro he
  have project (v : Point) :
      (proj v a : ℝ) + t * (proj v b - (proj v a : ℝ)) =
        (proj v c : ℝ) + u * (proj v d - (proj v c : ℝ)) := by
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    simp only [line] at ex ey
    unfold proj
    push_cast
    linear_combination (v.1 : ℝ) * ex + (v.2 : ℝ) * ey
  have aux (v : Point) (hs : separates v a b c d = true) : False := by
    rcases Bool.or_eq_true_iff.mp hs with h₁ | h₂
    · exact below_ne ht ht' hu hu' h₁ (project v)
    · apply below_ne ht ht' hu hu' h₂
      push_cast
      linear_combination - project v
  simp only [apart, Bool.or_eq_true_iff] at h
  rcases h with ((h | h) | h) | h <;> exact aux _ h

private theorem slot_box (r : ℕ) (hr : r < 10) :
    -5 ≤ (offset r).1 ∧ (offset r).1 ≤ 5 ∧ -5 ≤ (offset r).2 ∧ (offset r).2 ≤ 5 := by
  have h : ∀ r : Fin 10, -5 ≤ (offset r).1 ∧ (offset r).1 ≤ 5 ∧
      -5 ≤ (offset r).2 ∧ (offset r).2 ≤ 5 := by decide +kernel
  exact h ⟨r, hr⟩

private theorem loc_inj {w : ℕ} : Function.Injective (loc w) := by
  intro x y h
  have a := slot_box (x % 10) (by omega)
  have b := slot_box (y % 10) (by omega)
  have xeq := congrArg Prod.fst h
  have yeq := congrArg Prod.snd h
  simp only [loc, center, Prod.fst_add, Prod.snd_add] at xeq yeq
  have c : x / 10 % w = y / 10 % w := by omega
  have r : x / 10 / w = y / 10 / w := by omega
  have s : ∀ i j : Fin 10, offset i = offset j → i = j := by decide +kernel
  have p : offset (x % 10) = offset (y % 10) := by
    rw [c] at xeq
    rw [r] at yeq
    exact Prod.ext (add_left_cancel xeq) (add_left_cancel yeq)
  have z : x % 10 = y % 10 := congrArg Fin.val (s ⟨_, by omega⟩ ⟨_, by omega⟩ p)
  have k := Nat.div_add_mod (x / 10) w
  rw [r, c, Nat.div_add_mod] at k
  omega

private theorem loc_vertex {w i j r : ℕ} (hj : j < w) (hr : r < 10) :
    loc w (vertex w i j r) = center i j + offset r := by
  have hw : 0 < w := by omega
  simp only [loc, vertex, Nat.mul_comm (w * i + j) 10, Nat.mul_add_div (by decide : 10 > 0),
    Nat.div_eq_of_lt hr, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hr,
    Nat.mul_comm i w, Nat.mul_add_div hw, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]

private def Located (w : ℕ) (l : List Edge) (a b : ℕ) : Prop :=
  ∃ i j : ℕ, ∃ e ∈ l, loc w a = center i j + offset e.1 ∧ loc w b = center i j + offset e.2

private theorem point_located (w a : ℕ) : Located w objects a a := by
  refine ⟨a / 10 / w, a / 10 % w, (a % 10, a % 10), List.mem_append_right _ ?_, rfl, rfl⟩
  exact List.mem_map.mpr ⟨a % 10, List.mem_range.mpr (by omega), rfl⟩

private theorem edge_located {m n : ℕ} {b : List Bool} {e : Edge}
    (he : e ∈ edges m (2 * n) b) : Located (2 * n) patterns e.1 e.2 := by
  obtain ⟨i, _, h⟩ := List.mem_flatMap.mp he
  obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp h
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
  obtain ⟨hpat, h₁, _, h₂⟩ := (table_spec _ _ _ _).2 f (show f ∈ table _ _ _ _ from hf)
  rw [List.mem_range] at hj
  refine ⟨i, j, f, hpat, loc_vertex hj h₁, ?_⟩
  simp only [decide_eq_true_eq, Bool.and_eq_true] at h₂
  simp only [place]
  rcases h₂ with h | ⟨h, _⟩ | ⟨h, hr⟩ | ⟨h, _, hg⟩
  · rw [ite_eq_right (by omega), loc_vertex hj h]
  · rw [h, ite_eq_left rfl, show vertex (2 * n) i j (2 * n * 10 + 8) =
        vertex (2 * n) (i + 1) j 8 by unfold vertex; ring,
        loc_vertex hj (by decide)]
    ext <;> simp [offset, center]; ring
  · have h' : j + 1 < 2 * n := hr
    rw [h, ite_eq_right (by decide), show vertex (2 * n) i j 16 =
        vertex (2 * n) i (j + 1) 6 by unfold vertex; omega, loc_vertex h' (by decide)]
    ext <;> simp [offset, center]; ring
  · have h' : j + 1 < 2 * n := by omega
    rw [h, ite_eq_right (by decide), show vertex (2 * n) i j 18 =
        vertex (2 * n) i (j + 1) 8 by unfold vertex; omega, loc_vertex h' (by decide)]
    ext <;> simp [offset, center]; ring

private def inBox (a : Point) : Bool := decide (-5 ≤ a.1 ∧ a.1 ≤ 12 ∧ -7 ≤ a.2 ∧ a.2 ≤ 5)

private theorem bounded {e : Edge} (he : e ∈ objects) :
    (-5 ≤ (offset e.1).1 ∧ (offset e.1).1 ≤ 12 ∧ -7 ≤ (offset e.1).2 ∧ (offset e.1).2 ≤ 5) ∧
    (-5 ≤ (offset e.2).1 ∧ (offset e.2).1 ≤ 12 ∧ -7 ≤ (offset e.2).2 ∧ (offset e.2).2 ≤ 5) := by
  have check : objects.all (fun e => inBox (offset e.1) && inBox (offset e.2)) = true := by
    decide +kernel
  simpa only [Bool.and_eq_true, inBox, decide_eq_true_eq] using List.all_eq_true.mp check e he

private theorem pair_test {e f : Edge} (he : e ∈ patterns) (hf : f ∈ objects) (i j : ℤ) :
    testPair e f i j = true := by
  by_cases near : i ∈ nearby ∧ j ∈ nearby
  · have h := separation
    simp only [List.all_eq_true] at h
    exact h e he f hf i near.1 j near.2
  have x := bounded (List.mem_append_left _ he)
  have y := bounded hf
  simp only [nearby, List.mem_cons, List.not_mem_nil, or_false] at near
  simp only [testPair, Bool.or_eq_true_iff, apart]
  right; left; left
  simp only [separates, proj, below, Bool.or_eq_true_iff, decide_eq_true_eq, zero_mul, one_mul,
    add_zero, zero_add, Prod.fst_add, Prod.snd_add]
  omega

private theorem line_shift (a b c : Point) (t : ℝ) :
    line (c + a) (c + b) t = xy c + line a b t := by
  ext <;> simp [xy, line] <;> ring

private theorem disjoint_open {w a b c d : ℕ} {t u : ℝ}
    (he : Located w patterns a b) (hf : Located w objects c d)
    (ht : 0 < t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (h : line (loc w a) (loc w b) t = line (loc w c) (loc w d) u) : a = c ∧ b = d := by
  obtain ⟨i, j, e, he, ha, hb⟩ := he
  obtain ⟨k, l, f, hf, hc, hd⟩ := hf
  let z : Point := (12 * ((l : ℤ) - j), -12 * ((k : ℤ) - i))
  have shift : center k l = center i j + z := by ext <;> simp [center, z] <;> ring
  rw [ha, hb, hc, hd, shift, add_assoc, add_assoc, line_shift, line_shift] at h
  have hp := pair_test he hf ((k : ℤ) - i) ((l : ℤ) - j)
  simp only [testPair, Bool.or_eq_true_iff, Bool.and_eq_true, beq_iff_eq] at hp
  rcases hp with ⟨h₁, h₂⟩ | hp
  · constructor <;> apply loc_inj (w := w)
    · rw [ha, hc, shift, add_assoc, h₁]
    · rw [hb, hd, shift, add_assoc, h₂]
  · exact (separate_ne ht ht' hu hu' hp (add_left_cancel h)).elim

/-! ### Subdividing the drawing at thirds -/

private abbrev Link := Edge × ℕ

private def along (w : ℕ) (e : Link) (t : ℝ) := line (loc w e.1.1) (loc w e.1.2) t

private noncomputable def draw (w m : ℕ) (es : List Edge) (x : ℕ) : Plane :=
  if x < m then xy (loc w x) else
    let j := (x - m) / 2
    let e := es.getD j (0, 0)
    along w (e, j) (if (x - m) % 2 = 0 then 1 / 3 else 2 / 3)

private theorem line_inj {a b : Point} (h : a ≠ b) : Function.Injective (line a b) := by
  intro t u he
  by_contra hn
  have aux (p q : ℤ) (hp : (p : ℝ) + t * (q - (p : ℝ)) = p + u * (q - (p : ℝ))) : p = q := by
    have h' : (t - u) * ((q : ℝ) - p) = 0 := by linarith
    exact Int.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left
      (sub_ne_zero.mpr hn))).symm
  exact h (Prod.ext (aux _ _ (congrArg Prod.fst he)) (aux _ _ (congrArg Prod.snd he)))

private theorem index_eq {es : List Edge} (hd : es.Nodup) {e f : Link}
    (he : e ∈ es.zipIdx) (hf : f ∈ es.zipIdx) (h : e.1 = f.1) : e = f := by
  obtain ⟨i, hi⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp he)
  obtain ⟨j, hj⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hf)
  exact Prod.ext h (hd.getElem_inj_iff.mp (hi.trans (h.trans hj.symm)))

private theorem base_mem {es : List Edge} {e : Link} (he : e ∈ es.zipIdx) : e.1 ∈ es := by
  obtain ⟨i, hi⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp he)
  exact List.mem_iff_getElem.mpr ⟨_, i, hi⟩

private theorem meet {w m : ℕ} {es : List Edge} (hs : Simple m es)
    (hl : ∀ e ∈ es, Located w patterns e.1 e.2) {e f : Link} {t u : ℝ}
    (he : e ∈ es.zipIdx) (hf : f ∈ es.zipIdx) (ht : 0 < t) (ht' : t < 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hp : along w e t = along w f u) : e = f ∧ t = u := by
  have ho : Located w objects f.1.1 f.1.2 := by
    obtain ⟨i, j, g, hg, h⟩ := hl _ (base_mem hf)
    exact ⟨i, j, g, List.mem_append_left _ hg, h⟩
  have h := disjoint_open (hl _ (base_mem he)) ho ht ht' hu hu' hp
  have heq := index_eq hs.1 he hf (Prod.ext h.1 h.2)
  subst f
  exact ⟨rfl, line_inj (loc_inj.ne (hs.2 _ (base_mem he)).2.2.1) hp⟩

private theorem draw_inner {w m : ℕ} {es : List Edge} {e : Link} (he : e ∈ es.zipIdx) :
    draw w m es (m + 2 * e.2) = along w e (1 / 3) ∧
    draw w m es (m + 2 * e.2 + 1) = along w e (2 / 3) := by
  have a := List.mem_zipIdx_iff_getElem?.mp he
  simp only [draw, show ¬m + 2 * e.2 < m by omega, show ¬m + 2 * e.2 + 1 < m by omega,
    show m + 2 * e.2 - m = 2 * e.2 by omega,
    show m + 2 * e.2 + 1 - m = 2 * e.2 + 1 by omega,
    show 2 * e.2 / 2 = e.2 by omega, show (2 * e.2 + 1) / 2 = e.2 by omega,
    show 2 * e.2 % 2 = 0 by omega, show (2 * e.2 + 1) % 2 = 1 by omega,
    List.getD_eq_getElem?_getD, a, Option.getD_some, ↓reduceIte, Nat.one_ne_zero]
  exact ⟨trivial, trivial⟩

private noncomputable def innerTime (x : ℕ) : ℝ := if x % 2 = 0 then 1 / 3 else 2 / 3

private theorem draw_inj {w m : ℕ} {es : List Edge} (hs : Simple m es)
    (hl : ∀ e ∈ es, Located w patterns e.1 e.2) :
    Function.Injective (fun x : Fin (m + 2 * es.length) => draw w m es x) := by
  have rep (x : Fin (m + 2 * es.length)) (h : ¬x.val < m) :
      ∃ e ∈ es.zipIdx, e.2 = (x.val - m) / 2 ∧
        draw w m es x = along w e (innerTime (x.val - m)) := by
    have hk : (x.val - m) / 2 < es.length := by omega
    refine ⟨(es[(x.val - m) / 2], (x.val - m) / 2),
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hk), rfl, ?_⟩
    simp only [draw, ite_eq_right h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
      Option.getD_some, innerTime]
  have lim (x : ℕ) : 0 < innerTime x ∧ innerTime x < 1 := by
    unfold innerTime; split <;> norm_num
  have sep (x y : Fin (m + 2 * es.length)) (hx : ¬x.val < m) (hy : y.val < m)
      (h : draw w m es x = draw w m es y) : False := by
    obtain ⟨e, he, _, heq⟩ := rep x hx
    rw [heq, show draw w m es y = xy (loc w y) by simp [draw, hy]] at h
    have hp := disjoint_open (hl _ (base_mem he)) (point_located w y)
      (lim (x.val - m)).1 (lim _).2 (le_refl (0 : ℝ)) zero_le_one
      (by simpa [along, line, xy] using h)
    exact (hs.2 _ (base_mem he)).2.2.1 (hp.1.trans hp.2.symm)
  intro x y h
  change draw w m es x = draw w m es y at h
  by_cases hx : x.val < m <;> by_cases hy : y.val < m
  · simp only [draw, hx, hy, ↓reduceIte, xy, Prod.mk.injEq, Int.cast_inj] at h
    exact Fin.ext (loc_inj (w := w) (Prod.ext h.1 h.2))
  · exact (sep y x hy hx h.symm).elim
  · exact (sep x y hx hy h).elim
  · obtain ⟨e, he, ei, ex⟩ := rep x hx
    obtain ⟨f, hf, fi, fy⟩ := rep y hy
    obtain ⟨rfl, et⟩ := meet hs hl he hf (lim _).1 (lim _).2 (lim _).1.le (lim _).2.le
      (ex.symm.trans (h.trans fy))
    apply Fin.ext
    unfold innerTime at et
    split_ifs at et <;> first | omega | norm_num at et

private def pathVertex (m : ℕ) (e : Link) : ℕ → ℕ
  | 0 => e.1.1
  | 1 => m + 2 * e.2
  | 2 => m + 2 * e.2 + 1
  | _ => e.1.2

private theorem path_pos {w m : ℕ} {es : List Edge} (hs : Simple m es)
    {e : Link} (he : e ∈ es.zipIdx) (r : ℕ) (hr : r ≤ 3) :
    draw w m es (pathVertex m e r) = along w e (r / 3 : ℝ) := by
  obtain ⟨ha, hb, -⟩ := hs.2 _ (base_mem he)
  have hp := draw_inner (w := w) (m := m) he
  rcases show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega with rfl | rfl | rfl | rfl
  · simp [draw, pathVertex, ha, along, line, xy]
  · simpa only [pathVertex, Nat.cast_one] using hp.1
  · simpa only [pathVertex, Nat.cast_ofNat] using hp.2
  · norm_num [draw, pathVertex, hb, along, line, xy]

private theorem reverse_segment {a b p : Plane} (h : p ∈ SimpleGraph.Segment a b) :
    p ∈ SimpleGraph.Segment b a := by
  obtain ⟨u, hu, hu', hx, hy⟩ := h
  exact ⟨1 - u, by linarith, by linarith, by linarith, by linarith⟩

private theorem path_part {m x y : ℕ} {es : List Edge}
    (he : (x, y) ∈ twoSubdivisionEdges m es) :
    ∃ e ∈ es.zipIdx, ∃ r ≤ 2, x = pathVertex m e r ∧ y = pathVertex m e (r + 1) := by
  obtain ⟨e, he, h⟩ := List.mem_flatMap.mp he
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h | h | h
  · exact ⟨e, he, 0, by decide, h⟩
  · exact ⟨e, he, 1, by decide, h⟩
  · exact ⟨e, he, 2, by decide, h⟩

private theorem locate_part {w m x y : ℕ} {es : List Edge} (hs : Simple m es)
    (he : (x, y) ∈ twoSubdivisionEdges m es ∨ (y, x) ∈ twoSubdivisionEdges m es)
    {p : Plane} (hp : p ∈ SimpleGraph.Segment (draw w m es x) (draw w m es y)) :
    ∃ e ∈ es.zipIdx, ∃ r ≤ 2,
      ({x, y} : Set ℕ) = {pathVertex m e r, pathVertex m e (r + 1)} ∧
      ∃ t : ℝ, p = along w e t ∧ r ≤ 3 * t ∧ 3 * t ≤ r + 1 ∧
        (p ∉ ({draw w m es x, draw w m es y} : Set Plane) → r < 3 * t ∧ 3 * t < r + 1) := by
  obtain ⟨e, h, r, hr, hr'⟩ : ∃ e ∈ es.zipIdx, ∃ r ≤ 2,
      (x = pathVertex m e r ∧ y = pathVertex m e (r + 1)) ∨
      (y = pathVertex m e r ∧ x = pathVertex m e (r + 1)) := by
    rcases he with h | h <;> obtain ⟨e, h, r, hr, a⟩ := path_part h
    · exact ⟨e, h, r, hr, .inl a⟩
    · exact ⟨e, h, r, hr, .inr a⟩
  have hseg : p ∈ SimpleGraph.Segment (draw w m es (pathVertex m e r))
      (draw w m es (pathVertex m e (r + 1))) := by
    rcases hr' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp
    · exact reverse_segment hp
  have eq : ({x, y} : Set ℕ) = {pathVertex m e r, pathVertex m e (r + 1)} := by
    rcases hr' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Set.pair_comm ..
  refine ⟨e, h, r, hr, eq, ?_⟩
  obtain ⟨u, hu, hu', hx, hy⟩ := hseg
  refine ⟨((r : ℝ) + u) / 3, ?_, by linarith, by linarith, ?_⟩
  · rw [path_pos hs h _ (by omega), path_pos hs h _ (by omega)] at hx hy
    simp only [along, line, Nat.cast_add, Nat.cast_one] at hx hy ⊢
    exact Prod.ext (by dsimp; linear_combination hx) (by dsimp; linear_combination hy)
  · intro hn
    have ha : u ≠ 0 := by
      intro h₀
      have ha : p = draw w m es (pathVertex m e r) :=
        Prod.ext (by simpa [h₀] using hx) (by simpa [h₀] using hy)
      apply hn
      rcases hr' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha]
    have hb : u ≠ 1 := by
      intro h₁
      have hb : p = draw w m es (pathVertex m e (r + 1)) :=
        Prod.ext (by simpa [h₁] using hx) (by simpa [h₁] using hy)
      apply hn
      rcases hr' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hb]
    constructor <;> linarith [lt_of_le_of_ne hu (Ne.symm ha), lt_of_le_of_ne hu' hb]

private theorem split_planar {w m : ℕ} {es : List Edge} (hs : Simple m es)
    (hl : ∀ e ∈ es, Located w patterns e.1 e.2) (k : ℕ) :
    (Graph (splitGraph m es k)).IsPlanar := by
  let f := fun x : Fin (m + 2 * es.length) => draw w m es x
  have hi : Function.Injective f := draw_inj hs hl
  refine Or.inr ⟨f, hi, fun _ _ h => hi.ne h.ne, ?_⟩
  have endpoint (a b c d : Fin (m + 2 * es.length))
      (hab : (Graph (splitGraph m es k)).Adj a b) (hcd : (Graph (splitGraph m es k)).Adj c d)
      (hne : ({a, b} : Set _) ≠ {c, d}) (p : Plane)
      (hp : p ∈ SimpleGraph.Segment (f a) (f b)) (hq : p ∈ SimpleGraph.Segment (f c) (f d)) :
      p ∈ ({f a, f b} : Set Plane) := by
    by_contra hn
    obtain ⟨e, he, r, hr, ha, t, hpt, _, _, hin⟩ := locate_part hs hab.2 hp
    obtain ⟨g, hg, s, hs', hc, u, hpu, hu, hu', _⟩ := locate_part hs hcd.2 hq
    obtain ⟨ht, ht'⟩ := hin hn
    have rr : (r : ℝ) ≤ 2 := by exact_mod_cast hr
    have ss : (s : ℝ) ≤ 2 := by exact_mod_cast hs'
    obtain ⟨rfl, rfl⟩ := meet hs hl he hg (by linarith [Nat.cast_nonneg (α := ℝ) r])
      (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) s]) (by linarith)
      (hpt.symm.trans hpu)
    have eq : r = s := by
      rcases lt_trichotomy r s with h | h | h
      · have : (r : ℝ) + 1 ≤ s := by exact_mod_cast h
        linarith
      · exact h
      · have : (s : ℝ) + 1 ≤ r := by exact_mod_cast h
        linarith
    subst s
    apply hne
    ext x
    have hx := Set.ext_iff.mp (ha.trans hc.symm) x.val
    simpa [Fin.val_inj] using hx
  intro a b c d hab hcd hne p hp
  exact ⟨endpoint a b c d hab hcd hne p hp.1 hp.2,
    endpoint c d a b hcd hab (Ne.symm hne) p hp.2 hp.1⟩

/-! ### A polynomial-time edge-list emitter -/

-- The two scans read the unary field before the first zero and the tail after it.
private def field (keep : Bool) := StreamScan.scan (fun done b =>
  (done || !b, if done == keep && (done || b) then [b] else [])) (fun _ => []) false

private theorem field_spec (k : ℕ) (bs : List Bool) :
    field false (List.replicate k true ++ false :: bs) = List.replicate k true ∧
    field true (List.replicate k true ++ false :: bs) = bs := by
  let step := fun (keep done b : Bool) =>
    (done || !b, if done == keep && (done || b) then [b] else [])
  have tail (keep : Bool) : StreamScan.scan (step keep) (fun _ => []) true bs =
      if keep then bs else [] := by
    induction bs with
    | nil => simp [StreamScan.scan]
    | cons b bs ih =>
      rw [StreamScan.scan]
      cases keep
      · exact ih
      · exact congrArg (b :: ·) ih
  induction k with
  | zero =>
    change StreamScan.scan (step false) _ true bs = [] ∧ StreamScan.scan (step true) _ true bs = bs
    exact ⟨tail false, tail true⟩
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    exact ⟨congrArg (true :: ·) ih.1, ih.2⟩

private def make (m n : ℕ) (b : List Bool) :=
  splitGraph (m * (2 * n) * 10) (edges m (2 * n) b) (target m n)

private def emit (x : List Bool) : TriangleFreeIndependentSetInstance :=
  let rest := field true x
  let rows := field false rest
  let cols := field false x
  if decide (rows.length = 0) then (1, [], 1)
  else make rows.length cols.length (field true rest)

section

variable {α : Type} [BitstringEncoding α]

private theorem polyRead {b : α → List Bool} {k : α → ℕ} (hb : PolyRaw b) (hk : PolyRaw k) :
    PolyRaw fun a => (b a).getD (k a) false := by
  refine (((hb.pair hk).comp PolyRaw.dropTakeOne).comp
    (PolyRaw.of_bits (FrameLoop.polyHead polyId))).congr ?_
  intro a
  simp [List.headD_eq_head?_getD, List.head?_eq_getElem?,
    List.getElem?_drop, List.getD_eq_getElem?_getD]

private theorem polyPlace {w i j : α → ℕ} {e : α → Edge} (hw : PolyRaw w)
    (hi : PolyRaw i) (hj : PolyRaw j) (he : PolyRaw e) :
    PolyRaw fun a => place (w a) (i a) (j a) (e a) := by
  have base := ((hi.natMul hw).natAdd hj).natMul (PolyRaw.const 10)
  have test := ((he.comp PolyRaw.snd).pair (PolyRaw.const 28)).comp PolyRaw.natEq
  refine ((base.natAdd (he.comp PolyRaw.fst)).pair (base.natAdd (test.ite
    ((hw.natMul (PolyRaw.const 10)).natAdd (PolyRaw.const 8)) (he.comp PolyRaw.snd)))).congr ?_
  intro a
  simp [place, vertex]

private theorem polyBlock {m w i j : α → ℕ} {b : α → List Bool} (hm : PolyRaw m)
    (hw : PolyRaw w) (hb : PolyRaw b) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw fun a => block (m a) (w a) (b a) (i a) (j a) := by
  have hit := polyRead hb ((hi.natMul hw).natAdd hj)
  have down := ((hi.comp PolyRaw.succ).pair hm).comp PolyRaw.natLt
  have right := ((hj.comp PolyRaw.succ).pair hw).comp PolyRaw.natLt
  have row := (hi.pair (PolyRaw.const 0)).comp PolyRaw.natEq
  have parity := (hj.pair (PolyRaw.const 2)).comp
    (show PolyRaw (fun p : ℕ × ℕ => p.1 % p.2) from BinaryNatArith.natMod_raw)
  have gate := row.boolOp (· && ·) ((parity.pair (PolyRaw.const 0)).comp PolyRaw.natEq)
  have ht : PolyRaw (fun a => switches (m a) (w a) (b a) (i a) (j a)) :=
    ((((PolyRaw.const core).append (hit.ite PolyRaw.nil (PolyRaw.const [(0, 6)]))).append
      (down.ite (PolyRaw.const [(3, 9), (4, 9), (9, 28)]) PolyRaw.nil)).append
      (right.ite (PolyRaw.const [(7, 16)]) PolyRaw.nil)).append
      (gate.ite (PolyRaw.const [(8, 18)]) PolyRaw.nil)
  exact PolyRaw.listMap (f := fun a => place (w a) (i a) (j a)) ht
    (polyPlace (PolyRaw.fst.comp hw) (PolyRaw.fst.comp hi) (PolyRaw.fst.comp hj) PolyRaw.snd)

private theorem polyEdges {m w : α → ℕ} {b : α → List Bool} (hm : PolyRaw m)
    (hw : PolyRaw w) (hb : PolyRaw b) (rows : PolyRaw fun a => List.range (m a))
    (cols : PolyRaw fun a => List.range (w a)) : PolyRaw fun a => edges (m a) (w a) (b a) := by
  refine PolyRaw.listFlatMap (f := fun a i => (List.range (w a)).flatMap
    (block (m a) (w a) (b a) i)) rows ?_
  exact PolyRaw.listFlatMap (f := fun p : α × ℕ => block (m p.1) (w p.1) (b p.1) p.2)
    (PolyRaw.fst.comp cols) (polyBlock (PolyRaw.fst.comp (PolyRaw.fst.comp hm))
      (PolyRaw.fst.comp (PolyRaw.fst.comp hw)) (PolyRaw.fst.comp (PolyRaw.fst.comp hb))
      (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd)

private theorem polySplit {m k : α → ℕ} {es : α → List Edge} (hm : PolyRaw m)
    (he : PolyRaw es) (hk : PolyRaw k) : PolyRaw fun a => splitGraph (m a) (es a) (k a) := by
  have len := he.comp PolyRaw.length
  refine (hm.natAdd ((PolyRaw.const 2).natMul len)).pair (PolyRaw.pair ?_ (hk.natAdd len))
  refine PolyRaw.listFlatMapIdx (f := fun a p =>
    [(p.1.1, m a + 2 * p.2), (m a + 2 * p.2, m a + 2 * p.2 + 1),
      (m a + 2 * p.2 + 1, p.1.2)]) he ?_
  have lo : PolyRaw (fun p : α × Link => m p.1 + 2 * p.2.2) :=
    (PolyRaw.fst.comp hm).natAdd ((PolyRaw.const 2).natMul PolyRaw.snd_snd)
  have hi := lo.comp PolyRaw.succ
  exact ((PolyRaw.snd_fst.comp PolyRaw.fst).pair lo).cons
    ((lo.pair hi).cons ((hi.pair (PolyRaw.snd_fst.comp PolyRaw.snd)).singleton))

end

private theorem emit_poly : IsPolyTime emit := by
  have first : PolyRaw (field false) := PolyRaw.of_bits (StreamScan.polyScan _ _ _)
  have rest : PolyRaw (field true) := PolyRaw.of_bits (StreamScan.polyScan _ _ _)
  have rows := rest.comp first
  have m := rows.comp PolyRaw.length
  have n := first.comp PolyRaw.length
  have w := (PolyRaw.const 2).natMul n
  have cols : PolyRaw fun a => List.range (2 * (field false a).length) := by
    refine ((first.append first).comp PolyRaw.rangeLength).congr ?_
    intro a; simp [two_mul]
  have es := polyEdges m w (rest.comp rest) (rows.comp PolyRaw.rangeLength) cols
  have cells := m.natMul w
  exact (((m.pair (PolyRaw.const 0)).comp PolyRaw.natEq).ite
    (PolyRaw.const ((1, [], 1) : TriangleFreeIndependentSetInstance))
    (polySplit (cells.natMul (PolyRaw.const 10)) es
      (((cells.natMul (PolyRaw.const 4)).natAdd m).natAdd n))).isPolyTime

/-! ### Correctness on all bit strings -/

private theorem split_correct {m w k : ℕ} {es : List Edge} (hs : Simple m es)
    (hl : ∀ e ∈ es, Located w patterns e.1 e.2) (hk : 0 < k) (hk' : k ≤ m) :
    WellFormed (splitGraph m es k) ∧
      (TriangleFreeIndependentSetFeasible (splitGraph m es k) ↔ Picks m es k) := by
  have hb (e) (he : e ∈ es) : e.1 < m ∧ e.2 < m :=
    ⟨(hs.2 e he).1, (hs.2 e he).2.1⟩
  have ht := simple_split hb
  refine ⟨⟨ht, ⟨m, es, hs, ⟨SimpleGraph.Iso.refl⟩⟩, split_planar hs hl k, ?_, ?_⟩,
    (feasible_iff ht).trans ?_⟩
  · change 0 < k + es.length
    omega
  · change k + es.length ≤ m + 2 * es.length
    omega
  · simpa only [List.nil_append] using split_picks k hb [] (by simp)

private theorem make_correct {φ : CNF} {n : ℕ} (hm : 0 < φ.length) (hn : 0 < n)
    (hφ : ∀ c ∈ φ, c.length ≤ n) :
    let out := make φ.length n (paddedBits n φ)
    (WellFormed out ∧ TriangleFreeIndependentSetFeasible out) ↔ ∃ a, cnfSat φ a := by
  have hk : 0 < target φ.length n := by unfold target; omega
  have hk' : target φ.length n ≤ φ.length * (2 * n) * 10 := by
    have := Nat.le_mul_of_pos_left (2 * n) hm
    have := Nat.le_mul_of_pos_right φ.length (show 0 < 2 * n by omega)
    unfold target
    omega
  obtain ⟨hw, hf⟩ := split_correct (edges_simple hn (paddedBits n φ))
    (fun _ h => edge_located h) hk hk'
  exact (and_iff_right hw).trans (hf.trans (grid_iff hm hn hφ))

private theorem singleton_yes : WellFormed (1, [], 1) ∧
    TriangleFreeIndependentSetFeasible (1, [], 1) := by
  obtain ⟨hw, hf⟩ := split_correct (w := 1) (m := 1) (k := 1) (es := [])
    (by simp [Simple]) (by simp) (by decide) le_rfl
  exact ⟨hw, hf.mpr ⟨fun _ => 1, fun _ => le_rfl, by simp [Free], by simp⟩⟩

private def reduceDense (x : List Bool) : List Bool := bitEncode (emit (padDense x))

private theorem reduceDense_correct (x : List Bool) :
    denseSatDec x = independentSetTwoSubdivisionPlanarDec (reduceDense x) := by
  classical
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, independentSetTwoSubdivisionPlanarDec, reduceDense,
    bitDecode_bitEncode, decide_eq_true_eq]
  change (∃ a, cnfSat (decodeCNF x) a) ↔ _
  by_cases h : decodeCNF x = []
  · rw [show padDense x = [] by simp [padDense, h], h]
    exact ⟨fun _ => singleton_yes, fun _ => ⟨[], by simp [cnfSat]⟩⟩
  · obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length (w := x) (by simp [h])
    have out : emit (padDense x) = make (decodeCNF x).length (x.length / 2)
        (paddedBits (x.length / 2) (decodeCNF x)) := by
      simp only [padDense, show (decodeCNF x).isEmpty = false by simp [h], Bool.false_eq_true,
        ↓reduceIte, emit, (field_spec _ _).1, (field_spec _ _).2, List.length_replicate,
        decide_eq_true_eq, hm.ne']
    rw [out]
    exact (make_correct hm hn (decodeCNF_clause_length_le x)).symm

/-- **SAT reduces to INDEPENDENT SET on 2-subdivision ∩ planar graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: per ISGCI (graphclasses.org, class gc_675, 2-subdivision ∩
planar), Independent set is NP-complete; the reduction is Poljak (1974), p. 308 (replacing every
edge by a path of three edges raises the stability number by the number of edges). -/
public theorem satDec_polyManyOneRed_independentSetTwoSubdivisionPlanar :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec independentSetTwoSubdivisionPlanarDec := by
  have hp : IsPolyTime reduceDense :=
    (isPolyTime_padDense.comp emit_poly).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
  exact (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard Cslib.CookLevin.satDec
    SatVerifier.Machine.cook_levin_SAT_np_complete.1).trans ⟨reduceDense, hp, reduceDense_correct⟩

end MetaMathlibExt.Complexity.NPComplete.IndependentSetTwoSubdivisionPlanar
