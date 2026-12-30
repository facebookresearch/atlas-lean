/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IntegralFlowHomologousArcsUnitCapacitiesDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# From SAT to integral flow with homologous arcs and unit capacities

The reduction starts from the graph that `CSLibExt.Complexity.NPComplete.GraphColoring.Hardness`
computes from a bit string, which is 3-colorable exactly when the string encodes a satisfiable
formula, and uses only its list of edges. The construction below is derived here.

The network has the source `0`, the sink `1`, and five vertices for the edge `(u, v)` at position
`k` of the list: `5k + 2` and `5k + 3` for the ends `u` and `v`, and `5k + 4`, `5k + 5`, `5k + 6`
for the three colors. Its arcs are `0 → 1` and, for every edge, the arcs from `0` to the two ends,
from each end to each color, and from each color back to `0`. The requirement is `1`.

* Only the arc `0 → 1` enters the sink, so it carries one unit. It is homologous to the arcs from
  `0` to the ends, so every end receives one unit and passes it on to a color.
* The arc that leaves a color has capacity `1`, so the two ends of an edge pick different colors.
* The arcs to the same color from two ends at the same graph vertex are homologous, so the color
  depends only on the graph vertex.

The units that pass through the colors return to the source, where flow need not be conserved.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcsUnitCapacities

open IntegralFlowHomologousArcs
  (IntegralFlowHomologousArcsInstance IntegralFlowHomologousArcsFeasible arcs capacity)
open BitstringEncoding Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Finset (range)

private abbrev Edges := List (ℕ × ℕ)

/-- The arcs for the edge at position `k`. -/
private def block (k : ℕ) : Edges :=
  [(0, 5 * k + 2), (0, 5 * k + 3),
    (5 * k + 2, 5 * k + 4), (5 * k + 2, 5 * k + 5), (5 * k + 2, 5 * k + 6),
    (5 * k + 3, 5 * k + 4), (5 * k + 3, 5 * k + 5), (5 * k + 3, 5 * k + 6),
    (5 * k + 4, 0), (5 * k + 5, 0), (5 * k + 6, 0)]

/-- All arcs of the network. -/
private def links (es : Edges) : Edges :=
  (0, 1) :: (List.range es.length).flatMap block

/-- One triple for each end of each edge: the graph vertex at this end, the network vertex for the
end, and the first of the three network vertices for the colors of the edge. -/
private def ends (es : Edges) : List (ℕ × ℕ × ℕ) :=
  es.zipIdx.flatMap fun e =>
    [(e.1.1, 5 * e.2 + 2, 5 * e.2 + 4), (e.1.2, 5 * e.2 + 3, 5 * e.2 + 4)]

/-- The homologous pairs of arcs. -/
private def homologous (es : Edges) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (ends es).flatMap fun a =>
    ((0, 1), (0, a.2.1)) :: (ends es).flatMap fun b =>
      if decide (a.1 = b.1) then
        (List.range 3).map fun i => ((a.2.1, a.2.2 + i), (b.2.1, b.2.2 + i))
      else []

/-- The instance for an edge list: the network described above, with unit capacities, source `0`,
sink `1` and requirement `1`. -/
private def network (es : Edges) : IntegralFlowHomologousArcsInstance :=
  (5 * es.length + 2, (links es).map fun a => (a.1, a.2, 1), 0, 1, 1, homologous es)

variable {es : Edges} {w p q x y : ℕ}

/-! ### The network is well formed -/

private theorem arcs_network (es : Edges) : arcs (network es) = links es := by
  simp [arcs, network, Function.comp_def]

private theorem mem_block {k : ℕ} : (x, y) ∈ block k ↔
    x = 0 ∧ (y = 5 * k + 2 ∨ y = 5 * k + 3) ∨
      (x = 5 * k + 2 ∨ x = 5 * k + 3) ∧ 5 * k + 4 ≤ y ∧ y < 5 * k + 7 ∨
      5 * k + 4 ≤ x ∧ x < 5 * k + 7 ∧ y = 0 := by
  simp only [block, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  omega

private theorem mem_links : (x, y) ∈ links es ↔ x = 0 ∧ y = 1 ∨ ∃ k < es.length,
    x = 0 ∧ (y = 5 * k + 2 ∨ y = 5 * k + 3) ∨
      (x = 5 * k + 2 ∨ x = 5 * k + 3) ∧ 5 * k + 4 ≤ y ∧ y < 5 * k + 7 ∨
      5 * k + 4 ≤ x ∧ x < 5 * k + 7 ∧ y = 0 := by
  simp only [links, List.mem_cons, Prod.mk.injEq, List.mem_flatMap, List.mem_range, mem_block]

private theorem mem_ends : (w, p, q) ∈ ends es ↔ ∃ k < es.length, q = 5 * k + 4 ∧
    (w = (es.getD k (0, 0)).1 ∧ p = 5 * k + 2 ∨ w = (es.getD k (0, 0)).2 ∧ p = 5 * k + 3) := by
  simp only [ends, List.mem_flatMap, Prod.exists, List.mk_mem_zipIdx_iff_getElem?, List.mem_cons,
    Prod.mk.injEq, List.not_mem_nil, or_false, List.getD_eq_getElem?_getD]
  constructor
  · rintro ⟨u, v, k, hk, h⟩
    refine ⟨k, (List.getElem?_eq_some_iff.mp hk).1, ?_⟩
    simp only [hk, Option.getD_some]
    omega
  · rintro ⟨k, hk, h⟩
    refine ⟨es[k].1, es[k].2, k, List.getElem?_eq_getElem hk, ?_⟩
    simp only [List.getElem?_eq_getElem hk, Option.getD_some] at h
    omega

private theorem mem_homologous {a b : ℕ × ℕ} : (a, b) ∈ homologous es ↔
    ∃ w p q, (w, p, q) ∈ ends es ∧ (a = (0, 1) ∧ b = (0, p) ∨
      ∃ p' q', (w, p', q') ∈ ends es ∧ ∃ i < 3, a = (p, q + i) ∧ b = (p', q' + i)) := by
  simp only [homologous, List.mem_flatMap, List.mem_cons, Prod.exists, Prod.mk.injEq,
    decide_eq_true_eq, List.mem_ite_nil_right, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨w, p, q, h, h' | ⟨_, p', q', hb, rfl, i, hi, ha, hb'⟩⟩
    · exact ⟨w, p, q, h, .inl h'⟩
    · exact ⟨w, p, q, h, .inr ⟨p', q', hb, i, hi, ha.symm, hb'.symm⟩⟩
  · rintro ⟨w, p, q, h, h' | ⟨p', q', hb, i, hi, ha, hb'⟩⟩
    · exact ⟨w, p, q, h, .inl h'⟩
    · exact ⟨w, p, q, h, .inr ⟨w, p', q', hb, rfl, i, hi, ha.symm, hb'.symm⟩⟩

private theorem nodup_links (es : Edges) : (links es).Nodup := by
  refine List.nodup_cons.mpr ⟨?_, List.nodup_flatMap.mpr ⟨fun k _ => by simp [block],
    List.pairwise_lt_range.imp fun hlt => ?_⟩⟩
  · simp only [List.mem_flatMap, mem_block]
    omega
  · rintro ⟨x, y⟩ hx hy
    rw [mem_block] at hx hy
    omega

private theorem wellFormed_network (es : Edges) : WellFormed (network es) := by
  have unit : ∀ a ∈ (network es).2.1, a.2.2 = 1 := fun a ha => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    rfl
  refine ⟨⟨?_, fun a ha => (unit a ha).symm ▸ Nat.one_pos, Nat.succ_pos _,
    show 1 < 5 * es.length + 2 by omega, Nat.one_pos, ?_⟩, unit⟩ <;> rw [arcs_network]
  · refine ⟨nodup_links es, ?_⟩
    rintro ⟨x, y⟩ h
    change x < 5 * es.length + 2 ∧ y < 5 * es.length + 2 ∧ x ≠ y
    obtain h | ⟨k, hk, h⟩ := mem_links.mp h <;> omega
  · have choice {w p q i : ℕ} (h : (w, p, q) ∈ ends es) (hi : i < 3) : (p, q + i) ∈ links es := by
      obtain ⟨k, hk, rfl, h⟩ := mem_ends.mp h
      exact mem_links.mpr (.inr ⟨k, hk, by omega⟩)
    rintro ⟨a, b⟩ h
    obtain ⟨w, p, q, hw, ⟨rfl, rfl⟩ | ⟨p', q', hw', i, hi, rfl, rfl⟩⟩ := mem_homologous.mp h
    · obtain ⟨k, hk, -, h⟩ := mem_ends.mp hw
      exact ⟨mem_links.mpr (.inl ⟨rfl, rfl⟩), mem_links.mpr (.inr ⟨k, hk, by omega⟩)⟩
    · exact ⟨choice hw hi, choice hw' hi⟩

/-! ### Feasible flows as functions on the natural numbers -/

private theorem capacity_unit {i : IntegralFlowHomologousArcsInstance}
    (hu : ∀ a ∈ i.2.1, a.2.2 = 1) (x y : ℕ) :
    capacity i x y = if (x, y) ∈ arcs i then 1 else 0 := by
  unfold capacity arcs
  cases h : i.2.1.find? fun a => a.1 = x ∧ a.2.1 = y with
  | none =>
    refine (ite_eq_right fun hm => ?_).symm
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
    exact List.find?_eq_none.mp h a ha (decide_eq_true (Prod.mk.inj he))
  | some a =>
    have ha : a.1 = x ∧ a.2.1 = y := by simpa using List.find?_some h
    have hm := List.mem_of_find?_eq_some h
    exact (hu a hm).trans (ite_eq_left (List.mem_map.mpr ⟨a, hm, Prod.ext ha.1 ha.2⟩)).symm

private theorem feasible_iff {i : IntegralFlowHomologousArcsInstance} (hw : WellFormed i) :
    IntegralFlowHomologousArcsFeasible i ↔ ∃ g : ℕ → ℕ → ℕ,
      (∀ x y, g x y ≤ if (x, y) ∈ arcs i then 1 else 0) ∧
      (∀ v < i.1, v ≠ i.2.2.1 → v ≠ i.2.2.2.1 →
        ∑ x ∈ range i.1, g x v = ∑ y ∈ range i.1, g v y) ∧
      (∀ h ∈ i.2.2.2.2.2, g h.1.1 h.1.2 = g h.2.1 h.2.2) ∧
      i.2.2.2.2.1 + ∑ y ∈ range i.1, g i.2.2.2.1 y ≤ ∑ x ∈ range i.1, g x i.2.2.2.1 := by
  have cast (g : ℕ → ℕ) : ∑ u : Fin i.1, (g u : ℝ) = ((∑ x ∈ range i.1, g x : ℕ) : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range, Nat.cast_sum]
  constructor
  · rintro ⟨_, _, f, ⟨-, hcap, hcons⟩, hhom, hR⟩
    let g (x y : ℕ) := if h : x < i.1 ∧ y < i.1 then f ⟨x, h.1⟩ ⟨y, h.2⟩ else 0
    have hg (u v : Fin i.1) : f u v = g u v := by simp [g]
    simp only [hg, capacity_unit hw.2] at hcap hcons hhom hR
    refine ⟨g, fun x y => ?_, fun v hv h₁ h₂ => ?_, fun h hh => ?_, ?_⟩
    · by_cases h : x < i.1 ∧ y < i.1
      · exact_mod_cast hcap ⟨x, h.1⟩ ⟨y, h.2⟩
      · simp [g, h]
    · have := hcons ⟨v, hv⟩ (fun h => h₁ (congrArg Fin.val h)) (fun h => h₂ (congrArg Fin.val h))
      rw [cast fun x => g x v, cast fun y => g v y] at this
      exact_mod_cast this
    · obtain ⟨h₁, h₂⟩ := hw.1.2.2.2.2.2 h hh
      obtain ⟨a₁, a₂, -⟩ := hw.1.1.2 _ h₁
      obtain ⟨b₁, b₂, -⟩ := hw.1.1.2 _ h₂
      exact hhom h hh ⟨_, a₁⟩ ⟨_, a₂⟩ ⟨_, b₁⟩ ⟨_, b₂⟩ rfl rfl
    · rw [cast fun x => g x i.2.2.2.1, cast fun y => g i.2.2.2.1 y, le_sub_iff_add_le] at hR
      exact_mod_cast hR
  · rintro ⟨g, hcap, hcons, hhom, hR⟩
    refine ⟨hw.1.2.2.1, hw.1.2.2.2.1, fun u v => g u v, ⟨fun _ _ => Nat.cast_nonneg _,
      fun u v => ?_, fun v h₁ h₂ => ?_⟩, fun h hh u v u' v' h₁ h₂ => ?_, ?_⟩
    · change (g u v : ℝ) ≤ (capacity i u v : ℝ)
      rw [capacity_unit hw.2]
      exact_mod_cast hcap u v
    · rw [cast fun x => g x v, cast fun y => g v y]
      exact_mod_cast hcons v v.isLt (fun h => h₁ (Fin.ext h)) (fun h => h₂ (Fin.ext h))
    · have := hhom h hh
      rwa [← h₁, ← h₂] at this
    · rw [cast fun x => g x i.2.2.2.1, cast fun y => g i.2.2.2.1 y, le_sub_iff_add_le]
      exact_mod_cast hR

/-! ### A feasible flow gives a coloring -/

private theorem coloring_of_feasible (h : IntegralFlowHomologousArcsFeasible (network es)) :
    ∃ c, ColProper c es := by
  obtain ⟨g, hcap, hcons, hhom, hR⟩ := (feasible_iff (wellFormed_network es)).mp h
  rw [arcs_network] at hcap
  change ∀ v < 5 * es.length + 2, v ≠ 0 → v ≠ 1 →
    ∑ x ∈ range (5 * es.length + 2), g x v = ∑ y ∈ range (5 * es.length + 2), g v y at hcons
  change 1 + _ ≤ ∑ x ∈ range (5 * es.length + 2), g x 1 at hR
  have support {x y : ℕ} (hg : g x y ≠ 0) : (x, y) ∈ links es := by
    by_contra hn
    exact hg (by simpa [hn] using hcap x y)
  have sink : g 0 1 ≠ 0 := by
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ x ∈ range (5 * es.length + 2), g x 1 ≠ 0 by omega)
    obtain rfl : x = 0 := by obtain h | ⟨j, -, h⟩ := mem_links.mp (support hx) <;> omega
    exact hx
  -- Every end receives a unit, so it sends one to some color, the same at every end at `w`.
  have choice (w : ℕ) : ∃ i : Fin 3, ∀ p q, (w, p, q) ∈ ends es → g p (q + i) ≠ 0 := by
    by_cases h : ∃ p q, (w, p, q) ∈ ends es
    · obtain ⟨p, q, hz⟩ := h
      have hp : g 0 p ≠ 0 := by
        rwa [← hhom ((0, 1), (0, p)) (mem_homologous.mpr ⟨w, p, q, hz, .inl ⟨rfl, rfl⟩⟩)]
      obtain ⟨k, hk, hq, hw⟩ := mem_ends.mp hz
      have hle := Finset.single_le_sum (f := fun x => g x p) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.succ_pos (5 * es.length + 1)))
      rw [hcons p (by omega) (by omega) (by omega)] at hle
      obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (show ∑ y ∈ range (5 * es.length + 2), g p y ≠ 0 by omega)
      obtain ⟨i, hi, rfl⟩ : ∃ i < 3, y = q + i := by
        obtain h | ⟨j, -, h⟩ := mem_links.mp (support hy)
        · omega
        · exact ⟨y - q, by omega, by omega⟩
      refine ⟨⟨i, hi⟩, fun p' q' hz' => ?_⟩
      rwa [← hhom ((p, q + i), (p', q' + i))
        (mem_homologous.mpr ⟨w, p, q, hz, .inr ⟨p', q', hz', i, hi, rfl, rfl⟩⟩)]
    · exact ⟨0, fun p q hz => (h ⟨p, q, hz⟩).elim⟩
  choose c hc using choice
  refine ⟨c, fun e he heq => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
  rw [← List.getD_eq_getElem es (0, 0) hk] at heq
  have hu := hc _ _ _ (mem_ends.mpr ⟨k, hk, rfl, .inl ⟨rfl, rfl⟩⟩)
  have hv := hc _ _ _ (mem_ends.mpr ⟨k, hk, rfl, .inr ⟨rfl, rfl⟩⟩)
  rw [← heq] at hv
  -- Two units would enter the vertex of this color, whose only outgoing arc has capacity one.
  have hi := (c (es.getD k (0, 0)).1).isLt
  generalize hr : 5 * k + 4 + (c (es.getD k (0, 0)).1).val = r at hu hv
  have hin := Finset.add_le_sum (s := range (5 * es.length + 2)) (f := fun x => g x r)
    (fun _ _ => Nat.zero_le _) (i := 5 * k + 2) (j := 5 * k + 3)
    (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) (by omega)
  have hout : ∑ y ∈ range (5 * es.length + 2), g r y = g r 0 := by
    refine Finset.sum_eq_single 0 (fun y _ hy => ?_) (by simp)
    by_contra hg
    obtain h | ⟨j, -, h⟩ := mem_links.mp (support hg) <;> omega
  have hle : g r 0 ≤ 1 := (hcap r 0).trans (by split <;> omega)
  have := hcons r (by omega) (by omega) (by omega)
  omega

/-! ### A coloring gives a feasible flow -/

variable {c : ℕ → Fin 3}

/-- The arcs of the closed walks from `0` through one end of the edge at position `k` and the color
`i`, and through its other end and the color `j`. -/
private def Walk (i j k x y : ℕ) : Prop :=
  x = 0 ∧ (y = 5 * k + 2 ∨ y = 5 * k + 3) ∨
    x = 5 * k + 2 ∧ y = 5 * k + 4 + i ∨ x = 5 * k + 3 ∧ y = 5 * k + 4 + j ∨
    (x = 5 * k + 4 + i ∨ x = 5 * k + 4 + j) ∧ y = 0

/-- The arcs that carry a unit for the coloring `c`. -/
private def Used (c : ℕ → Fin 3) (es : Edges) (x y : ℕ) : Prop :=
  x = 0 ∧ y = 1 ∨ ∃ k < es.length,
    Walk (c (es.getD k (0, 0)).1) (c (es.getD k (0, 0)).2) k x y

private theorem Used.mem (h : Used c es x y) : (x, y) ∈ links es := by
  refine mem_links.mpr (h.imp_right ?_)
  rintro ⟨k, hk, h⟩
  have h₁ := (c (es.getD k (0, 0)).1).isLt
  have h₂ := (c (es.getD k (0, 0)).2).isLt
  unfold Walk at h
  exact ⟨k, hk, by omega⟩

private theorem used_iff {k : ℕ} (hk : k < es.length)
    (h : 5 * k + 2 ≤ x ∧ x < 5 * k + 7 ∨ 5 * k + 2 ≤ y ∧ y < 5 * k + 7) :
    Used c es x y ↔ Walk (c (es.getD k (0, 0)).1) (c (es.getD k (0, 0)).2) k x y := by
  refine ⟨?_, fun h => .inr ⟨k, hk, h⟩⟩
  rintro (h' | ⟨j, -, h'⟩)
  · omega
  · have h₁ := (c (es.getD j (0, 0)).1).isLt
    have h₂ := (c (es.getD j (0, 0)).2).isLt
    obtain rfl : j = k := by
      unfold Walk at h'
      omega
    exact h'

open Classical in
/-- When the colors differ, the walks enter and leave every vertex other than `0` equally often. -/
private theorem walk_conserved {i j k n v : ℕ} (hij : i ≠ j) (hi : i < 3) (hj : j < 3)
    (hk : 5 * k + 7 ≤ n) (hv : v ≠ 0) :
    ∑ x ∈ range n, (if Walk i j k x v then 1 else 0) =
      ∑ y ∈ range n, if Walk i j k v y then 1 else 0 := by
  let P := v = 5 * k + 2 ∨ v = 5 * k + 3 ∨ v = 5 * k + 4 + i ∨ v = 5 * k + 4 + j
  have hin (x : ℕ) : Walk i j k x v ↔ x = (if v < 5 * k + 4 then 0 else
      if v = 5 * k + 4 + i then 5 * k + 2 else 5 * k + 3) ∧ P := by
    unfold Walk P
    split_ifs <;> omega
  have hout (y : ℕ) : Walk i j k v y ↔ y = (if v = 5 * k + 2 then 5 * k + 4 + i else
      if v = 5 * k + 3 then 5 * k + 4 + j else 0) ∧ P := by
    unfold Walk P
    split_ifs <;> omega
  simp only [hin, hout]
  by_cases hP : P
  · simp only [hP, and_true, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs <;> omega
  · simp [hP]

private theorem feasible_of_coloring (hc : ColProper c es) :
    IntegralFlowHomologousArcsFeasible (network es) := by
  classical
  refine (feasible_iff (wellFormed_network es)).mpr
    ⟨fun x y => if Used c es x y then 1 else 0, fun x y => ?_, fun v hv h₀ h₁ => ?_, ?_, ?_⟩
  · rw [arcs_network]
    by_cases h : Used c es x y
    · simp [h, h.mem]
    · simp [h]
  · change v < 5 * es.length + 2 at hv
    change v ≠ 0 at h₀
    change v ≠ 1 at h₁
    obtain ⟨k, hk, hv'⟩ : ∃ k < es.length, 5 * k + 2 ≤ v ∧ v < 5 * k + 7 :=
      ⟨(v - 2) / 5, by omega, by omega, by omega⟩
    simp only [used_iff hk (.inl hv'), used_iff hk (.inr hv')]
    have hne := hc _ (List.getD_eq_getElem es (0, 0) hk ▸ List.getElem_mem hk)
    exact walk_conserved (Fin.val_ne_of_ne hne) (Fin.isLt _) (Fin.isLt _)
      (show 5 * k + 7 ≤ 5 * es.length + 2 by omega) h₀
  · rintro ⟨s, t⟩ h
    suffices Used c es s.1 s.2 ↔ Used c es t.1 t.2 by simp only [this]
    obtain ⟨w, p, q, hz, ⟨rfl, rfl⟩ | ⟨p', q', hz', i, hi, rfl, rfl⟩⟩ := mem_homologous.mp h
    · obtain ⟨k, hk, -, h⟩ := mem_ends.mp hz
      exact iff_of_true (.inl ⟨rfl, rfl⟩) (.inr ⟨k, hk, .inl ⟨rfl, h.imp And.right And.right⟩⟩)
    · have choice {p q : ℕ} (hz : (w, p, q) ∈ ends es) : Used c es p (q + i) ↔ i = c w := by
        obtain ⟨k, hk, rfl, hw⟩ := mem_ends.mp hz
        rw [used_iff hk (.inr (by omega)), Walk]
        rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      exact (choice hz).trans (choice hz').symm
  · have hout (y : ℕ) : ¬ Used c es 1 y := fun h => by
      obtain h | ⟨j, -, h⟩ := mem_links.mp h.mem <;> omega
    change 1 + ∑ y ∈ range (5 * es.length + 2), (if Used c es 1 y then 1 else 0) ≤
      ∑ x ∈ range (5 * es.length + 2), if Used c es x 1 then 1 else 0
    simp only [hout, ite_false, Finset.sum_const_zero, add_zero]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.succ_pos (5 * es.length + 1))))
    rw [ite_eq_left (.inl ⟨rfl, rfl⟩)]

/-! ### The network is computable in polynomial time -/

open PolyRaw (pair fst snd snd_fst snd_snd natAdd natMul const singleton cons listMap listFlatMap)

private theorem polyVertex {α : Type} [BitstringEncoding α] {k : α → ℕ} (hk : PolyRaw k) (j : ℕ) :
    PolyRaw fun a => 5 * k a + j := natAdd (natMul (const 5) hk) (const j)

private theorem polyBlock : PolyRaw block := by
  have h := polyVertex PolyRaw.id
  have zero : PolyRaw fun _ : ℕ => 0 := const 0
  exact cons (pair zero (h 2)) <| cons (pair zero (h 3)) <|
    cons (pair (h 2) (h 4)) <| cons (pair (h 2) (h 5)) <| cons (pair (h 2) (h 6)) <|
    cons (pair (h 3) (h 4)) <| cons (pair (h 3) (h 5)) <| cons (pair (h 3) (h 6)) <|
    cons (pair (h 4) zero) <| cons (pair (h 5) zero) <| singleton (pair (h 6) zero)

private theorem polyLinks : PolyRaw links :=
  cons (const (0, 1)) (listFlatMap (f := fun _ => block) PolyRaw.rangeLength (snd.comp polyBlock))

private theorem polyEnds : PolyRaw ends := by
  have h := polyVertex (α := Edges × (ℕ × ℕ) × ℕ) snd_snd
  exact PolyRaw.listFlatMapIdx (h := id)
    (f := fun _ e => [(e.1.1, 5 * e.2 + 2, 5 * e.2 + 4), (e.1.2, 5 * e.2 + 3, 5 * e.2 + 4)])
    PolyRaw.id (cons (pair (snd_fst.comp fst) (pair (h 2) (h 4)))
      (singleton (pair (snd_fst.comp snd) (pair (h 3) (h 4)))))

private theorem polyHomologous : PolyRaw homologous := by
  have color {α : Type} [BitstringEncoding α] {f : α → ℕ × ℕ × ℕ} (hf : PolyRaw f) :
      PolyRaw fun p : α × ℕ => ((f p.1).2.1, (f p.1).2.2 + p.2) :=
    pair ((fst.comp hf).comp snd_fst) (natAdd ((fst.comp hf).comp snd_snd) snd)
  refine listFlatMap (f := fun es a => ((0, 1), (0, a.2.1)) :: (ends es).flatMap fun b =>
      if decide (a.1 = b.1) then
        (List.range 3).map fun i => ((a.2.1, a.2.2 + i), (b.2.1, b.2.2 + i))
      else []) polyEnds ?_
  refine cons (pair (const (0, 1)) (pair (const 0) (snd.comp snd_fst))) ?_
  refine listFlatMap (h := fun p : Edges × ℕ × ℕ × ℕ => ends p.1) (f := fun p b =>
      if decide (p.2.1 = b.1) then
        (List.range 3).map fun i => ((p.2.2.1, p.2.2.2 + i), (b.2.1, b.2.2 + i))
      else []) (fst.comp polyEnds) ?_
  exact PolyRaw.ite ((pair ((fst.comp snd).comp fst) (snd.comp fst)).comp PolyRaw.natEq)
    (listMap (f := fun (p : (Edges × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ) i =>
      ((p.1.2.2.1, p.1.2.2.2 + i), (p.2.2.1, p.2.2.2 + i))) (const (List.range 3))
      (pair (color (fst.comp snd)) (color snd))) PolyRaw.nil

private theorem polyNetwork : PolyRaw network := by
  have harcs : PolyRaw fun es => (links es).map fun a => (a.1, a.2, 1) :=
    listMap (f := fun _ (a : ℕ × ℕ) => (a.1, a.2, 1)) polyLinks
      (pair snd_fst (pair snd_snd (const 1)))
  exact pair (polyVertex PolyRaw.length 2) (pair harcs (pair (const 0) (pair (const 1)
    (pair (const 1) polyHomologous))))

open GraphColoring (graphColoringDec)
open GraphColoring.Hardness GraphColoring.Transducer

/-- **SAT reduces to INTEGRAL FLOW WITH HOMOLOGOUS ARCS with unit capacities.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND35], comment; Even, Itai and
Shamir (1976). -/
public theorem satDec_polyManyOneRed_integralFlowHomologousArcsUnitCapacities :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec integralFlowHomologousArcsUnitCapacitiesDec := by
  obtain ⟨F, hF, henc⟩ := (snd_fst (β := ℕ) (γ := Edges) (δ := ℕ)).comp polyNetwork
  refine ⟨F ∘ convF ∘ reduceCol, (isPolyTime_reduceCol.comp isPolyTime_convF).comp hF, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hw := wellFormed_target (n := n) (es := es) fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx, convF_encodeE,
    henc, ← graphColoringDec_target hb, Bool.eq_iff_iff]
  simp only [graphColoringDec, integralFlowHomologousArcsUnitCapacitiesDec, bitDecode_bitEncode,
    decide_eq_true_eq, hw, wellFormed_network, true_and]
  refine (colorable_iff_exists_colProper fun e he => ?_).trans
    ⟨fun ⟨_, hc⟩ => feasible_of_coloring hc, coloring_of_feasible⟩
  exact ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩

end MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcsUnitCapacities
