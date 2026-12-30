/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinBisectionUnitDiskGraphsDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinBisectionUnitDiskGraphsMemNP
import CSLibExt.Complexity.NPComplete.UniformSparsestCutSatDecPolyManyOneRedUniformSparsestCut
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to MINIMUM BISECTION on unit disk graphs

Use a square array of crossings, one row and one column per input vertex. Large cliques
force agreement along each wire. A switch on the diagonal ties the two wires of a vertex
together. Elsewhere, two wires of different colors pay a fixed charge for meeting, doubled
when the cell represents an input edge. Balance fixes the number of meetings of different
colors, leaving precisely the input cut to minimize.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinBisectionUnitDiskGraphs

open MetaMathlibExt BitstringEncoding
open PlanarKMeans (RatCode point)
open MaxCutUnitDiskGraphs (MaxCutUnitDiskGraphsInstance toMaxCut)
open MinBisection (MinBisectionFeasible)

private abbrev Pair := ℕ × ℕ
private abbrev Edges := List Pair
private abbrev Vertex := Pair × Pair

/-! ### The crossing tile

A vertex records a cell, a site in that cell and a copy number. Sites 0, 1, 2, 3 are
large anchors on the left, right, bottom and top. Sites 4 and 5 form the vertical bridge;
6 and 7 are the center and the switch. Coordinates here precede the small perturbation
that makes copies distinct.
-/

private def width (n : ℕ) := 4 * (n * n + n + 1)
private def mass (n : ℕ) := 4 * (width n * width n)
private def budget (n j : ℕ) := width n * (n * n + 2 * j)

private theorem scales {n j : ℕ} (hj : j < n) :
    0 < budget n j ∧ 2 * budget n j < width n * width n ∧ 2 * budget n j < mass n := by
  have hw : 0 < width n := by unfold width; omega
  have hn : 0 < n := by omega
  have h : 2 * budget n j < width n * width n := by
    rw [budget, mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left (by unfold width; omega) hw
  exact ⟨by unfold budget; positivity, h, by unfold mass; omega⟩

private def cells (n : ℕ) := List.range n ×ˢ List.range n
private def sites (n : ℕ) : List Pair :=
  ([0, 1, 2, 3] ×ˢ List.range (mass n)) ++ ([4, 5] ×ˢ List.range (width n)) ++ [(6, 0), (7, 0)]
private def vertices (n : ℕ) := cells n ×ˢ sites n

private theorem mem_cells {n : ℕ} {p : Pair} : p ∈ cells n ↔ p.1 < n ∧ p.2 < n := by
  cases p; simp [cells]

private theorem mem_vertex {n : ℕ} {p : Pair} {t k : ℕ} :
    (p, t, k) ∈ vertices n ↔ p ∈ cells n ∧
      (t < 4 ∧ k < mass n ∨ (t = 4 ∨ t = 5) ∧ k < width n ∨ (t = 6 ∨ t = 7) ∧ k = 0) := by
  rw [vertices, List.mem_product]
  apply and_congr_right
  intro _
  simp only [sites, List.mem_append, List.mem_product, List.mem_cons, List.not_mem_nil,
    List.mem_range, Prod.mk.injEq, or_false, or_assoc, or_and_right,
    show t < 4 ↔ t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega]

private def mode (E : Edges) (p : Pair) : ℕ :=
  if p.1 = p.2 then 2 else if p ∈ E then 1 else 0

private theorem mode_lt (E : Edges) (p : Pair) : mode E p < 3 := by
  unfold mode; split_ifs <;> decide

private def offset (s t : ℕ) : Pair :=
  [(6, 120), (194, 120), (100, 0), (100, 240), (100, 77), (100, 163), (100, 120),
    if s = 2 then (100, 148) else if s = 1 then (101, 120) else (193, 120)].getD t (0, 0)

private def pos (E : Edges) (v : Vertex) : Pair :=
  let a := offset (mode E v.1) v.2.1
  (260 * v.1.1 + a.1, 320 * v.1.2 + a.2)

private abbrev close (a b : Pair) := Nat.dist a.1 b.1 ^ 2 + Nat.dist a.2 b.2 ^ 2 ≤ 10000
private abbrev Near (E : Edges) (u v : Vertex) := close (pos E u) (pos E v)

private theorem near_symm {E : Edges} {u v : Vertex} (h : Near E u v) : Near E v u := by
  unfold Near close at *
  rwa [Nat.dist_comm (pos E v).1, Nat.dist_comm (pos E v).2]

private theorem local_near (E : Edges) (p : Pair) (t u k l : ℕ) :
    Near E (p, t, k) (p, u, l) ↔ close (offset (mode E p) t) (offset (mode E p) u) := by
  simp [Near, close, pos, Nat.dist_add_add_left]

private theorem contacts : ∀ s : Fin 3,
    (∀ t : Fin 4, close (offset s t) (offset s t)) ∧
    close (offset s 6) (offset s 0) ∧ close (offset s 6) (offset s 1) ∧
    close (offset s 7) (offset s 1) ∧ close (offset s 4) (offset s 2) ∧
    close (offset s 5) (offset s 3) ∧ close (offset s 4) (offset s 5) ∧
    (s.val = 2 → close (offset s 7) (offset s 3)) := by decide

private theorem joins (E : Edges) (x y k : ℕ) :
    Near E ((x + 1, y), 0, 0) ((x, y), 1, k) ∧
    Near E ((x, y + 1), 2, 0) ((x, y), 3, k) := by
  change close (260 * (x + 1) + 6, 320 * y + 120) (260 * x + 194, 320 * y + 120) ∧
    close (260 * x + 100, 320 * (y + 1) + 0) (260 * x + 100, 320 * y + 240)
  simp [close, Nat.dist, mul_add, add_assoc]

/-! ### Rigidity of small cuts

Count both orientations. Two vertices that see an entire anchor must agree: otherwise
each copy in the anchor supplies a different directed crossing. The middle two sites
of a column are smaller, but separating them would cut a complete bipartite graph.
-/

private def crossings (n : ℕ) (E : Edges) (f : Vertex → Bool) :=
  ((vertices n).toFinset ×ˢ (vertices n).toFinset).filter fun e =>
    Near E e.1 e.2 ∧ f e.1 ≠ f e.2

private theorem mem_crossings {n : ℕ} {E : Edges} {f : Vertex → Bool} {u v : Vertex} :
    (u, v) ∈ crossings n E f ↔
      u ∈ vertices n ∧ v ∈ vertices n ∧ Near E u v ∧ f u ≠ f v := by
  simp [crossings, and_assoc]

section

variable {n j : ℕ} {E : Edges} {f : Vertex → Bool} (hj : j < n)
  (hc : (crossings n E f).card ≤ 2 * budget n j)

include hj hc

private theorem anchor {p : Pair} (hp : p ∈ cells n) {t : ℕ} (ht : t < 4)
    {v : Vertex} (hv : v ∈ vertices n) (h : ∀ k, Near E v (p, t, k)) :
    f v = f (p, t, 0) := by
  by_contra hne
  have hm := hc.trans_lt (scales hj).2.2
  have ha : (p, t, 0) ∈ vertices n := mem_vertex.mpr ⟨hp, Or.inl ⟨ht, by omega⟩⟩
  let pick := fun k => if f v = f (p, t, k) then (p, t, 0) else v
  have hle : (Finset.range (mass n)).card ≤ (crossings n E f).card := by
    apply Finset.card_le_card_of_injOn (fun k => (pick k, (p, t, k)))
    · intro k hk
      have hu := mem_vertex.mpr ⟨hp, Or.inl ⟨ht, Finset.mem_range.mp hk⟩⟩
      apply mem_crossings.mpr
      dsimp only [pick]
      split
      · refine ⟨ha, hu, (local_near ..).mpr ?_, by grind⟩
        exact (contacts ⟨_, mode_lt E p⟩).1 ⟨t, ht⟩
      · exact ⟨hv, hu, h k, by assumption⟩
    · intro a _ b _ he
      exact congrArg (fun z => z.2.2.2) he
  rw [Finset.card_range] at hle
  exact hm.not_ge hle

private theorem bridge {p : Pair} (hp : p ∈ cells n) : f (p, 2, 0) = f (p, 3, 0) := by
  obtain ⟨-, -, -, -, hl, hh, hb, -⟩ := contacts ⟨_, mode_lt E p⟩
  by_contra hne
  let r := Finset.range (width n)
  have hle : (r ×ˢ r).card ≤ (crossings n E f).card := by
    apply Finset.card_le_card_of_injOn (fun z => ((p, 4, z.1), (p, 5, z.2)))
    · intro z hz
      obtain ⟨ha, hd⟩ := Finset.mem_product.mp hz
      have hu := mem_vertex.mpr ⟨hp, Or.inr (Or.inl ⟨Or.inl rfl, Finset.mem_range.mp ha⟩)⟩
      have hv := mem_vertex.mpr ⟨hp, Or.inr (Or.inl ⟨Or.inr rfl, Finset.mem_range.mp hd⟩)⟩
      refine mem_crossings.mpr ⟨hu, hv, (local_near ..).mpr hb, ?_⟩
      rw [anchor hj hc hp (by decide : 2 < 4) hu (fun _ => (local_near ..).mpr hl),
        anchor hj hc hp (by decide : 3 < 4) hv (fun _ => (local_near ..).mpr hh)]
      exact hne
    · intro a _ b _ he
      exact Prod.ext (congrArg (fun z => z.1.2.2) he) (congrArg (fun z => z.2.2.2) he)
  rw [Finset.card_product, Finset.card_range] at hle
  exact (hc.trans_lt (scales hj).2.1).not_ge hle

private def horizontal (t : ℕ) : Prop := t < 2 ∨ 6 ≤ t

private instance instHorizontal (t : ℕ) : Decidable (horizontal t) := by
  unfold horizontal; infer_instance

private def paint (g : ℕ → Bool) (v : Vertex) :=
  if horizontal v.2.1 then g v.1.2 else g v.1.1

private theorem tile {p : Pair} (hp : p ∈ cells n) {t k : ℕ} (hv : (p, t, k) ∈ vertices n) :
    f (p, t, k) = if horizontal t then f (p, 0, 0) else f (p, 2, 0) := by
  obtain ⟨ha, hl, hr, hs, hb, ht, -, -⟩ := contacts ⟨_, mode_lt E p⟩
  have hu : (p, 6, 0) ∈ vertices n := mem_vertex.mpr ⟨hp, by simp⟩
  have he : f (p, 1, 0) = f (p, 0, 0) :=
    (anchor hj hc hp (by decide : 1 < 4) hu (fun _ => (local_near ..).mpr hr)).symm.trans
      (anchor hj hc hp (by decide : 0 < 4) hu (fun _ => (local_near ..).mpr hl))
  have h := (mem_vertex.mp hv).2
  rcases h with ⟨hlt, -⟩ | ⟨h | h, -⟩ | ⟨h | h, -⟩
  · rw [anchor hj hc hp hlt hv (fun _ => (local_near ..).mpr (ha ⟨t, hlt⟩))]
    have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · rfl
    · exact he
    · rfl
    · exact (bridge hj hc hp).symm
  · subst t
    exact anchor hj hc hp (by decide : 2 < 4) hv (fun _ => (local_near ..).mpr hb)
  · subst t
    exact (anchor hj hc hp (by decide : 3 < 4) hv (fun _ =>
      (local_near ..).mpr ht)).trans (bridge hj hc hp).symm
  · subst t
    exact anchor hj hc hp (by decide : 0 < 4) hv (fun _ => (local_near ..).mpr hl)
  · subst t
    exact (anchor hj hc hp (by decide : 1 < 4) hv (fun _ => (local_near ..).mpr hs)).trans he

private theorem rigid : ∃ g : ℕ → Bool, ∀ v ∈ vertices n, f v = paint g v := by
  have hm : 0 < mass n := by have := (scales hj).2.2; omega
  have base (p : Pair) (hp : p ∈ cells n) (t : ℕ) (ht : t < 4) : (p, t, 0) ∈ vertices n :=
    mem_vertex.mpr ⟨hp, Or.inl ⟨ht, hm⟩⟩
  have row (x y : ℕ) (hx : x < n) (hy : y < n) : f ((x, y), 0, 0) = f ((0, y), 0, 0) := by
    induction x with
    | zero => rfl
    | succ x ih =>
      have hp : (x, y) ∈ cells n := mem_cells.mpr ⟨Nat.lt_of_succ_lt hx, hy⟩
      have hv := base (x+1, y) (mem_cells.mpr ⟨hx, hy⟩) 0 (by decide)
      exact (anchor hj hc hp (by decide : 1 < 4) hv (fun k => (joins E x y k).1)).trans
        ((tile hj hc hp (base _ hp 1 (by decide))).trans (ih (by omega)))
  have col (x y : ℕ) (hx : x < n) (hy : y < n) : f ((x, y), 2, 0) = f ((x, 0), 2, 0) := by
    induction y with
    | zero => rfl
    | succ y ih =>
      have hp : (x, y) ∈ cells n := mem_cells.mpr ⟨hx, Nat.lt_of_succ_lt hy⟩
      have hv := base (x, y+1) (mem_cells.mpr ⟨hx, hy⟩) 2 (by decide)
      exact (anchor hj hc hp (by decide : 3 < 4) hv (fun k => (joins E x y k).2)).trans
        ((bridge hj hc hp).symm.trans (ih (by omega)))
  have diag (x : ℕ) (hx : x < n) : f ((x, 0), 2, 0) = f ((0, x), 0, 0) := by
    have hp : (x, x) ∈ cells n := mem_cells.mpr ⟨hx, hx⟩
    have hv : ((x, x), 7, 0) ∈ vertices n := mem_vertex.mpr ⟨hp, by simp⟩
    obtain ⟨-, -, -, -, -, -, -, hd⟩ := contacts ⟨_, mode_lt E (x, x)⟩
    have he := anchor hj hc hp (by decide : 3 < 4) hv
      (fun _ => (local_near ..).mpr (hd (by simp [mode])))
    rw [← col x x hx hx, bridge hj hc hp, ← he]
    exact (tile hj hc hp hv).trans (row x x hx hx)
  refine ⟨fun y => f ((0, y), 0, 0), ?_⟩
  rintro ⟨⟨x, y⟩, t, k⟩ hv
  have hp := (mem_vertex.mp hv).1
  obtain ⟨hx, hy⟩ := mem_cells.mp hp
  rw [tile hj hc hp hv, paint]
  dsimp only
  split
  · exact row x y hx hy
  · exact (col x y hx hy).trans (diag x hx)

end

/-! ### Which contacts contribute to a cut? -/

private theorem bounds : ∀ (s : Fin 3) (t : Fin 8),
    6 ≤ (offset s t).1 ∧ (offset s t).1 ≤ 194 ∧ (offset s t).2 ≤ 240 ∧
    (if horizontal t then 120 ≤ (offset s t).2 ∧ (offset s t).2 ≤ 148
      else (offset s t).1 = 100) := by decide

private theorem site_bounds {n : ℕ} {p : Pair} {t k : ℕ} (hv : (p, t, k) ∈ vertices n) :
    t < 8 ∧ k < mass n := by
  have hw : 0 < width n := by unfold width; omega
  have hm : width n ≤ mass n := by
    have := Nat.le_mul_of_pos_left (width n) hw
    unfold mass; omega
  have := (mem_vertex.mp hv).2
  omega

private theorem same_cell {n : ℕ} {E : Edges} {g : ℕ → Bool} {p q : Pair} {t u k l : ℕ}
    (ha : (p, t, k) ∈ vertices n) (hb : (q, u, l) ∈ vertices n)
    (hn : Near E (p, t, k) (q, u, l)) (hd : paint g (p, t, k) ≠ paint g (q, u, l)) : p = q := by
  have hx := bounds ⟨_, mode_lt E p⟩ ⟨_, (site_bounds ha).1⟩
  have hy := bounds ⟨_, mode_lt E q⟩ ⟨_, (site_bounds hb).1⟩
  have close_bound (x y : ℕ) (h : x ^ 2 + y ^ 2 ≤ 10000) : x ≤ 100 ∧ y ≤ 100 := by
    constructor <;> nlinarith
  have h := close_bound _ _ hn
  simp only [pos, Nat.dist] at h
  dsimp only at hx hy
  simp only [paint] at hd
  split at hx <;> split at hy <;> split_ifs at hd
  · exact (hd (congrArg g (by omega))).elim
  · exact Prod.ext (by omega) (by omega)
  · exact Prod.ext (by omega) (by omega)
  · exact (hd (congrArg g (by omega))).elim

private theorem across : ∀ (s : Fin 3) (t u : Fin 8), s.val ≠ 2 → horizontal t →
    ¬horizontal u → (close (offset s t) (offset s u) ↔
      (t.val = 6 ∨ t.val = 7 ∧ s.val = 1) ∧ (u.val = 4 ∨ u.val = 5)) := by decide

private def diff (g : ℕ → Bool) (p : Pair) := g p.1 ≠ g p.2

private instance instDiff (g : ℕ → Bool) (p : Pair) : Decidable (diff g p) := by
  unfold diff; infer_instance

private def contactsAt (n t : ℕ) (P : Finset Pair) : Finset (Vertex × Vertex) :=
  (P ×ˢ (({4, 5} : Finset ℕ) ×ˢ Finset.range (width n))).image fun a =>
    ((a.1, t, 0), (a.1, a.2))

private theorem contactsAt_card (n t : ℕ) (P : Finset Pair) :
    (contactsAt n t P).card = P.card * (2 * width n) := by
  rw [contactsAt, Finset.card_image_of_injective _ (by
    intro a b he; exact congrArg Prod.snd he), Finset.card_product, Finset.card_product,
    Finset.card_range]
  simp

private theorem mem_contactsAt {n t : ℕ} {P : Finset Pair} {p q : Pair} {a b k l : ℕ} :
    ((p, a, k), (q, b, l)) ∈ contactsAt n t P ↔
    p = q ∧ p ∈ P ∧ a = t ∧ k = 0 ∧ (b = 4 ∨ b = 5) ∧ l < width n := by
  simp [contactsAt]
  grind

private def meeting (n : ℕ) (E : Edges) (g : ℕ → Bool) :=
  contactsAt n 6 ((cells n).toFinset.filter (diff g)) ∪
    contactsAt n 7 (E.toFinset.filter (diff g))

private theorem mem_meeting {n : ℕ} {E : Edges} {g : ℕ → Bool} {p q : Pair} {t u k l : ℕ} :
    ((p, t, k), (q, u, l)) ∈ meeting n E g ↔ p = q ∧ diff g p ∧
      (t = 6 ∧ p ∈ cells n ∨ t = 7 ∧ p ∈ E) ∧ k = 0 ∧ (u = 4 ∨ u = 5) ∧ l < width n := by
  simp only [meeting, Finset.mem_union, mem_contactsAt, Finset.mem_filter, List.mem_toFinset]
  grind

private theorem meeting_iff {n : ℕ} {E : Edges} (he : ∀ p ∈ E, p.1 < p.2 ∧ p.2 < n)
    (g : ℕ → Bool) (a b : Vertex) :
    (a, b) ∈ meeting n E g ↔ (a, b) ∈ crossings n E (paint g) ∧ horizontal a.2.1 ∧
      ¬horizontal b.2.1 := by
  rcases a with ⟨p, t, k⟩
  rcases b with ⟨q, u, l⟩
  have h (hp : p ∈ cells n) (ht : horizontal t) (hu : ¬horizontal u) (hd : diff g p)
      (ht' : t < 8) (hu' : u < 8) : Near E (p, t, k) (p, u, l) ↔
        (t = 6 ∧ p ∈ cells n ∨ t = 7 ∧ p ∈ E) ∧ (u = 4 ∨ u = 5) := by
    have hne : p.1 ≠ p.2 := fun h => hd (congrArg g h)
    have hs : mode E p ≠ 2 := by rw [mode, ite_eq_right hne]; split <;> decide
    rw [local_near, across ⟨_, mode_lt E p⟩ ⟨_, ht'⟩ ⟨_, hu'⟩ hs ht hu]
    simp [hp, mode, hne]
  rw [mem_meeting, mem_crossings]
  dsimp only
  constructor
  · rintro ⟨rfl, hd, ht, rfl, hu, hl⟩
    have hp : p ∈ cells n := ht.elim And.right fun h =>
      mem_cells.mpr ⟨(he p h.2).1.trans (he p h.2).2, (he p h.2).2⟩
    have ht' : horizontal t := by unfold horizontal; omega
    have hu' : ¬horizontal u := by unfold horizontal; omega
    refine ⟨⟨mem_vertex.mpr ⟨hp, by omega⟩, mem_vertex.mpr ⟨hp, by omega⟩,
      (h hp ht' hu' hd (by omega) (by omega)).mpr ⟨ht, hu⟩, ?_⟩, ht', hu'⟩
    simpa [paint, ht', hu', ne_comm] using (show g p.1 ≠ g p.2 from hd)
  · rintro ⟨⟨ha, hb, hn, hd⟩, ht, hu⟩
    obtain rfl := same_cell ha hb hn hd
    have hd' : diff g p := by simpa [paint, ht, hu, diff, ne_comm] using hd
    obtain ⟨hp, hv⟩ := mem_vertex.mp ha
    have hw := (mem_vertex.mp hb).2
    obtain ⟨ht', hu'⟩ := (h hp ht hu hd' (site_bounds ha).1 (site_bounds hb).1).mp hn
    exact ⟨rfl, hd', ht', by omega, hu', by omega⟩

/-! ### Counting the two sides and the crossing edges -/

-- A choice of one orientation of each crossing has half the directed count.
private theorem twice {n : ℕ} {E : Edges} {f : Vertex → Bool} (A : Finset (Vertex × Vertex))
    (hs : A ⊆ crossings n E f) (ho : ∀ a b, (a, b) ∈ crossings n E f →
      ((a, b) ∈ A ↔ (b, a) ∉ A)) : (crossings n E f).card = 2 * A.card := by
  have hm (a b : Vertex) : (a, b) ∈ A.image Prod.swap ↔ (b, a) ∈ A := by
    rw [Finset.mem_image]
    refine ⟨?_, fun h => ⟨(b, a), h, rfl⟩⟩
    rintro ⟨z, h, he⟩
    rwa [← (show z = (b, a) from congrArg Prod.swap he)]
  have hu : crossings n E f = A ∪ A.image Prod.swap := by
    ext ⟨a, b⟩
    rw [Finset.mem_union, hm]
    constructor
    · intro h; rw [ho a b h]; exact or_iff_not_imp_left.mpr not_not.mp
    · rintro (h | h)
      · exact hs h
      · obtain ⟨hb, ha, hn, hd⟩ := mem_crossings.mp (hs h)
        exact mem_crossings.mpr ⟨ha, hb, near_symm hn, hd.symm⟩
  have hd : Disjoint A (A.image Prod.swap) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨a, b⟩ h h'
    exact (ho a b (hs h)).mp h ((hm a b).mp h')
  have hi : Function.Injective (Prod.swap : Vertex × Vertex → Vertex × Vertex) :=
    fun _ _ h => congrArg Prod.swap h
  rw [hu, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hi, two_mul]

private theorem count_meetings {n : ℕ} {E : Edges} (he : ∀ p ∈ E, p.1 < p.2 ∧ p.2 < n)
    (g : ℕ → Bool) : (crossings n E (paint g)).card = 2 * (meeting n E g).card := by
  apply twice _ (by rintro ⟨a, b⟩ h; exact ((meeting_iff he g a b).mp h).1)
  rintro ⟨p, t, k⟩ ⟨q, u, l⟩ h
  rw [meeting_iff he, meeting_iff he]
  obtain ⟨ha, hb, hn, hd⟩ := mem_crossings.mp h
  obtain rfl := same_cell ha hb hn hd
  have h' := mem_crossings.mpr ⟨hb, ha, near_symm hn, hd.symm⟩
  simp only [h, h', true_and]
  simp only [paint] at hd
  split_ifs at hd <;> simp_all only [not_true_eq_false, and_self, not_false_eq_true, ne_eq]

private theorem count_cells (n : ℕ) (g : ℕ → Bool) (hg : 2 * (List.range n).countP g = n) :
    2 * ((cells n).toFinset.filter (diff g)).card = n * n := by
  let r := Finset.range n
  let p := fun i => g i = true
  have ht : (r.filter p).card = (List.range n).countP g := by
    simpa [p, r, List.toFinset_range] using (List.nodup_range (n := n)).card_eq_countP
      (P := fun i => g i = true)
  have hf : (r.filter fun i => ¬p i).card = (List.range n).countP g := by
    have h := Finset.card_filter_add_card_filter_not (s := r) p
    rw [ht, Finset.card_range] at h
    omega
  have hset : (cells n).toFinset.filter (diff g) =
      (r ×ˢ r).filter fun a => p a.1 = (¬p a.2) := by
    ext ⟨i, j⟩
    cases hi : g i <;> cases hj : g j <;> simp [mem_cells, diff, p, r, hi, hj]
  rw [hset, Finset.filter_product_card r r p (fun i => ¬p i)]
  simp only [not_not, ht, hf]
  conv_rhs => rw [← hg]
  ring

private theorem cost {n : ℕ} {E : Edges} (hnd : E.Nodup)
    (he : ∀ p ∈ E, p.1 < p.2 ∧ p.2 < n) (g : ℕ → Bool) (hg : 2 * (List.range n).countP g = n) :
    (crossings n E (paint g)).card =
      2 * budget n (E.countP fun e => g e.1 != g e.2) := by
  have hd (P Q : Finset Pair) : Disjoint (contactsAt n 6 P) (contactsAt n 7 Q) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨⟨p, a, k⟩, q, b, l⟩ h h'
    have h₁ := (mem_contactsAt.mp h).2.2.1
    have h₂ := (mem_contactsAt.mp h').2.2.1
    omega
  have hc : (E.toFinset.filter (diff g)).card = E.countP fun e => g e.1 != g e.2 := by
    rw [hnd.card_eq_countP]
    congr 1
  rw [count_meetings he, meeting, Finset.card_union_of_disjoint (hd _ _), contactsAt_card,
    contactsAt_card, hc, budget, ← count_cells n g hg]
  ring

private theorem sites_nd (n : ℕ) : (sites n).Nodup := by
  have ha := (show ([0,1,2,3] : List ℕ).Nodup by decide).product
    (List.nodup_range (n := mass n))
  have hb := (show ([4,5] : List ℕ).Nodup by decide).product (List.nodup_range (n := width n))
  simp only [sites, List.nodup_append, ha, hb, true_and]
  refine ⟨?_, by decide, ?_⟩
  all_goals
    rintro ⟨t, k⟩ h _ h' rfl
    simp only [List.mem_append, List.mem_product, List.mem_cons, List.not_mem_nil,
      Prod.mk.injEq, or_false] at h h'
    grind

private theorem vertices_nd (n : ℕ) : (vertices n).Nodup :=
  (List.nodup_range.product List.nodup_range).product (sites_nd n)

private def side (n : ℕ) (f : Vertex → Bool) := (vertices n).toFinset.filter fun v => f v

private theorem side_card (n : ℕ) (g : ℕ → Bool) :
    (side n (paint g)).card = (List.range n).countP g * n * (sites n).length := by
  let r := Finset.range n
  let s := r.filter fun i => g i
  let H := fun a : Pair => horizontal a.1
  let T := (sites n).toFinset
  have h : side n (paint g) = (r ×ˢ s) ×ˢ T.filter H ∪
      (s ×ˢ r) ×ˢ T.filter (fun a => ¬ H a) := by
    ext ⟨⟨x, y⟩, t, k⟩
    by_cases ht : horizontal t <;> simp [side, vertices, paint, mem_cells, r, s, T, H, ht]
      <;> tauto
  have hd : Disjoint ((r ×ˢ s) ×ˢ T.filter H) ((s ×ˢ r) ×ˢ T.filter (fun a => ¬ H a)) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (Finset.mem_filter.mp (Finset.mem_product.mp hb).2).2
      (Finset.mem_filter.mp (Finset.mem_product.mp ha).2).2
  have hs : s.card = (List.range n).countP g := by
    simpa [s, r, List.toFinset_range] using (List.nodup_range (n := n)).card_eq_countP
      (P := fun i => g i = true)
  rw [h, Finset.card_union_of_disjoint hd, Finset.card_product, Finset.card_product,
    Finset.card_product, Finset.card_product, mul_comm r.card, ← mul_add,
    Finset.card_filter_add_card_filter_not, List.toFinset_card_of_nodup (sites_nd n),
    Finset.card_range, hs]

private theorem balance {n : ℕ} (hn : 0 < n) (g : ℕ → Bool) :
    (side n (paint g)).card = (vertices n).length / 2 ↔ 2 * (List.range n).countP g = n := by
  have hl : (sites n).length = 4 * mass n + 2 * width n + 2 := by
    simp only [sites, List.length_append, List.length_product, List.length_range]; rfl
  have hs : 0 < (sites n).length := by omega
  rw [side_card, vertices, cells, List.length_product, List.length_product, List.length_range]
  have he : 2 * (n * n * (2 * mass n + width n + 1)) = n * n * (sites n).length := by
    rw [hl]; ring
  constructor
  · intro h
    have h' : 2 * (List.range n).countP g * n * (sites n).length = n * n * (sites n).length := by
      rw [mul_assoc 2, mul_assoc 2, h]
      omega
    exact Nat.eq_of_mul_eq_mul_right hn (Nat.eq_of_mul_eq_mul_right hs h')
  · intro h
    have h' : n * n * (sites n).length = 2 * ((List.range n).countP g * n * (sites n).length) := by
      rw [← mul_assoc 2, ← mul_assoc 2, h]
    omega

/-! ### Separating the copies

Scale the integer drawing by 1000 times the mass, then move each copy to the right by its
index. The new radius is 100001 times the mass. Squared distances on the old grid go from
at most 10000 to at least 10001, leaving room for both adjustments.
-/

private def num (m : ℕ) (a : Pair) (k : ℕ) : Pair :=
  (1000 * m * a.1 + k, 1000 * m * a.2)

private def code (d : ℕ) (a : Pair) : RatCode × RatCode := (((a.1, 0), d), ((a.2, 0), d))

private def center (n : ℕ) (E : Edges) (v : Vertex) :=
  code (100001 * mass n) (num (mass n) (pos E v) v.2.2)

private theorem shift_bound {u v y r m : ℕ} (h : u ≤ v + m) (hv : v ^ 2 + y ^ 2 ≤ r ^ 2) :
    u ^ 2 + y ^ 2 ≤ (r + m) ^ 2 := by
  have hvr : v ≤ r := by nlinarith
  nlinarith [Nat.pow_le_pow_left h 2, Nat.mul_le_mul_right m hvr]

private theorem perturb (m : ℕ) (a b : Pair) {k l : ℕ} (hk : k < m) (hl : l < m) :
    Nat.dist (num m a k).1 (num m b l).1 ^ 2 + Nat.dist (num m a k).2 (num m b l).2 ^ 2 ≤
      (100001 * m) ^ 2 ↔ close a b := by
  let s := 1000 * m
  let x := Nat.dist (s * a.1 + k) (s * b.1 + l)
  have hu : x ≤ s * Nat.dist a.1 b.1 + m := by
    rw [← Nat.dist_mul_left]; unfold x Nat.dist; omega
  have hv : s * Nat.dist a.1 b.1 ≤ x + m := by
    rw [← Nat.dist_mul_left]; unfold x Nat.dist; omega
  change x ^ 2 + Nat.dist (s * a.2) (s * b.2) ^ 2 ≤ _ ↔ _
  rw [Nat.dist_mul_left]
  unfold close
  constructor
  · intro h
    have he := shift_bound hv h
    rw [mul_pow s (Nat.dist a.1 b.1), mul_pow s (Nat.dist a.2 b.2), ← mul_add] at he
    by_contra! hc
    have hm := Nat.mul_le_mul_left (s ^ 2) (show 10001 ≤ _ from hc)
    have hm' := hm.trans he
    unfold s at hm'
    nlinarith
  · intro h
    have he : (s * Nat.dist a.1 b.1) ^ 2 + (s * Nat.dist a.2 b.2) ^ 2 ≤ (s * 100) ^ 2 := by
      simp only [mul_pow s, ← mul_add]
      exact Nat.mul_le_mul_left _ h
    exact (shift_bound hu he).trans_eq (by unfold s; ring)

private theorem dist_code {d : ℕ} (hd : 0 < d) (a b : Pair) :
    dist (point (code d a)) (point (code d b)) ≤ 1 ↔
      Nat.dist a.1 b.1 ^ 2 + Nat.dist a.2 b.2 ^ 2 ≤ d ^ 2 := by
  have h (x y : ℕ) : (Nat.dist x y : ℝ) ^ 2 = ((x : ℝ) - y) ^ 2 := by
    rcases le_total x y with h | h
    · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h]; ring
    · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]
  rw [← sq_le_one_iff₀ dist_nonneg, EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two, point, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.dist_eq, sq_abs, code, RatCode.val]
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  rw [h, h]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  field_simp
  ring_nf

private theorem dist_iff {n : ℕ} {E : Edges} {v w : Vertex} (hv : v ∈ vertices n)
    (hw : w ∈ vertices n) :
    dist (point (center n E v)) (point (center n E w)) ≤ 1 ↔ Near E v w := by
  have hk := (site_bounds hv).2
  have hl := (site_bounds hw).2
  have hm : 0 < mass n := by omega
  exact (dist_code (by positivity : 0 < 100001 * mass n) _ _).trans (perturb _ _ _ hk hl)

private theorem unique_site : ∀ (s : Fin 3) (t u : Fin 8),
    offset s t = offset s u → t.val = u.val := by decide

private theorem centers_nd (n : ℕ) (E : Edges) :
    ((vertices n).map fun v => ((center n E v).1.val, (center n E v).2.val)).Nodup := by
  apply (vertices_nd n).map_on
  rintro ⟨p, t, k⟩ ha ⟨q, u, l⟩ hb he
  obtain ⟨ht, hk⟩ := site_bounds ha
  obtain ⟨hu, hl⟩ := site_bounds hb
  have hm : 0 < mass n := by omega
  have hs : 0 < 1000 * mass n := by positivity
  have hn : (100001 : ℚ) * mass n ≠ 0 := by positivity
  have heq : num (mass n) (pos E (p, t, k)) k = num (mass n) (pos E (q, u, l)) l := by
    simpa [center, code, RatCode.val, Prod.ext_iff, div_left_inj₀ hn] using he
  obtain ⟨hx, hy⟩ := Prod.mk.inj heq
  have he' := congrArg (fun a => a / (1000 * mass n)) hx
  simp only [Nat.mul_add_div hs, Nat.div_eq_of_lt (show k < 1000 * mass n by omega),
    Nat.div_eq_of_lt (show l < 1000 * mass n by omega), Nat.add_zero] at he'
  have hy' := Nat.eq_of_mul_eq_mul_left hs hy
  rw [he'] at hx
  have hx' := Nat.add_left_cancel hx
  have hp := bounds ⟨_, mode_lt E p⟩ ⟨_, ht⟩
  have hq := bounds ⟨_, mode_lt E q⟩ ⟨_, hu⟩
  simp only [pos] at he' hy'
  dsimp only at hp hq
  have hpq : p = q := Prod.ext (by omega) (by omega)
  subst q
  have htu := unique_site ⟨_, mode_lt E p⟩ ⟨_, ht⟩ ⟨_, hu⟩
    (Prod.ext (Nat.add_left_cancel he') (Nat.add_left_cancel hy'))
  exact Prod.ext rfl (Prod.ext htu hx')

/-! ### From labeled vertices to the encoded instance -/

private def idx (n : ℕ) (v : Vertex) := (vertices n).idxOf v

private def ordered (n : ℕ) (E : Edges) :=
  (vertices n ×ˢ vertices n).filter fun e => decide (idx n e.1 < idx n e.2 ∧ Near E e.1 e.2)

private def links (n : ℕ) (E : Edges) := (ordered n E).map fun e => (idx n e.1, idx n e.2)

private def board (n : ℕ) (E : Edges) (j : ℕ) : MaxCutUnitDiskGraphsInstance :=
  ((vertices n).map (center n E), links n E, budget n j)

private theorem mem_ordered {n : ℕ} {E : Edges} {a b : Vertex} :
    (a, b) ∈ ordered n E ↔ a ∈ vertices n ∧ b ∈ vertices n ∧ idx n a < idx n b ∧ Near E a b := by
  simp [ordered, and_assoc]

private theorem ordered_nd (n : ℕ) (E : Edges) : (ordered n E).Nodup :=
  ((vertices_nd n).product (vertices_nd n)).filter _

private theorem mem_links {n : ℕ} {E : Edges} {a b : Vertex} :
    (idx n a, idx n b) ∈ links n E ↔ (a, b) ∈ ordered n E := by
  constructor
  · intro h
    obtain ⟨⟨u, v⟩, huv, he⟩ := List.mem_map.mp h
    obtain ⟨hu, hv, -⟩ := mem_ordered.mp huv
    obtain rfl := (List.idxOf_inj hu).mp (congrArg Prod.fst he)
    obtain rfl := (List.idxOf_inj hv).mp (congrArg Prod.snd he)
    exact huv
  · exact fun h => List.mem_map_of_mem h

private theorem board_wf (n : ℕ) (E : Edges) {j : ℕ} (hj : j < n) :
    MaxCutUnitDiskGraphs.WellFormed (board n E j) := by
  have hm : 0 < mass n := by have := (scales hj).2.2; omega
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, (scales hj).1⟩
  · intro p hp
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
    simp [center, code, hm]
  · rw [board, List.map_map]
    exact centers_nd n E
  · apply (ordered_nd n E).map_on
    rintro ⟨a, b⟩ h ⟨c, d⟩ _ he
    obtain ⟨ha, hb, -⟩ := mem_ordered.mp h
    exact Prod.ext ((List.idxOf_inj ha).mp (congrArg Prod.fst he))
      ((List.idxOf_inj hb).mp (congrArg Prod.snd he))
  · intro e he
    change e ∈ links n E at he
    obtain ⟨⟨a, b⟩, h, rfl⟩ := List.mem_map.mp he
    obtain ⟨ha, hb, hl, -⟩ := mem_ordered.mp h
    simp only [toMaxCut, board, List.length_map]
    exact ⟨List.idxOf_lt_length_iff.mpr ha, List.idxOf_lt_length_iff.mpr hb, hl.ne,
      fun h' => hl.asymm (mem_ordered.mp (mem_links.mp h')).2.2.1⟩
  · change Cslib.Complexity.Karp.edgeGraph ((vertices n).map (center n E)).length (links n E) =
      UnitDiskDominatingSet.unitDiskGraph ((vertices n).map (center n E))
    ext a b
    change (a ≠ b ∧ ((a.val, b.val) ∈ links n E ∨ (b.val, a.val) ∈ links n E)) ↔
      a ≠ b ∧ (dist (point ((vertices n).map (center n E))[a])
        (point ((vertices n).map (center n E))[b]) ≤ 1 ∨
        dist (point ((vertices n).map (center n E))[b])
          (point ((vertices n).map (center n E))[a]) ≤ 1)
    rw [dist_comm (point ((vertices n).map (center n E))[b]), or_self]
    have ha : a.val < (vertices n).length := by simpa using a.isLt
    have hb : b.val < (vertices n).length := by simpa using b.isLt
    have hu := List.getElem_mem ha
    have hv := List.getElem_mem hb
    have hidx (i : ℕ) (hi : i < (vertices n).length) : idx n (vertices n)[i] = i :=
      List.get_idxOf (vertices_nd n) ⟨i, hi⟩
    have link (i k : ℕ) (hi : i < (vertices n).length) (hk : k < (vertices n).length) :
        (i, k) ∈ links n E ↔ i < k ∧ Near E (vertices n)[i] (vertices n)[k] := by
      have h := mem_links (n := n) (E := E) (a := (vertices n)[i]) (b := (vertices n)[k])
      rwa [mem_ordered, hidx i hi, hidx k hk, and_iff_right (List.getElem_mem hk),
        and_iff_right (List.getElem_mem hi)] at h
    simp only [link _ _ ha hb, link _ _ hb ha, Fin.getElem_fin, List.getElem_map, dist_iff hu hv]
    refine and_congr_right fun h => ⟨fun h' => h'.elim And.right (fun h'' => near_symm h''.2), ?_⟩
    intro hn
    rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun h' => h (Fin.ext h')) with h' | h'
    · exact Or.inl ⟨h', hn⟩
    · exact Or.inr ⟨h', near_symm hn⟩

private theorem directed_count (n : ℕ) (E : Edges) (f : Vertex → Bool) :
    (crossings n E f).card = 2 * ((ordered n E).filter fun e => f e.1 != f e.2).length := by
  rw [← List.toFinset_card_of_nodup ((ordered_nd n E).filter _)]
  apply twice
  · rintro ⟨a, b⟩ h
    obtain ⟨hm, hd⟩ := List.mem_filter.mp (List.mem_toFinset.mp h)
    obtain ⟨ha, hb, -, hn⟩ := mem_ordered.mp hm
    exact mem_crossings.mpr ⟨ha, hb, hn, by simpa using hd⟩
  · intro a b h
    obtain ⟨ha, hb, hn, hd⟩ := mem_crossings.mp h
    have hne : idx n a ≠ idx n b := fun h' => hd (congrArg f ((List.idxOf_inj ha).mp h'))
    simp [mem_ordered, ha, hb, hn, near_symm hn, hd, hd.symm]
    omega

private theorem labeled {n : ℕ} (E : Edges) (j : ℕ) (S : Finset ℕ)
    (hS : ∀ i ∈ S, i < (vertices n).length) (f : Vertex → Bool)
    (hf : ∀ v ∈ vertices n, idx n v ∈ S ↔ f v = true) :
    (S.card = (vertices n).length / 2 ∧
      ¬ ∃ C : Edges, C.Sublist (links n E) ∧ C.length = budget n j + 1 ∧
        ∀ e ∈ C, (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)) ↔
    (side n f).card = (vertices n).length / 2 ∧ (crossings n E f).card ≤ 2 * budget n j := by
  have he : S = (side n f).image (idx n) := by
    ext i
    rw [Finset.mem_image]
    constructor
    · intro h
      have hi := hS i h
      have hv := List.getElem_mem hi
      have hidx : idx n (vertices n)[i] = i := List.get_idxOf (vertices_nd n) ⟨i, hi⟩
      refine ⟨_, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv, (hf _ hv).mp ?_⟩, hidx⟩
      rwa [hidx]
    · rintro ⟨v, hv, rfl⟩
      exact (hf v (List.mem_toFinset.mp (Finset.mem_filter.mp hv).1)).mpr
        (Finset.mem_filter.mp hv).2
  have hcard : S.card = (side n f).card := by
    rw [he, Finset.card_image_of_injOn]
    intro a ha b _ h
    exact (List.idxOf_inj (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1)).mp h
  have hc := cut_iff S.toList (links n E) (budget n j)
  rw [Finset.toList_toFinset] at hc
  rw [hcard, ← hc, directed_count, Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
  rw [links, List.filter_map, List.length_map]
  have hmap : ∀ a b, (a, b) ∈ ordered n E →
      decide ((idx n a ∈ S.toList ∧ idx n b ∉ S.toList) ∨
        (idx n a ∉ S.toList ∧ idx n b ∈ S.toList)) = (f a != f b) := by
    intro a b h
    obtain ⟨ha, hb, -⟩ := mem_ordered.mp h
    simp only [Finset.mem_toList, hf _ ha, hf _ hb]
    cases f a <;> cases f b <;> decide
  refine and_congr_right fun _ => iff_of_eq (congrArg
    (fun z : List (Vertex × Vertex) => z.length ≤ budget n j) ?_)
  apply List.filter_congr
  rintro ⟨a, b⟩ h
  exact hmap a b h

private theorem board_correct {n j : ℕ} {E : Edges} (hj : j < n) (hnd : E.Nodup)
    (he : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) :
    MinBisectionFeasible (toMaxCut (board n E j)) ↔ ∃ g : ℕ → Bool,
      2 * (List.range n).countP g = n ∧ E.countP (fun e => g e.1 != g e.2) ≤ j := by
  have hn : 0 < n := by omega
  have hw : 0 < width n := by unfold width; omega
  simp only [MinBisectionFeasible, toMaxCut, board, List.length_map]
  constructor
  · rintro ⟨S, hS, hs, hc⟩
    let f := fun v => decide (idx n v ∈ S)
    obtain ⟨-, h⟩ := (labeled E j S hS f (fun _ _ => decide_eq_true_iff.symm)).mp ⟨hs, hc⟩
    obtain ⟨g, hg⟩ := rigid hj h
    have hfg (v : Vertex) (hv : v ∈ vertices n) : idx n v ∈ S ↔ paint g v = true := by
      rw [← hg v hv]; exact decide_eq_true_iff.symm
    obtain ⟨hside, hcost⟩ := (labeled E j S hS _ hfg).mp ⟨hs, hc⟩
    have hbal := (balance hn g).mp hside
    rw [cost hnd he g hbal, budget, budget, Nat.mul_le_mul_left_iff (by decide : 0 < 2),
      Nat.mul_le_mul_left_iff hw] at hcost
    exact ⟨g, hbal, by omega⟩
  · rintro ⟨g, hg, hk⟩
    let S := (side n (paint g)).image (idx n)
    have hS (i : ℕ) (hi : i ∈ S) : i < (vertices n).length := by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
      exact List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp (Finset.mem_filter.mp hv).1)
    have hf (v : Vertex) (hv : v ∈ vertices n) : idx n v ∈ S ↔ paint g v = true := by
      rw [Finset.mem_image]
      constructor
      · rintro ⟨w, hw, h⟩
        obtain rfl := (List.idxOf_inj hv).mp h.symm
        exact (Finset.mem_filter.mp hw).2
      · exact fun h => ⟨v, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv, h⟩, rfl⟩
    refine ⟨S, hS, (labeled E j S hS _ hf).mpr ⟨(balance hn g).mpr hg, ?_⟩⟩
    rw [cost hnd he g hg, budget, budget]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

/-! ### Polynomial time on the canonical encoding

The input contains the vertex range, not just a binary vertex bound. The ranges of copies
are lengths of lists obtained by sums and products, so neither loop enumerates a large
binary integer supplied in the input.
-/

open Cslib.Complexity.PolynomialEncoding

private abbrev Input := List ℕ × Edges × ℕ

@[local fun_prop]
private theorem product_raw {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → List β} {g : α → List γ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a ×ˢ g a := by
  change PolyRaw fun a => (f a).flatMap fun b => (g a).map fun c => (b, c)
  fun_prop

private theorem vertices_raw : PolyRaw fun l : List ℕ => vertices l.length := by
  have hw : PolyRaw fun l : List ℕ => List.range (width l.length) := by
    let seq := fun l : List ℕ => (l ×ˢ l).map Prod.fst ++ l ++ [0]
    have ha : PolyRaw fun l : List ℕ => List.range ((List.range 4) ×ˢ seq l).length := by
      unfold seq; fun_prop
    exact ha.congr fun l => by simp only [seq, List.length_product, List.length_append,
      List.length_map, List.length_range, width]; rfl
  have hm : PolyRaw fun l : List ℕ => List.range (mass l.length) := by
    have ha : PolyRaw fun l : List ℕ => List.range (List.range 4 ×ˢ
        (List.range (width l.length) ×ˢ List.range (width l.length))).length := by fun_prop
    exact ha.congr fun l => by simp only [List.length_product, List.length_range, mass]
  unfold vertices cells sites
  fun_prop

private theorem pos_raw : PolyRaw fun z : Edges × Vertex => pos z.1 z.2 := by
  unfold pos offset mode
  fun_prop

private theorem close_raw : PolyRaw fun z : Pair × Pair => decide (close z.1 z.2) := by
  have h : PolyRaw fun z : Pair × Pair => decide
      (Nat.dist z.1.1 z.2.1 ^ 2 + Nat.dist z.1.2 z.2.2 ^ 2 < 10001) := by
    simp only [Nat.dist, sq]
    fun_prop
  exact h.congr fun _ => by simp [close, Nat.lt_succ_iff]

private theorem inputVertices : PolyRaw fun a : Input => vertices a.1.length :=
  (PolyRaw.fst (β := Edges × ℕ)).comp vertices_raw

private theorem inputPos : PolyRaw fun z : Input × Vertex => pos z.1.2.1 z.2 := by
  exact PolyRaw.comp (f := fun z : Input × Vertex => (z.1.2.1, z.2))
    (g := fun q => pos q.1 q.2) (by fun_prop) pos_raw

private theorem inputIdx : PolyRaw fun z : Input × Vertex => idx z.1.1.length z.2 := by
  unfold idx
  exact PolyRaw.idxOf_comp PolyRaw.snd (PolyRaw.fst.comp inputVertices)

private theorem inputOrder : PolyRaw fun a : Input => ordered a.1.length a.2.1 := by
  have h₁ : PolyRaw fun z : Input × (Vertex × Vertex) => (z.1, z.2.1) := by fun_prop
  have h₂ : PolyRaw fun z : Input × (Vertex × Vertex) => (z.1, z.2.2) := by fun_prop
  have hp := ((h₁.comp inputPos).pair (h₂.comp inputPos)).comp close_raw
  have ht := PolyRaw.decide_lt (h₁.comp inputIdx) (h₂.comp inputIdx)
  have hb := PolyRaw.decide_and (p := fun z : Input × (Vertex × Vertex) =>
    idx z.1.1.length z.2.1 < idx z.1.1.length z.2.2)
    (q := fun z => Near z.1.2.1 z.2.1 z.2.2) ht hp
  exact PolyRaw.filter_comp (p := fun (a : Input) (e : Vertex × Vertex) =>
    decide (idx a.1.length e.1 < idx a.1.length e.2 ∧ Near a.2.1 e.1 e.2))
    (product_raw inputVertices inputVertices) hb

private theorem links_raw : PolyRaw fun a : Input => links a.1.length a.2.1 := by
  have hi : PolyRaw fun z : Input × (Vertex × Vertex) =>
      (idx z.1.1.length z.2.1, idx z.1.1.length z.2.2) := by
    have h₁ : PolyRaw fun z : Input × (Vertex × Vertex) => (z.1, z.2.1) := by fun_prop
    have h₂ : PolyRaw fun z : Input × (Vertex × Vertex) => (z.1, z.2.2) := by fun_prop
    exact (h₁.comp inputIdx).pair (h₂.comp inputIdx)
  exact PolyRaw.listMap (f := fun (a : Input) (e : Vertex × Vertex) =>
    (idx a.1.length e.1, idx a.1.length e.2)) inputOrder hi

private theorem inputCenter :
    PolyRaw fun z : Input × Vertex => center z.1.1.length z.1.2.1 z.2 := by
  have hp := inputPos
  unfold center code num mass width
  fun_prop

private theorem inputPoints : PolyRaw fun a : Input =>
    (vertices a.1.length).map (center a.1.length a.2.1) :=
  PolyRaw.listMap (f := fun a : Input => center a.1.length a.2.1) inputVertices inputCenter

private theorem board_raw : PolyRaw fun a : Input => board a.1.length a.2.1 a.2.2 := by
  have hk : PolyRaw fun a : Input => budget a.1.length a.2.2 := by unfold budget width; fun_prop
  exact inputPoints.pair (links_raw.pair hk)

/-- **SAT reduces to MINIMUM BISECTION on unit disk graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Díaz and Mertzios (2017). -/
public theorem satDec_polyManyOneRed_minBisectionUnitDiskGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minBisectionUnitDiskGraphsDec := by
  obtain ⟨F, hf, hF⟩ := board_raw
  refine UniformSparsestCut.satDec_polyManyOneRed_of_bisection rfl hf ?_
  intro n E j hj hnd he
  rw [hF]
  simp only [List.length_range, minBisectionUnitDiskGraphsDec, bitDecode_bitEncode,
    decide_eq_true_eq, board_wf n E hj, true_and, board_correct hj hnd he]

end MetaMathlibExt.Complexity.NPComplete.MinBisectionUnitDiskGraphs
