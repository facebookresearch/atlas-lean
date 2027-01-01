/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Hom.Lattice
public import Mathlib.Order.Setoid.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.Graph.ConnectivityIntersectionCover

/-!
# Every finite lattice embeds in a finite partition lattice

The equivalence relations on a set `X` form the lattice `Setoid X`, isomorphic to the lattice of
partitions of `X`: the meet of two equivalence relations is their intersection, and their join is
the equivalence relation they generate.

## Main result

* `MathlibExt.Order.PartitionLatticeEmbedding.exists_injective_latticeHom_setoid`: every finite
  lattice embeds in `Setoid X` for some finite type `X` (the Pudlák–Tůma theorem).

## Implementation notes

An embedding is an injective lattice homomorphism, a map preserving binary joins and meets but not
necessarily the bottom or the top.
-/

namespace MathlibExt.Order.PartitionLatticeEmbedding

open MathlibExt.Combinatorics

universe u

variable {L : Type u} [Lattice L]

/-! ### Points and pairs

The points are the functions `L → Fin 5`. The distance between two points is `l` when they agree
exactly on the elements above `l`. -/

-- Agreement at all elements above `a`.
def agree (a : L) : Setoid (L → Fin 5) where
  r x y := ∀ m, a ≤ m → x m = y m
  iseqv := ⟨fun _ _ _ => rfl, fun h m hm => (h m hm).symm,
    fun h k m hm => (h m hm).trans (k m hm)⟩

theorem agree_mono {a b : L} (h : a ≤ b) {x y : L → Fin 5} (hxy : agree a x y) :
    agree b x y := fun m hm => hxy m (h.trans hm)

variable (L) in
-- Two points `u`, `v` at distance `l`.
structure Pair where
  u : L → Fin 5
  v : L → Fin 5
  l : L
  eq_iff : ∀ m, u m = v m ↔ l ≤ m

instance instFinitePair [Finite L] : Finite (Pair L) :=
  Finite.of_injective (fun p : Pair L => (p.u, p.v, p.l)) fun p q h => by
    cases p; cases q; simp_all

theorem Pair.agree_iff (p : Pair L) (a : L) : agree a p.u p.v ↔ p.l ≤ a :=
  ⟨fun h => (p.eq_iff a).1 (h a le_rfl), fun h m hm => (p.eq_iff m).2 (h.trans hm)⟩

/-! ### Tiles

A tile is a cycle of five points `v = pt 0`, `pt 1`, `pt 2`, `pt 3`, `pt 4 = u` whose consecutive
distances are `a`, `b`, `a`, `b` and `l ≤ a ⊔ b`. -/

variable (L) in
-- The data of a tile: a pair at distance `l` and two elements `a`, `b` with `l ≤ a ⊔ b`.
structure Tile where
  p : Pair L
  a : L
  b : L
  le_sup : p.l ≤ a ⊔ b

instance instFiniteTile [Finite L] : Finite (Tile L) :=
  Finite.of_injective (fun t : Tile L => (t.p, t.a, t.b)) fun s t h => by
    cases s; cases t; simp_all

theorem exists_colours : ∀ u v : Fin 5, ∃ c₁ c₂ c₃ : Fin 5, c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ ∧
    c₁ ≠ u ∧ c₂ ≠ u ∧ c₃ ≠ u ∧ c₁ ≠ v ∧ c₂ ≠ v ∧ c₃ ≠ v := by decide

-- Three distinct colours different from `u` and `v`.
noncomputable def c₁ (u v : Fin 5) : Fin 5 := (exists_colours u v).choose
noncomputable def c₂ (u v : Fin 5) : Fin 5 := (exists_colours u v).choose_spec.choose
noncomputable def c₃ (u v : Fin 5) : Fin 5 := (exists_colours u v).choose_spec.choose_spec.choose

theorem colours_spec (u v : Fin 5) : c₁ u v ≠ c₂ u v ∧ c₁ u v ≠ c₃ u v ∧ c₂ u v ≠ c₃ u v ∧
    c₁ u v ≠ u ∧ c₂ u v ≠ u ∧ c₃ u v ≠ u ∧ c₁ u v ≠ v ∧ c₂ u v ≠ v ∧ c₃ u v ≠ v :=
  (exists_colours u v).choose_spec.choose_spec.choose_spec

open Classical in
-- The five points of a tile.
noncomputable def pt (t : Tile L) : Fin 5 → L → Fin 5 :=
  ![t.p.v,
    fun m => if t.a ≤ m then t.p.v m else c₁ (t.p.u m) (t.p.v m),
    fun m => if t.a ≤ m then (if t.b ≤ m then t.p.v m else c₃ (t.p.u m) (t.p.v m))
      else (if t.b ≤ m then c₁ (t.p.u m) (t.p.v m) else c₂ (t.p.u m) (t.p.v m)),
    fun m => if t.b ≤ m then t.p.u m else c₃ (t.p.u m) (t.p.v m),
    t.p.u]

-- The distances between the points of a tile; `⊥ : WithBot L` is the distance of a point to
-- itself.
def dist (t : Tile L) : Fin 5 → Fin 5 → WithBot L :=
  ![![⊥, (t.a : L), (t.a ⊔ t.b : L), (t.b ⊔ t.p.l : L), (t.p.l : L)],
    ![(t.a : L), ⊥, (t.b : L), (t.a ⊔ t.b : L), (t.a ⊔ t.p.l : L)],
    ![(t.a ⊔ t.b : L), (t.b : L), ⊥, (t.a : L), (t.a ⊔ t.b : L)],
    ![(t.b ⊔ t.p.l : L), (t.a ⊔ t.b : L), (t.a : L), ⊥, (t.b : L)],
    ![(t.p.l : L), (t.a ⊔ t.p.l : L), (t.a ⊔ t.b : L), (t.b : L), ⊥]]

theorem dist_comm (t : Tile L) (i k : Fin 5) : dist t i k = dist t k i := by
  fin_cases i <;> fin_cases k <;> rfl

theorem pt_eq_iff (t : Tile L) (i k : Fin 5) (m : L) :
    pt t i m = pt t k m ↔ dist t i k ≤ (m : WithBot L) := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := colours_spec (t.p.u m) (t.p.v m)
  have hl := t.p.eq_iff m
  have hab : t.a ≤ m → t.b ≤ m → t.p.v m = t.p.u m := fun ha hb =>
    (hl.2 (t.le_sup.trans (sup_le ha hb))).symm
  have e0 : pt t 0 m = t.p.v m := rfl
  have e1 : pt t 1 m = if t.a ≤ m then t.p.v m else c₁ (t.p.u m) (t.p.v m) := by simp [pt]
  have e2 : pt t 2 m = if t.a ≤ m then (if t.b ≤ m then t.p.v m else c₃ (t.p.u m) (t.p.v m))
      else (if t.b ≤ m then c₁ (t.p.u m) (t.p.v m) else c₂ (t.p.u m) (t.p.v m)) := by simp [pt]
  have e3 : pt t 3 m = if t.b ≤ m then t.p.u m else c₃ (t.p.u m) (t.p.v m) := by simp [pt]
  have e4 : pt t 4 m = t.p.u m := rfl
  have hcoe : ∀ {c : L} {P : Prop}, (P ↔ c ≤ m) → (P ↔ (c : WithBot L) ≤ m) := fun h =>
    h.trans WithBot.coe_le_coe.symm
  have h01 : pt t 0 m = pt t 1 m ↔ t.a ≤ m := by
    rw [e0, e1]
    by_cases ha : t.a ≤ m <;> simp [ha, h7.symm]
  have h02 : pt t 0 m = pt t 2 m ↔ t.a ⊔ t.b ≤ m := by
    rw [e0, e2, sup_le_iff]
    by_cases ha : t.a ≤ m <;> by_cases hb : t.b ≤ m <;>
      simp [ha, hb, h7.symm, h8.symm, h9.symm]
  have h03 : pt t 0 m = pt t 3 m ↔ t.b ⊔ t.p.l ≤ m := by
    rw [e0, e3, sup_le_iff, ← hl]
    by_cases hb : t.b ≤ m <;> simp [hb, h9.symm, eq_comm]
  have h04 : pt t 0 m = pt t 4 m ↔ t.p.l ≤ m := by rw [e0, e4, ← hl, eq_comm]
  have h12 : pt t 1 m = pt t 2 m ↔ t.b ≤ m := by
    rw [e1, e2]
    by_cases ha : t.a ≤ m <;> by_cases hb : t.b ≤ m <;> simp [ha, hb, h1, h9.symm]
  have h13 : pt t 1 m = pt t 3 m ↔ t.a ⊔ t.b ≤ m := by
    rw [e1, e3, sup_le_iff]
    by_cases ha : t.a ≤ m <;> by_cases hb : t.b ≤ m
    · simp [ha, hb, hab ha hb]
    all_goals simp [ha, hb, h2, h4, h9.symm]
  have h14 : pt t 1 m = pt t 4 m ↔ t.a ⊔ t.p.l ≤ m := by
    rw [e1, e4, sup_le_iff, ← hl]
    by_cases ha : t.a ≤ m <;> simp [ha, h4, eq_comm]
  have h23 : pt t 2 m = pt t 3 m ↔ t.a ≤ m := by
    rw [e2, e3]
    by_cases ha : t.a ≤ m <;> by_cases hb : t.b ≤ m
    · simp [ha, hb, hab ha hb]
    all_goals simp [ha, hb, h3, h4]
  have h24 : pt t 2 m = pt t 4 m ↔ t.a ⊔ t.b ≤ m := by
    rw [e2, e4, sup_le_iff]
    by_cases ha : t.a ≤ m <;> by_cases hb : t.b ≤ m
    · simp [ha, hb, hab ha hb]
    all_goals simp [ha, hb, h4, h5, h6]
  have h34 : pt t 3 m = pt t 4 m ↔ t.b ≤ m := by
    rw [e3, e4]
    by_cases hb : t.b ≤ m <;> simp [hb, h6]
  wlog hik : i ≤ k generalizing i k
  · rw [eq_comm, dist_comm]
    exact this k i (le_of_not_ge hik)
  rcases hik.eq_or_lt with rfl | hik
  · have : dist t i i = ⊥ := by fin_cases i <;> rfl
    simp [this]
  fin_cases i <;> fin_cases k <;> first
    | exact absurd hik (by decide)
    | exact hcoe h01 | exact hcoe h02 | exact hcoe h03 | exact hcoe h04 | exact hcoe h12
    | exact hcoe h13 | exact hcoe h14 | exact hcoe h23 | exact hcoe h24 | exact hcoe h34

theorem agree_pt_iff (t : Tile L) (i k : Fin 5) (a : L) :
    agree a (pt t i) (pt t k) ↔ dist t i k ≤ (a : WithBot L) :=
  ⟨fun h => (pt_eq_iff t i k a).1 (h a le_rfl),
    fun h m hm => (pt_eq_iff t i k m).2 (h.trans (WithBot.coe_le_coe.2 hm))⟩

-- The distances from a point of a tile to two consecutive points are comparable.
theorem dist_comparable (t : Tile L) (i j : Fin 5) :
    dist t i j ≤ dist t i (j + 1) ∨ dist t i (j + 1) ≤ dist t i j := by
  have h₀ : ∀ x : WithBot L, (⊥ : WithBot L) ≤ x := fun _ => bot_le
  have h₁ : t.a ⊔ t.p.l ≤ t.a ⊔ t.b := sup_le le_sup_left t.le_sup
  have h₂ : t.b ⊔ t.p.l ≤ t.a ⊔ t.b := sup_le le_sup_right t.le_sup
  have hl : ∀ {x y : L}, x ≤ y → ∀ {P : Prop}, ((x : WithBot L) ≤ y) ∨ P := fun h =>
    Or.inl (WithBot.coe_le_coe.2 h)
  have hr : ∀ {x y : L}, x ≤ y → ∀ {P : Prop}, P ∨ ((x : WithBot L) ≤ y) := fun h =>
    Or.inr (WithBot.coe_le_coe.2 h)
  fin_cases i <;> fin_cases j <;> first
    | exact Or.inl (h₀ _) | exact Or.inr (h₀ _) | exact Or.inl le_rfl
    | exact hl le_sup_left | exact hl le_sup_right | exact hr le_sup_left | exact hr le_sup_right
    | exact hl h₁ | exact hl h₂ | exact hr h₁ | exact hr h₂

-- The distances between consecutive points of a tile.
def side (t : Tile L) : Fin 5 → L := ![t.a, t.b, t.a, t.b, t.p.l]

theorem dist_succ (t : Tile L) (j : Fin 5) : dist t j (j + 1) = ((side t j : L) : WithBot L) := by
  fin_cases j <;> rfl

-- The pairs of consecutive points of a tile. The last one is the pair the tile is built on.
noncomputable def edge (t : Tile L) (j : Fin 5) : Pair L where
  u := pt t j
  v := pt t (j + 1)
  l := side t j
  eq_iff m := by rw [pt_eq_iff, dist_succ, WithBot.coe_le_coe]

/-! ### Sites

The sites are the pairs and the tiles. They are the vertices of a finite graph with one edge for
each side of a tile, joining that side, as a pair, to the tile. -/

variable (L) in
abbrev Site : Type u := Pair L ⊕ Tile L

noncomputable def fst (f : Tile L × Fin 5) : Site L := .inl (edge f.1 f.2)

def snd (f : Tile L × Fin 5) : Site L := .inr f.1

-- The points of a site.
noncomputable def pts : Site L → Set (L → Fin 5)
  | .inl p => {p.u, p.v}
  | .inr t => Set.range (pt t)

theorem pts_fst_subset (f : Tile L × Fin 5) : pts (fst f) ⊆ pts (snd f) := by
  rintro x (rfl | rfl)
  · exact ⟨f.2, rfl⟩
  · exact ⟨f.2 + 1, rfl⟩

-- Two points of a site that agree above `a` and above `b` agree above `a ⊓ b`.
theorem agree_inf_of_mem {s : Site L} {x y : L → Fin 5} (hx : x ∈ pts s) (hy : y ∈ pts s)
    {a b : L} (ha : agree a x y) (hb : agree b x y) : agree (a ⊓ b) x y := by
  rcases s with p | t
  · have key : agree a p.u p.v → agree b p.u p.v → agree (a ⊓ b) p.u p.v := by
      simp only [Pair.agree_iff]
      exact le_inf
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (agree _).refl' _
    · exact key ha hb
    · exact (agree _).symm' (key ((agree _).symm' ha) ((agree _).symm' hb))
    · exact (agree _).refl' _
  · obtain ⟨i, rfl⟩ := hx
    obtain ⟨k, rfl⟩ := hy
    rw [agree_pt_iff] at ha hb ⊢
    rw [WithBot.coe_inf]
    exact le_inf ha hb

-- A point of a tile that agrees above `a` with one end of a side and above `b` with an end of the
-- same side agrees above `a ⊓ b` with an end of that side.
theorem exists_agree_inf (f : Tile L × Fin 5) {z u v : L → Fin 5} (hz : z ∈ pts (snd f))
    (hu : u ∈ pts (fst f)) (hv : v ∈ pts (fst f)) {a b : L} (ha : agree a z u)
    (hb : agree b z v) : ∃ w ∈ pts (fst f), agree (a ⊓ b) z w := by
  have hsame : ∀ w ∈ pts (fst f), agree a z w → agree b z w →
      ∃ w ∈ pts (fst f), agree (a ⊓ b) z w := fun w hw h₁ h₂ =>
    ⟨w, hw, agree_inf_of_mem hz (pts_fst_subset f hw) h₁ h₂⟩
  obtain ⟨i, rfl⟩ := hz
  have hdiff : ∀ {a b : L}, agree a (pt f.1 i) (pt f.1 f.2) →
      agree b (pt f.1 i) (pt f.1 (f.2 + 1)) →
      ∃ w ∈ pts (fst f), agree (a ⊓ b) (pt f.1 i) w := by
    intro a b h₁ h₂
    rw [agree_pt_iff] at h₁ h₂
    rcases dist_comparable f.1 i f.2 with h | h
    · refine ⟨pt f.1 f.2, Or.inl rfl, ?_⟩
      rw [agree_pt_iff, WithBot.coe_inf]
      exact le_inf h₁ (h.trans h₂)
    · refine ⟨pt f.1 (f.2 + 1), Or.inr rfl, ?_⟩
      rw [agree_pt_iff, WithBot.coe_inf]
      exact le_inf (h.trans h₁) h₂
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact hsame _ (Or.inl rfl) ha hb
  · exact hdiff ha hb
  · exact inf_comm a b ▸ hdiff hb ha
  · exact hsame _ (Or.inr rfl) ha hb

/-! ### The equivalence relations -/

section Space

variable (G : FiniteGraphCover (fst (L := L)) snd)

-- One copy of the points of a site for each vertex of the cover above it.
def Space : Type u := {p : (L → Fin 5) × G.V // p.1 ∈ pts (G.node p.2)}

instance instFiniteSpace [Finite L] : Finite (Space G) := by unfold Space; infer_instance

-- The sides that contain a point agreeing with `x` above `a`.
def visible (a : L) (x : L → Fin 5) : Set (Tile L × Fin 5) :=
  {f | ∃ u ∈ pts (fst f), agree a x u}

theorem visible_congr {a : L} {x y : L → Fin 5} (h : agree a x y) :
    visible a x = visible a y := by
  ext f
  exact ⟨fun ⟨u, hu, h'⟩ => ⟨u, hu, (agree a).trans' ((agree a).symm' h) h'⟩,
    fun ⟨u, hu, h'⟩ => ⟨u, hu, (agree a).trans' h h'⟩⟩

-- The equivalence relation attached to `a`.
def rel (a : L) : Setoid (Space G) where
  r p q := agree a p.1.1 q.1.1 ∧ G.conn (visible a p.1.1) p.1.2 q.1.2
  iseqv := by
    refine ⟨fun p => ⟨(agree a).refl' _, (G.conn _).refl' _⟩, ?_, ?_⟩
    · rintro p q ⟨h₁, h₂⟩
      exact ⟨(agree a).symm' h₁, visible_congr h₁ ▸ (G.conn _).symm' h₂⟩
    · rintro p q r ⟨h₁, h₂⟩ ⟨k₁, k₂⟩
      rw [← visible_congr h₁] at k₂
      exact ⟨(agree a).trans' h₁ k₁, (G.conn _).trans' h₂ k₂⟩

theorem rel_mono {a b : L} (h : a ≤ b) : rel G a ≤ rel G b := by
  rintro p q ⟨h₁, h₂⟩
  refine ⟨agree_mono h h₁, G.conn_mono ?_ h₂⟩
  rintro f ⟨u, hu, hu'⟩
  exact ⟨u, hu, agree_mono h hu'⟩

-- Points at one vertex of the cover that agree above `a` are related.
theorem rel_same (a : L) {v : G.V} {x y : L → Fin 5} (hx : x ∈ pts (G.node v))
    (hy : y ∈ pts (G.node v)) (h : agree a x y) : rel G a ⟨(x, v), hx⟩ ⟨(y, v), hy⟩ :=
  ⟨h, (G.conn _).refl' v⟩

variable {G}

theorem mem_pts_src {e : G.E} {x : L → Fin 5} (hx : x ∈ pts (fst (G.lab e))) :
    x ∈ pts (G.node (G.src e)) := by rwa [G.node_src]

theorem mem_pts_tgt {e : G.E} {x : L → Fin 5} (hx : x ∈ pts (fst (G.lab e))) :
    x ∈ pts (G.node (G.tgt e)) := by
  rw [G.node_tgt]
  exact pts_fst_subset _ hx

-- The two copies of an end of a side at the two ends of an edge of the cover are related.
theorem rel_edge (a : L) {e : G.E} {x : L → Fin 5} (hx : x ∈ pts (fst (G.lab e))) :
    rel G a ⟨(x, G.src e), mem_pts_src hx⟩ ⟨(x, G.tgt e), mem_pts_tgt hx⟩ :=
  ⟨(agree a).refl' x, G.conn_edge (α := visible a x) ⟨x, hx, (agree a).refl' x⟩⟩

variable (G)

-- Moving a property and a relation along a path in the cover.
theorem transport {α : Set (Tile L × Fin 5)} (r : Setoid (Space G)) (P : (L → Fin 5) → Prop)
    (hsrc : ∀ e, G.lab e ∈ α → ∀ z, ∀ hz : z ∈ pts (G.node (G.src e)), P z →
      ∃ z', ∃ hz' : z' ∈ pts (G.node (G.tgt e)), P z' ∧ r ⟨(z, _), hz⟩ ⟨(z', _), hz'⟩)
    (htgt : ∀ e, G.lab e ∈ α → ∀ z, ∀ hz : z ∈ pts (G.node (G.tgt e)), P z →
      ∃ z', ∃ hz' : z' ∈ pts (G.node (G.src e)), P z' ∧ r ⟨(z, _), hz⟩ ⟨(z', _), hz'⟩)
    {v w : G.V} (h : G.conn α v w) :
    (∀ z, ∀ hz : z ∈ pts (G.node v), P z →
      ∃ z', ∃ hz' : z' ∈ pts (G.node w), P z' ∧ r ⟨(z, v), hz⟩ ⟨(z', w), hz'⟩) ∧
    (∀ z, ∀ hz : z ∈ pts (G.node w), P z →
      ∃ z', ∃ hz' : z' ∈ pts (G.node v), P z' ∧ r ⟨(z, w), hz⟩ ⟨(z', v), hz'⟩) := by
  induction h with
  | rel v w h =>
    obtain ⟨e, he, rfl, rfl⟩ := h
    exact ⟨hsrc e he, htgt e he⟩
  | refl v =>
    exact ⟨fun z hz h => ⟨z, hz, h, r.refl' _⟩, fun z hz h => ⟨z, hz, h, r.refl' _⟩⟩
  | symm v w _ ih => exact ⟨ih.2, ih.1⟩
  | trans u v w _ _ ih₁ ih₂ =>
    constructor
    · intro z hz h
      obtain ⟨z', hz', h', k⟩ := ih₁.1 z hz h
      obtain ⟨z'', hz'', h'', k'⟩ := ih₂.1 z' hz' h'
      exact ⟨z'', hz'', h'', r.trans' k k'⟩
    · intro z hz h
      obtain ⟨z', hz', h', k⟩ := ih₂.2 z hz h
      obtain ⟨z'', hz'', h'', k'⟩ := ih₁.2 z' hz' h'
      exact ⟨z'', hz'', h'', r.trans' k k'⟩

theorem rel_inf (hG : ∀ α β, G.conn (α ∩ β) = G.conn α ⊓ G.conn β) (a b : L) :
    rel G (a ⊓ b) = rel G a ⊓ rel G b := by
  refine le_antisymm (le_inf (rel_mono G inf_le_left) (rel_mono G inf_le_right)) ?_
  rintro ⟨⟨x, v⟩, hx⟩ ⟨⟨y, w⟩, hy⟩ ⟨⟨ha, hva⟩, ⟨hb, hvb⟩⟩
  have hvw : G.conn (visible a x ∩ visible b x) v w := by
    rw [hG]
    exact ⟨hva, hvb⟩
  have hstep : ∀ e, G.lab e ∈ visible a x ∩ visible b x → ∀ z ∈ pts (snd (G.lab e)),
      agree a x z ∧ agree b x z →
      ∃ z' ∈ pts (fst (G.lab e)), (agree a x z' ∧ agree b x z') ∧ agree (a ⊓ b) z z' := by
    rintro e ⟨⟨u₁, hu₁, h₁⟩, ⟨u₂, hu₂, h₂⟩⟩ z hz ⟨hza, hzb⟩
    obtain ⟨z', hz', h⟩ := exists_agree_inf _ hz hu₁ hu₂
      ((agree a).trans' ((agree a).symm' hza) h₁) ((agree b).trans' ((agree b).symm' hzb) h₂)
    exact ⟨z', hz', ⟨(agree a).trans' hza (agree_mono inf_le_left h),
      (agree b).trans' hzb (agree_mono inf_le_right h)⟩, h⟩
  obtain ⟨z, hz, ⟨hza, hzb⟩, hrel⟩ := (transport G (rel G (a ⊓ b))
    (fun z => agree a x z ∧ agree b x z) (fun e he z hz h => by
      obtain ⟨z', hz', h', h''⟩ := hstep e he z (pts_fst_subset _ (by rwa [← G.node_src])) h
      exact ⟨z', mem_pts_tgt hz', h', (rel G _).trans' (rel_same G _ hz (mem_pts_src hz') h'')
        (rel_edge _ hz')⟩) (fun e he z hz h => by
      obtain ⟨z', hz', h', h''⟩ := hstep e he z (by rwa [← G.node_tgt]) h
      exact ⟨z', mem_pts_src hz', h', (rel G _).trans' (rel_same G _ hz (mem_pts_tgt hz') h'')
        ((rel G _).symm' (rel_edge _ hz'))⟩) hvw).1 x hx ⟨(agree a).refl' x, (agree b).refl' x⟩
  exact (rel G _).trans' hrel (rel_same G _ hz hy (agree_inf_of_mem hz hy
    ((agree a).trans' ((agree a).symm' hza) ha) ((agree b).trans' ((agree b).symm' hzb) hb)))

section Sup

variable {a b : L}

-- The ends of a pair at distance at most `a ⊔ b` are linked through the tile with sides `a`, `b`.
theorem link_pair {v : G.V} {p : Pair L} (hv : G.node v = .inl p) (hp : p.l ≤ a ⊔ b)
    (hu : p.u ∈ pts (G.node v)) (hv' : p.v ∈ pts (G.node v)) :
    (rel G a ⊔ rel G b) ⟨(p.u, v), hu⟩ ⟨(p.v, v), hv'⟩ := by
  have hA : rel G a ≤ rel G a ⊔ rel G b := le_sup_left
  have hB : rel G b ≤ rel G a ⊔ rel G b := le_sup_right
  let t : Tile L := ⟨p, a, b, hp⟩
  obtain ⟨e, ⟨rfl, he⟩, -⟩ := G.existsUnique_src v (t, 4) hv
  have hm : ∀ i, pt t i ∈ pts (G.node (G.tgt e)) := fun i => by
    rw [G.node_tgt, he]
    exact ⟨i, rfl⟩
  have hs : ∀ (c : L) (i : Fin 5), side t i ≤ c →
      rel G c ⟨(pt t i, G.tgt e), hm i⟩ ⟨(pt t (i + 1), G.tgt e), hm (i + 1)⟩ := fun c i hi =>
    rel_same G c _ _ ((agree_pt_iff t i (i + 1) c).2 (by
      rw [dist_succ]
      exact WithBot.coe_le_coe.2 hi))
  have hu' : p.u ∈ pts (fst (G.lab e)) := he ▸ Or.inl rfl
  have hv'' : p.v ∈ pts (fst (G.lab e)) := he ▸ Or.inr rfl
  have h := (rel G a ⊔ rel G b).trans' ((rel G a ⊔ rel G b).trans' (hA (hs a 0 le_rfl))
    (hB (hs b 1 le_rfl))) ((rel G a ⊔ rel G b).trans' (hA (hs a 2 le_rfl)) (hB (hs b 3 le_rfl)))
  exact (rel G a ⊔ rel G b).trans' (hA (rel_edge a hu')) ((rel G a ⊔ rel G b).symm'
    ((rel G a ⊔ rel G b).trans' (hA (rel_edge a hv'')) h))

-- Points at one vertex of the cover that agree above `a ⊔ b` are linked.
theorem link_same {v : G.V} {x y : L → Fin 5} (hx : x ∈ pts (G.node v))
    (hy : y ∈ pts (G.node v)) (h : agree (a ⊔ b) x y) :
    (rel G a ⊔ rel G b) ⟨(x, v), hx⟩ ⟨(y, v), hy⟩ := by
  have hx' := hx
  have hy' := hy
  rcases hv : G.node v with p | t <;> rw [hv] at hx' hy'
  · rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact (rel G a ⊔ rel G b).refl' _
    · exact link_pair G hv ((p.agree_iff _).1 h) hx hy
    · exact (rel G a ⊔ rel G b).symm'
        (link_pair G hv ((p.agree_iff _).1 ((agree _).symm' h)) hy hx)
    · exact (rel G a ⊔ rel G b).refl' _
  have hm : ∀ i, pt t i ∈ pts (G.node v) := fun i => hv ▸ ⟨i, rfl⟩
  -- Consecutive points are linked at the vertex of the cover over their side.
  have hstep : ∀ j, side t j ≤ a ⊔ b →
      (rel G a ⊔ rel G b) ⟨(pt t j, v), hm j⟩ ⟨(pt t (j + 1), v), hm (j + 1)⟩ := by
    intro j hj
    obtain ⟨e, ⟨rfl, he⟩, -⟩ := G.existsUnique_tgt v (t, j) hv
    have hs : G.node (G.src e) = .inl (edge t j) := by rw [G.node_src, he]; rfl
    have h₀ : pt t j ∈ pts (fst (G.lab e)) := he ▸ Or.inl rfl
    have h₁ : pt t (j + 1) ∈ pts (fst (G.lab e)) := he ▸ Or.inr rfl
    have hA : rel G a ≤ rel G a ⊔ rel G b := le_sup_left
    exact (rel G a ⊔ rel G b).trans' ((rel G a ⊔ rel G b).symm' (hA (rel_edge a h₀)))
      ((rel G a ⊔ rel G b).trans' (link_pair G hs hj (mem_pts_src h₀) (mem_pts_src h₁))
        (hA (rel_edge a h₁)))
  have hall : ∀ i k, i < k → agree (a ⊔ b) (pt t i) (pt t k) →
      (rel G a ⊔ rel G b) ⟨(pt t i, v), hm i⟩ ⟨(pt t k, v), hm k⟩ := by
    intro i k hik h
    rw [agree_pt_iff] at h
    have ha : t.a ≤ a ⊔ b → _ := hstep 0
    have hb : t.b ≤ a ⊔ b → _ := hstep 1
    have ha' : t.a ≤ a ⊔ b → _ := hstep 2
    have hb' : t.b ≤ a ⊔ b → _ := hstep 3
    have hl : t.p.l ≤ a ⊔ b → _ := hstep 4
    have hcoe : ∀ {c : L}, (c : WithBot L) ≤ (a ⊔ b : L) → c ≤ a ⊔ b := WithBot.coe_le_coe.1
    fin_cases i <;> fin_cases k <;> try exact absurd hik (by decide)
    · exact ha (hcoe h)
    · have h := sup_le_iff.1 (hcoe h)
      exact (rel G a ⊔ rel G b).trans' (ha h.1) (hb h.2)
    · have h := sup_le_iff.1 (hcoe h)
      exact (rel G a ⊔ rel G b).symm' ((rel G a ⊔ rel G b).trans' (hb' h.1) (hl h.2))
    · exact (rel G a ⊔ rel G b).symm' (hl (hcoe h))
    · exact hb (hcoe h)
    · have h := sup_le_iff.1 (hcoe h)
      exact (rel G a ⊔ rel G b).trans' (hb h.2) (ha' h.1)
    · have h := sup_le_iff.1 (hcoe h)
      exact (rel G a ⊔ rel G b).symm' ((rel G a ⊔ rel G b).trans' (hl h.2) (ha h.1))
    · exact ha' (hcoe h)
    · have h := sup_le_iff.1 (hcoe h)
      exact (rel G a ⊔ rel G b).trans' (ha' h.1) (hb' h.2)
    · exact hb' (hcoe h)
  obtain ⟨i, rfl⟩ := hx'
  obtain ⟨k, rfl⟩ := hy'
  rcases lt_trichotomy i k with hik | rfl | hik
  · exact hall i k hik h
  · exact (rel G a ⊔ rel G b).refl' _
  · exact (rel G a ⊔ rel G b).symm' (hall k i hik ((agree _).symm' h))

theorem rel_sup (a b : L) : rel G (a ⊔ b) = rel G a ⊔ rel G b := by
  refine le_antisymm ?_ (sup_le (rel_mono G le_sup_left) (rel_mono G le_sup_right))
  rintro ⟨⟨x, v⟩, hx⟩ ⟨⟨y, w⟩, hy⟩ ⟨hxy, hvw⟩
  have hA : rel G a ≤ rel G a ⊔ rel G b := le_sup_left
  obtain ⟨z, hz, hxz, hrel⟩ := (transport G (α := visible (a ⊔ b) x) (rel G a ⊔ rel G b)
    (fun z => agree (a ⊔ b) x z)
    (fun e ⟨u, hu, h⟩ z hz hxz => ⟨u, mem_pts_tgt hu, h, (rel G a ⊔ rel G b).trans'
      (link_same G hz (mem_pts_src hu) ((agree _).trans' ((agree _).symm' hxz) h))
      (hA (rel_edge a hu))⟩)
    (fun e ⟨u, hu, h⟩ z hz hxz => ⟨u, mem_pts_src hu, h, (rel G a ⊔ rel G b).trans'
      (link_same G hz (mem_pts_tgt hu) ((agree _).trans' ((agree _).symm' hxz) h))
      ((rel G a ⊔ rel G b).symm' (hA (rel_edge a hu)))⟩) hvw).1 x hx ((agree _).refl' x)
  exact (rel G a ⊔ rel G b).trans' hrel
    (link_same G hz hy ((agree _).trans' ((agree _).symm' hxz) hxy))

end Sup

theorem rel_injective : Function.Injective (rel G) := by
  classical
  have key : ∀ a b : L, rel G a = rel G b → a ≤ b := by
    intro a b h
    let p : Pair L := ⟨fun _ => 0, fun m => if a ≤ m then 0 else 1, a, fun m => by
      by_cases hm : a ≤ m <;> simp [hm]⟩
    obtain ⟨v, hv⟩ := G.node_surjective (.inl p)
    have h₁ : rel G a ⟨(p.u, v), hv ▸ Or.inl rfl⟩ ⟨(p.v, v), hv ▸ Or.inr rfl⟩ :=
      rel_same G a _ _ ((p.agree_iff a).2 le_rfl)
    rw [h] at h₁
    exact (p.agree_iff b).1 h₁.1
  exact fun a b h => le_antisymm (key a b h) (key b a h.symm)

end Space

/-- **Pudlák–Tůma theorem.** Every finite lattice embeds in the lattice of partitions of a finite
set. For every finite lattice $L$ there are a finite set $X$ and an injective map from $L$ to the
equivalence relations on $X$ that preserves binary joins and meets. The meet of two equivalence
relations is their intersection, and their join is the equivalence relation they generate. The
map need not preserve the bottom or the top of $L$.

Source: P. Pudlák and J. Tůma, Every finite lattice can be embedded in a finite partition lattice,
Algebra Universalis 10 (1980), 74-95, https://doi.org/10.1007/BF02482893 (not read; unverified).
The proof is derived here. -/
public theorem exists_injective_latticeHom_setoid (L : Type u) [Lattice L] [Finite L] :
    ∃ (X : Type u) (_ : Finite X) (f : LatticeHom L (Setoid X)), Function.Injective f := by
  obtain ⟨G, hG⟩ := FiniteGraphCover.exists_conn_inter (fst (L := L)) snd
  exact ⟨Space G, inferInstance,
    { toFun := rel G, map_sup' := rel_sup G, map_inf' := rel_inf G hG }, rel_injective G⟩

end MathlibExt.Order.PartitionLatticeEmbedding
