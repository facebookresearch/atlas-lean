/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.Norinori.Board

/-!
# Assembling rectangular arrays of Norinori tiles

Room labels encode the two tile coordinates and the index of the room in that tile. Thus
rooms never cross a seam. In a forward filling, a black square on a seam can only be at a
port. In the converse direction a port known to be paired inside the tile excludes a black
square directly across the seam, without any assumption on the other boundary squares.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Norinori.Assembly

open Board Tile
open BkVPGRecognition (GridAdj)
open EyeWitless renaming eye → label

abbrev ArrayOf (α : Type) := ℕ → ℕ → α

def pair (a b : ℕ) := (a + b) * (a + b) + a

private theorem pair_lt {a b c d : ℕ} (h : a + b < c + d) : pair a b < pair c d := by
  have hm := Nat.mul_le_mul h h
  rw [Nat.succ_mul, Nat.mul_succ] at hm
  unfold pair
  omega

private theorem pair_eq {a b c d : ℕ} : pair a b = pair c d ↔ a = c ∧ b = d := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have he : a + b = c + d := by
    rcases lt_trichotomy (a + b) (c + d) with hl | he | hg
    · exact ((pair_lt hl).ne h).elim
    · exact he
    · exact ((pair_lt hg).ne h.symm).elim
  unfold pair at h
  rw [he] at h
  omega

def num (rs : Rooms) (x : ℕ) := rs.findIdx fun r => r.contains x

private theorem num_spec {rs : Rooms} {r : List ℕ} {x y : ℕ} (nd : rs.flatten.Nodup)
    (hr : r ∈ rs) (hx : x ∈ r) (hy : y ∈ rs.flatten) : num rs y = num rs x ↔ y ∈ r := by
  induction rs with
  | nil => contradiction
  | cons s rs ih =>
    rw [List.flatten_cons, List.nodup_append] at nd
    rw [List.flatten_cons, List.mem_append] at hy
    simp only [num, List.findIdx_cons, List.contains_iff_mem]
    rcases List.mem_cons.mp hr with he | he
    · subst s
      by_cases h : y ∈ r <;> simp [hx, h]
    · have disj {z} (hz : z ∈ r) : z ∉ s := fun hm =>
        nd.2.2 z hm z (List.mem_flatten.mpr ⟨r, he, hz⟩) rfl
      by_cases h : y ∈ s
      · simp [h, disj hx, show y ∉ r from fun hr' => disj hr' h]
      · simpa [h, disj hx, num] using ih nd.2.1 he (hy.resolve_left h)

def atCell (i j x : ℕ) : Cell := (i * 21 + x / 21, j * 21 + x % 21)

def offset (p : Cell) := p.1 % 21 * 21 + p.2 % 21

theorem offset_lt (p : Cell) : offset p < 441 := by unfold offset; omega

theorem coord (p : Cell) : atCell (p.1 / 21) (p.2 / 21) (offset p) = p := by
  simp only [Prod.ext_iff, atCell, offset]
  omega

theorem coord_inv {i j x : ℕ} (hx : x < 441) :
    (atCell i j x).1 / 21 = i ∧ (atCell i j x).2 / 21 = j ∧ offset (atCell i j x) = x := by
  simp only [atCell, offset]
  omega

private theorem inject {i j u v x y : ℕ} (hx : x < 441) (hy : y < 441)
    (e : atCell i j x = atCell u v y) : i = u ∧ j = v ∧ x = y := by
  have hc := coord_inv (i := i) (j := j) hx
  rw [e] at hc
  obtain ⟨h₁, h₂, h₃⟩ := coord_inv (i := u) (j := v) hy
  exact ⟨hc.1.symm.trans h₁, hc.2.1.symm.trans h₂, hc.2.2.symm.trans h₃⟩

theorem adjacent {i j x y : ℕ} : GridAdj (atCell i j x) (atCell i j y) ↔ adj x y := by
  simp only [GridAdj, atCell, adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  omega

def entry (F : ArrayOf Rooms) (p : Cell) :=
  let i := p.1 / 21
  let j := p.2 / 21
  pair i (pair j (num (F i j) (offset p)))

def board (m n : ℕ) (F : ArrayOf Rooms) : NorinoriInstance :=
  (List.range (m * 21)).map fun a => (List.range (n * 21)).map fun b => entry F (a, b)

structure Layout (m n : ℕ) (F : ArrayOf Rooms) : Prop where
  height : 0 < m
  width : 0 < n
  rooms : ∀ i j, valid (F i j)

variable {m n i j x y : ℕ} {F : ArrayOf Rooms}

private theorem row_eq (hi : i < m * 21) :
    (board m n F).getD i [] = (List.range (n * 21)).map fun b => entry F (i, b) := by
  rw [List.getD_eq_getElem _ _ (by simpa [board])]
  simp [board]

theorem dims (L : Layout m n F) : rows (board m n F) = m * 21 ∧ cols (board m n F) = n * 21 := by
  have hp := L.height
  have e : (board m n F).headD [] = (board m n F).getD 0 [] := by
    cases board m n F <;> rfl
  rw [cols, e, row_eq (by omega : 0 < m * 21)]
  simp [rows, board]

theorem on_iff (L : Layout m n F) {p : Cell} :
    On (board m n F) p ↔ p.1 / 21 < m ∧ p.2 / 21 < n := by
  rw [On, (dims L).1, (dims L).2]
  omega

theorem on_cell (L : Layout m n F) (hi : i < m) (hj : j < n) (hx : x < 441) :
    On (board m n F) (atCell i j x) := by
  rw [on_iff L, (coord_inv hx).1, (coord_inv hx).2.1]
  exact ⟨hi, hj⟩

theorem split_cell (L : Layout m n F) {p : Cell} (hp : On (board m n F) p) :
    ∃ i < m, ∃ j < n, ∃ x < 441, p = atCell i j x :=
  ⟨_, ((on_iff L).mp hp).1, _, ((on_iff L).mp hp).2, _, offset_lt p, (coord p).symm⟩

theorem cell_label (L : Layout m n F) (hi : i < m) (hj : j < n) (hx : x < 441) :
    label (board m n F) (atCell i j x) = pair i (pair j (num (F i j) x)) := by
  have hon := on_cell L hi hj hx
  rw [On, (dims L).1, (dims L).2] at hon
  rw [label, row_eq hon.1, List.getD_eq_getElem _ _ (by simpa using hon.2)]
  simp only [List.getElem_map, List.getElem_range, entry, (coord_inv hx).1, (coord_inv hx).2.1,
    (coord_inv hx).2.2]

private theorem small (L : Layout m n F) {r : List ℕ} (hr : r ∈ F i j) (hx : x ∈ r) :
    x < 441 := ((valid_spec (L.rooms i j)).1 x).mp (List.mem_flatten.mpr ⟨r, hr, hx⟩)

private theorem same (L : Layout m n F) (hi : i < m) (hj : j < n)
    {r : List ℕ} (hr : r ∈ F i j) (hx : x ∈ r) (hy : y ∈ r) :
    label (board m n F) (atCell i j y) = label (board m n F) (atCell i j x) := by
  rw [cell_label L hi hj (small L hr hy), cell_label L hi hj (small L hr hx),
    (num_spec (valid_spec (L.rooms i j)).2 hr hx (List.mem_flatten.mpr ⟨r, hr, hy⟩)).mpr hy]

private theorem fibre (L : Layout m n F) (hi : i < m) (hj : j < n)
    {r : List ℕ} (hr : r ∈ F i j) (hx : x ∈ r) {p : Cell} (hp : On (board m n F) p)
    (he : label (board m n F) p = label (board m n F) (atCell i j x)) :
    ∃ y ∈ r, p = atCell i j y := by
  obtain ⟨u, hu, v, hv, y, hy, rfl⟩ := split_cell L hp
  rw [cell_label L hu hv hy, cell_label L hi hj (small L hr hx), pair_eq, pair_eq] at he
  obtain ⟨rfl, rfl, hn⟩ := he
  obtain ⟨hm, nd⟩ := valid_spec (L.rooms u v)
  exact ⟨y, (num_spec nd hr hx ((hm y).mpr hy)).mp hn, rfl⟩

private theorem connected {α : Type} (G : SimpleGraph α) {r : List ℕ} (h : linked r)
    (f : ∀ x, x ∈ r → α) (e : ∀ x y hx hy, adj x y → G.Adj (f x hx) (f y hy))
    (a b : ℕ) (ha : a ∈ r) (hb : b ∈ r) : G.Reachable (f a ha) (f b hb) := by
  induction r using linked.induct generalizing a b with
  | case1 => contradiction
  | case2 x =>
    simp only [List.mem_singleton] at ha hb
    subst a b
    exact .refl _
  | case3 x y ys ih =>
    rw [linked, Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨⟨z, hz, he⟩, hl⟩ := h
    let g := fun t ht => f t (List.mem_cons_of_mem x (l := y :: ys) ht)
    have reach (t) (ht : t ∈ x :: y :: ys) : G.Reachable (f t ht) (g z hz) := by
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact (e _ _ _ _ he).reachable
      · exact ih hl g (fun a b _ _ => e a b _ _) t z ht' hz
    exact (reach a ha).trans (reach b hb).symm

theorem wellFormed (L : Layout m n F) : WellFormed (board m n F) := by
  have hm := L.height
  have hn := L.width
  refine ⟨by rw [(dims L).1]; omega, by rw [(dims L).2]; omega, ?_, ?_⟩
  · intro row hr
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hr
    rw [(dims L).2]; simp
  intro k a b
  let D := board m n F
  change Room D k at a b
  have hpa : On D (xy a.val) := ⟨a.val.1.isLt, a.val.2.isLt⟩
  have hpb : On D (xy b.val) := ⟨b.val.1.isLt, b.val.2.isLt⟩
  have lab : label D (xy a.val) = k := a.property
  have lab' : label D (xy b.val) = k := b.property
  obtain ⟨i, hi, j, hj, x, hx, ex⟩ := split_cell L hpa
  rw [ex] at lab
  obtain ⟨r, hr, hxr⟩ := List.mem_flatten.mp ((valid_spec (L.rooms i j)).1 x |>.mpr hx)
  obtain ⟨y, hyr, ey⟩ := fibre L hi hj hr hxr hpb (lab'.trans lab.symm)
  have hpos (z) (hz : z ∈ r) : ∃ c : Room D k, xy c.val = atCell i j z := by
    obtain ⟨c, hc⟩ := index (on_cell L hi hj (small L hr hz))
    refine ⟨⟨c, ?_⟩, hc⟩
    change label D (xy c) = k
    rw [hc, same L hi hj hr hxr hz, lab]
  choose f hf using hpos
  have hlink := L.rooms i j
  simp only [valid, Bool.and_eq_true, List.all_eq_true] at hlink
  have sadj (u v) (hu : u ∈ r) (hv : v ∈ r) (he : adj u v) :
      (graph D k).Adj (f u hu) (f v hv) := by
    have edge : GridAdj (xy (f u hu).val) (xy (f v hv).val) := by rwa [hf, hf, adjacent]
    change (Grid D).Adj (f u hu).val (f v hv).val
    simp only [Grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff]
    exact (or_comm.trans (or_congr and_comm and_comm)).mpr edge
  have h := connected (graph D k) (hlink.1.1 r hr) f sadj x y hxr hyr
  rw [show f x hxr = a from Subtype.ext (xy.injective ((hf x hxr).trans ex.symm)),
    show f y hyr = b from Subtype.ext (xy.injective ((hf y hyr).trans ey.symm))] at h
  exact h

-- Restriction to one tile of a solution on the assembled board.
def restrict (B : Cell → Prop) (i j x : ℕ) := x < 441 ∧ B (atCell i j x)

variable {B : Cell → Prop}

theorem local_of (L : Layout m n F) (h : Solution (board m n F) B)
    (hi : i < m) (hj : j < n) : Local (F i j) (restrict B i j) := by
  constructor
  · intro r hr
    have hlink := L.rooms i j
    simp only [valid, Bool.and_eq_true, List.all_eq_true] at hlink
    have hn : r ≠ [] := by
      have := hlink.1.1 r hr
      rintro rfl
      contradiction
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil r hn
    obtain ⟨p, q, ne, ⟨hp, ep, bp⟩, ⟨hq, eq, bq⟩, cov⟩ :=
      h.pair _ (on_cell L hi hj (small L hr hz))
    obtain ⟨u, hu, rfl⟩ := fibre L hi hj hr hz hp ep
    obtain ⟨v, hv, rfl⟩ := fibre L hi hj hr hz hq eq
    refine ⟨u, v, fun e => ne (congrArg (atCell i j) e), ⟨hu, small L hr hu, bp⟩,
      ⟨hv, small L hr hv, bq⟩, ?_⟩
    rintro x ⟨hx, le, bx⟩
    exact (cov _ ⟨on_cell L hi hj le, same L hi hj hr hz hx, bx⟩).imp
      (fun he => (inject le (small L hr hu) he).2.2) (fun he => (inject le (small L hr hv) he).2.2)
  · intro p q z bp bq bz he he'
    have eq := (h.mate _ (on_cell L hi hj bp.1) bp.2).unique
      ⟨on_cell L hi hj bq.1, adjacent.mpr he, bq.2⟩
      ⟨on_cell L hi hj bz.1, adjacent.mpr he', bz.2⟩
    exact (inject bq.1 bz.1 eq).2.2
  · intro p hint bp
    obtain ⟨q, ⟨hq, he, bq⟩, _⟩ := h.mate _ (on_cell L hi hj bp.1) bp.2
    obtain ⟨u, hu, v, hv, y, hy, rfl⟩ := split_cell L hq
    have eq : u = i ∧ v = j := by
      have := bp.1
      simp only [inside, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hint
      simp only [GridAdj, atCell] at he
      omega
    obtain ⟨rfl, rfl⟩ := eq
    exact ⟨y, hy, ⟨hy, bq⟩, adjacent.mp he⟩

-- A matched port excludes the opposite port across a seam.
private theorem exclude (L : Layout m n F) (h : Solution (board m n F) B)
    {u v : ℕ} (hi : i < m) (hj : j < n) (hu : u < m) (hv : v < n)
    (hne : i ≠ u ∨ j ≠ v) (he : GridAdj (atCell i j x) (atCell u v y))
    (hx : Occupied (restrict B i j) x) (hy : Occupied (restrict B u v) y) : False := by
  obtain ⟨bx, z, bz, hz⟩ := hx
  have eq := (h.mate _ (on_cell L hi hj bx.1) bx.2).unique
    ⟨on_cell L hi hj bz.1, adjacent.mpr hz, bz.2⟩
    ⟨on_cell L hu hv hy.1.1, he, hy.1.2⟩
  obtain ⟨a, b, _⟩ := inject bz.1 hy.1.1 eq
  exact hne.elim (· a) (· b)

theorem vertical (L : Layout m n F) (h : Solution (board m n F) B) (hi : i + 1 < m) (hj : j < n) :
    Occupied (restrict B i j) 430 → ¬Occupied (restrict B (i + 1) j) 10 :=
  exclude (x := 430) (y := 10) (i := i) L h (by omega) hj hi hj (.inl (by omega))
    (by simp [GridAdj, atCell, Nat.add_mul])

theorem horizontal (L : Layout m n F) (h : Solution (board m n F) B) (hi : i < m) (hj : j + 1 < n) :
    Occupied (restrict B i j) 230 → ¬Occupied (restrict B i (j + 1)) 210 :=
  exclude (x := 230) (y := 210) (j := j) L h hi (by omega) hi hj (.inr (by omega))
    (by simp [GridAdj, atCell, Nat.add_mul])

structure Compatible (m n : ℕ) (P : ArrayOf Ports) : Prop where
  vert : ∀ i j, i + 1 < m → j < n → (P i j).south → ¬(P (i + 1) j).north
  horiz : ∀ i j, i < m → j + 1 < n → (P i j).east → ¬(P i (j + 1)).west

private theorem faces {z : ℕ} {p : Ports} (hp : inside z ∨ boundary p z) :
    (z / 21 = 0 → p.north) ∧ (z / 21 = 20 → p.south) ∧
    (z % 21 = 0 → p.west) ∧ (z % 21 = 20 → p.east) := by
  simp only [inside, boundary, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
    decide_eq_true_eq] at hp
  rcases hp with hp | (((⟨rfl, hb⟩ | ⟨rfl, hb⟩) | ⟨rfl, hb⟩) | ⟨rfl, hb⟩)
  · exact ⟨by omega, by omega, by omega, by omega⟩
  all_goals simp [hb]

private theorem seam {u v : ℕ} (hx : x < 441) (hy : y < 441)
    (e : GridAdj (atCell i j x) (atCell u v y)) :
    (i = u ∧ j = v) ∨ (i + 1 = u ∧ j = v ∧ x / 21 = 20 ∧ y / 21 = 0) ∨
    (u + 1 = i ∧ j = v ∧ y / 21 = 20 ∧ x / 21 = 0) ∨
    (j + 1 = v ∧ i = u ∧ x % 21 = 20 ∧ y % 21 = 0) ∨
    (v + 1 = j ∧ i = u ∧ y % 21 = 20 ∧ x % 21 = 0) := by
  simp only [GridAdj, atCell] at e
  rcases e with ⟨hi, he | he⟩ | ⟨hj, he | he⟩
  · by_cases h : j = v
    · exact .inl ⟨by omega, h⟩
    · exact .inr (.inr (.inr (.inl (by omega))))
  · by_cases h : j = v
    · exact .inl ⟨by omega, h⟩
    · exact .inr (.inr (.inr (.inr (by omega))))
  · by_cases h : i = u
    · exact .inl ⟨h, by omega⟩
    · exact .inr (.inl (by omega))
  · by_cases h : i = u
    · exact .inl ⟨h, by omega⟩
    · exact .inr (.inr (.inl (by omega)))

private theorem stay {P : ArrayOf Ports} (hc : Compatible m n P) {u v : ℕ}
    (hi : i < m) (hj : j < n) (hu : u < m) (hv : v < n) (hx : x < 441) (hy : y < 441)
    (ex : inside x ∨ boundary (P i j) x) (ey : inside y ∨ boundary (P u v) y)
    (e : GridAdj (atCell i j x) (atCell u v y)) : i = u ∧ j = v := by
  obtain ⟨xn, xs, xw, xe⟩ := faces ex
  obtain ⟨yn, ys, yw, ye⟩ := faces ey
  rcases seam hx hy e with h | ⟨rfl, rfl, a, b⟩ | ⟨rfl, rfl, a, b⟩ | ⟨rfl, rfl, a, b⟩ |
    ⟨rfl, rfl, a, b⟩
  · exact h
  · exact (hc.vert _ _ hu hj (xs a) (yn b)).elim
  · exact (hc.vert _ _ hi hj (ys a) (xn b)).elim
  · exact (hc.horiz _ _ hi hv (xe a) (yw b)).elim
  · exact (hc.horiz _ _ hi hj (ye a) (xw b)).elim

theorem assemble (L : Layout m n F) {P : ArrayOf Ports} (hc : Compatible m n P)
    (fill : ∀ i j, ∃ C, Filling (F i j) (P i j) C) : NorinoriFeasible (board m n F) := by
  choose C hc' using fill
  let paint (p : Cell) := C (p.1 / 21) (p.2 / 21) (offset p)
  have co {i j x : ℕ} (hx : x < 441) : paint (atCell i j x) ↔ C i j x := by
    simp only [paint, (coord_inv hx).1, (coord_inv hx).2.1, (coord_inv hx).2.2]
  apply feasible_iff.mpr
  refine ⟨paint, ?_, ?_⟩
  · intro p hp bp
    obtain ⟨i, hi, j, hj, x, hx, rfl⟩ := split_cell L hp
    have bx := (co hx).mp bp
    obtain ⟨y, ⟨by', hxy⟩, un⟩ := (hc' i j).mate x bx
    have hy := (hc' i j).bound y by'
    refine ⟨atCell i j y, ⟨on_cell L hi hj hy, adjacent.mpr hxy, (co hy).mpr by'⟩, ?_⟩
    rintro q ⟨hq, e, bq⟩
    obtain ⟨u, hu, v, hv, z, hz, rfl⟩ := split_cell L hq
    have bz := (co hz).mp bq
    obtain ⟨rfl, rfl⟩ := stay hc hi hj hu hv hx hz ((hc' i j).edge x bx) ((hc' u v).edge z bz) e
    exact congrArg _ (un z ⟨bz, adjacent.mp e⟩)
  · intro p hp
    obtain ⟨i, hi, j, hj, x, hx, rfl⟩ := split_cell L hp
    obtain ⟨r, hr, hxr⟩ := List.mem_flatten.mp ((valid_spec (L.rooms i j)).1 x |>.mpr hx)
    obtain ⟨u, v, hn, ⟨hu, bu⟩, ⟨hv, bv⟩, all⟩ := (hc' i j).pair _ hr
    have hu' := small L hr hu
    have hv' := small L hr hv
    refine ⟨atCell i j u, atCell i j v, fun e => hn (inject hu' hv' e).2.2,
      ⟨on_cell L hi hj hu', same L hi hj hr hxr hu, (co hu').mpr bu⟩,
      ⟨on_cell L hi hj hv', same L hi hj hr hxr hv, (co hv').mpr bv⟩, ?_⟩
    rintro q ⟨hq, eq, bq⟩
    obtain ⟨y, hy, rfl⟩ := fibre L hi hj hr hxr hq eq
    exact (all y ⟨hy, (co (small L hr hy)).mp bq⟩).imp (congrArg _) (congrArg _)

end MetaMathlibExt.Complexity.NPComplete.Norinori.Assembly
