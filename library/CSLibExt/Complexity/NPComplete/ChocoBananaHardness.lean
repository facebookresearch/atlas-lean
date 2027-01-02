/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.ChocoBananaDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.SatTimeM
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to CHOCO BANANA

A clue of size one or two is black, since neither a single square nor a domino can be a
white component. A tile uses five dominoes: a central choice and four gates. The tiles lie
on a rotated square lattice. Opposite gates on a shared edge cannot both point out.

Use one active column per variable and a row per monotone clause, with all positive rows below
negative rows. The rows read the columns in opposite orders. A row must use some incident
column, and a column cannot serve both polarities. In the converse construction every black
component has size at most two. To exclude rectangular white components it suffices to check
short boundaries, not connectivity of the entire white region.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChocoBanana

open SimpleGraph

private abbrev Pt := ℕ × ℕ
private abbrev Cell (h w : ℕ) := Fin h × Fin w
private abbrev xy {h w : ℕ} (p : Cell h w) : Pt := (p.1.val, p.2.val)

private def Step (p q : Pt) : Prop :=
  (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1) ∧ p.2 = q.2 ∨
  (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2) ∧ p.1 = q.1

private instance instDecidableStep (p q : Pt) : Decidable (Step p q) := by
  unfold Step; infer_instance

private theorem Step.symm {p q : Pt} (h : Step p q) : Step q p := by unfold Step at *; omega

private theorem Step.ne {p q : Pt} (h : Step p q) : p ≠ q := by
  rintro rfl; unfold Step at h; omega

private def Alone (B : Pt → Prop) (p : Pt) := B p ∧ ∀ q, Step p q → ¬B q

private def Gate (B : Pt → Prop) (p : Pt) :=
  B p ∧ (∃ q, Step p q ∧ B q) ∧ ∀ q, Step p q → B q → ∀ r, Step q r → B r → r = p

private def Thin (B : Pt → Prop) :=
  ∀ p, B p → ∀ q, Step p q → B q → ∀ r, Step p r → B r → q = r

private def Framed (B : Pt → Prop) (x y u v : ℕ) : Prop :=
  (∀ a, x ≤ a → a ≤ u → B (a, y - 1) ∧ B (a, v + 1)) ∧
  (∀ b, y ≤ b → b ≤ v → B (x - 1, b) ∧ B (u + 1, b))

section Components

variable {h w : ℕ} {b : Cell h w → Bool} {p q : Cell h w}

private theorem sameEdge : (areaGraph b).Adj p q ↔ Step (xy p) (xy q) ∧ b p = b q := by
  have hstep : (grid h w).Adj p q ↔ Step (xy p) (xy q) := by
    simp only [grid, boxProd_adj, pathGraph_adj, Step, Fin.ext_iff]
  change (grid h w).Adj p q ∧ (p ≠ q ∧ (b p = b q ∨ b q = b p)) ↔ _
  rw [hstep]
  exact ⟨fun h => ⟨h.1, h.2.2.elim id Eq.symm⟩,
    fun h => ⟨h.1, fun e => h.1.ne (congrArg xy e), .inl h.2⟩⟩

private theorem inArea : q ∈ area b p ↔ (areaGraph b).Reachable p q := by
  change (areaGraph b).connectedComponentMk q = _ ↔ _
  rw [eq_comm, ConnectedComponent.eq]

private theorem sameColor (h : q ∈ area b p) : b p = b q := by
  obtain ⟨w⟩ := inArea.mp h
  clear h
  induction w with
  | nil => rfl
  | cons e _ ih => exact ((sameEdge.mp e).2).trans ih

private theorem singleRect (p : Cell h w) : IsRectangle {p} := by
  refine ⟨p.1, p.1, p.2, p.2, le_rfl, le_rfl, ?_⟩
  ext q
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Prod.ext_iff]; omega

private theorem pairRect (e : Step (xy p) (xy q)) : IsRectangle {p, q} := by
  refine ⟨min p.1 q.1, max p.1 q.1, min p.2 q.2, max p.2 q.2,
    min_le_max, min_le_max, ?_⟩
  ext a
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff, Set.mem_ofPred_eq,
    min_le_iff, le_max_iff]
  unfold Step xy at e
  omega

private def liftColor (b : Cell h w → Bool) (z : Pt) := ∃ p, xy p = z ∧ b p = true

private theorem gate_of_two (hw : ∀ p, b p = false → ¬ IsRectangle (area b p))
    (hc : (area b p).ncard = 2) : Gate (liftColor b) (xy p) := by
  obtain ⟨x, y, hd, he⟩ := Set.ncard_eq_two.mp hc
  have hp : p ∈ area b p := inArea.mpr .rfl
  have hex : ∃ q, q ≠ p ∧ area b p = {p, q} := by
    rw [he] at hp
    rcases Set.mem_insert_iff.mp hp with rfl | hy
    · exact ⟨y, hd.symm, he⟩
    · obtain rfl := Set.mem_singleton_iff.mp hy
      exact ⟨x, hd, he.trans (Set.pair_comm _ _)⟩
  obtain ⟨q, hne, ha⟩ := hex
  have edge : (areaGraph b).Adj p q := by
    have hq : q ∈ area b p := by simp [ha]
    obtain ⟨z, hz⟩ := (inArea.mp hq).nonempty_neighborSet_left hne.symm
    have ez : (areaGraph b).Adj p z := hz
    have hz' := inArea.mpr ez.reachable
    rw [ha] at hz'
    rcases Set.mem_insert_iff.mp hz' with h | h
    · exact (ez.ne h.symm).elim
    · rwa [Set.mem_singleton_iff.mp h] at ez
  obtain ⟨hs, hb⟩ := sameEdge.mp edge
  have hblack : b p = true := by
    cases hh : b p with
    | true => rfl
    | false => exact (hw p hh (ha.symm ▸ pairRect hs)).elim
  refine ⟨⟨p, rfl, hblack⟩, ⟨xy q, hs, q, rfl, hb.symm.trans hblack⟩, ?_⟩
  rintro _ hu ⟨u, rfl, bu⟩ _ hv ⟨v, rfl, bv⟩
  have eu := (sameEdge (b := b) (p := p) (q := u)).mpr ⟨hu, hblack.trans bu.symm⟩
  have ev := (sameEdge (b := b) (p := u) (q := v)).mpr ⟨hv, bu.trans bv.symm⟩
  have huu := inArea.mpr eu.reachable
  have hvv := inArea.mpr (eu.reachable.trans ev.reachable)
  simp only [ha, Set.mem_insert_iff, Set.mem_singleton_iff] at huu hvv
  grind

private theorem alone_of_one (hw : ∀ p, b p = false → ¬ IsRectangle (area b p))
    (hc : (area b p).ncard = 1) : Alone (liftColor b) (xy p) := by
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hc
  have hp : p ∈ area b p := inArea.mpr .rfl
  rw [hx, Set.mem_singleton_iff] at hp
  subst x
  have hb : b p = true := by
    cases hh : b p with
    | true => rfl
    | false => exact (hw p hh (hx.symm ▸ singleRect p)).elim
  refine ⟨⟨p, rfl, hb⟩, ?_⟩
  rintro _ hu ⟨u, rfl, bu⟩
  have eu := (sameEdge (b := b) (p := p) (q := u)).mpr ⟨hu, hb.trans bu.symm⟩
  have huu := inArea.mpr eu.reachable
  rw [hx, Set.mem_singleton_iff] at huu
  exact eu.ne huu.symm

private theorem shortArea {B : Pt → Prop} (hb : ∀ p, b p = true ↔ B (xy p))
    (ht : Thin B) (hp : b p = true) :
    area b p = {p} ∨ ∃ q, Step (xy p) (xy q) ∧ b q = true ∧ area b p = {p, q} := by
  by_cases hn : ∃ q, (areaGraph b).Adj p q
  · obtain ⟨q, e⟩ := hn
    obtain ⟨s, eq⟩ := sameEdge.mp e
    have hq := eq.symm.trans hp
    have only {a c u : Cell h w} (ha : b a = true) (ec : (areaGraph b).Adj a c)
        (eu : (areaGraph b).Adj a u) : u = c := by
      have h1 := sameEdge.mp ec
      have h2 := sameEdge.mp eu
      have he := ht _ ((hb a).mp ha) _ h2.1 ((hb u).mp (h2.2.symm.trans ha)) _ h1.1
        ((hb c).mp (h1.2.symm.trans ha))
      simpa only [xy, Prod.mk.injEq, ← Fin.ext_iff, ← Prod.ext_iff] using he
    right
    refine ⟨q, s, hq, ?_⟩
    ext r
    rw [inArea, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hr => ?_, ?_⟩
    · rw [reachable_iff_reflTransGen] at hr
      induction hr with
      | refl => exact .inl rfl
      | tail _ f ih =>
        rcases ih with rfl | rfl
        · exact .inr (only hp e f)
        · exact .inl (only hq e.symm f)
    · rintro (rfl | rfl)
      · exact .rfl
      · exact e.reachable
  · left
    ext q
    rw [Set.mem_singleton_iff, inArea]
    refine ⟨fun he => ?_, by rintro rfl; exact .rfl⟩
    by_contra hq
    exact hn (he.nonempty_neighborSet_left (Ne.symm hq))

end Components

private theorem noWhiteBox {h w : ℕ} {b : Cell h w → Bool} {B : Pt → Prop}
    (hb : ∀ p, b p = true ↔ B (xy p)) (ht : Thin B)
    (hm : ∀ p, B p → 0 < p.1 ∧ p.1 + 1 < h ∧ 0 < p.2 ∧ p.2 + 1 < w)
    (hex : ∃ p, B p)
    (hf : ∀ x y u v, 0 < x → 0 < y → x ≤ u → y ≤ v → u ≤ x + 1 → v ≤ y + 1 →
      ¬Framed B x y u v) (p : Cell h w) (hp : b p = false) : ¬IsRectangle (area b p) := by
  rintro ⟨x, u, y, v, hx, hy, ha⟩
  have edge {a c : Cell h w} (hi : x ≤ a.1 ∧ a.1 ≤ u ∧ y ≤ a.2 ∧ a.2 ≤ v)
      (ho : ¬ (x ≤ c.1 ∧ c.1 ≤ u ∧ y ≤ c.2 ∧ c.2 ≤ v)) (hs : Step (xy a) (xy c)) :
      B (xy c) := by
    have hai : a ∈ area b p := by rw [ha]; exact hi
    apply (hb c).mp
    cases hc : b c with
    | true => rfl
    | false =>
      have he := (sameEdge (b := b) (p := a) (q := c)).mpr
        ⟨hs, (sameColor hai).symm.trans (hp.trans hc.symm)⟩
      have hc' := inArea.mpr ((inArea.mp hai).trans he.reachable)
      rw [ha] at hc'
      exact (ho hc').elim
  have left (j : ℕ) (hj : y ≤ j) (hj' : j ≤ v) (hl : 0 < x.val) : B (x.val - 1, j) :=
    edge (a := (x, ⟨j, by omega⟩)) (c := (⟨x.val - 1, by omega⟩, ⟨j, by omega⟩))
      (by simp only [Fin.le_def]; omega) (by simp only [Fin.le_def]; omega)
      (by unfold Step xy; dsimp; omega)
  have right (j : ℕ) (hj : y ≤ j) (hj' : j ≤ v) (hr : u.val + 1 < h) : B (u.val + 1, j) :=
    edge (a := (u, ⟨j, by omega⟩)) (c := (⟨u.val + 1, hr⟩, ⟨j, by omega⟩))
      (by simp only [Fin.le_def]; omega) (by simp only [Fin.le_def]; omega)
      (by unfold Step xy; dsimp; omega)
  have down (i : ℕ) (hi : x ≤ i) (hi' : i ≤ u) (hd : 0 < y.val) : B (i, y.val - 1) :=
    edge (a := (⟨i, by omega⟩, y)) (c := (⟨i, by omega⟩, ⟨y.val - 1, by omega⟩))
      (by simp only [Fin.le_def]; omega) (by simp only [Fin.le_def]; omega)
      (by unfold Step xy; dsimp; omega)
  have up (i : ℕ) (hi : x ≤ i) (hi' : i ≤ u) (hu : v.val + 1 < w) : B (i, v.val + 1) :=
    edge (a := (⟨i, by omega⟩, v)) (c := (⟨i, by omega⟩, ⟨v.val + 1, hu⟩))
      (by simp only [Fin.le_def]; omega) (by simp only [Fin.le_def]; omega)
      (by unfold Step xy; dsimp; omega)
  have full : 0 < x.val ∨ u.val + 1 < h ∨ 0 < y.val ∨ v.val + 1 < w := by
    by_contra! h0
    obtain ⟨⟨i, j⟩, hij⟩ := hex
    obtain ⟨_, hi, _, hj⟩ := hm _ hij
    let q : Cell h w := (⟨i, by dsimp at hi; omega⟩, ⟨j, by dsimp at hj; omega⟩)
    have hq : q ∈ area b p := by rw [ha]; simp only [Set.mem_ofPred_eq, q]; omega
    exact Bool.false_ne_true (hp.symm.trans ((sameColor hq).trans ((hb q).mpr hij)))
  have hpos : 0 < x.val ∧ 0 < y.val := by
    have a : 0 < x.val → 0 < y.val := fun h => (hm _ (left y le_rfl (by omega) h)).2.2.1
    have d : 0 < y.val → 0 < x.val := fun h => (hm _ (down x le_rfl (by omega) h)).1
    rcases full with h | h | h | h
    · exact ⟨h, a h⟩
    · have g := (hm _ (right y le_rfl (by omega) h)).2.2.1; exact ⟨d g, g⟩
    · exact ⟨d h, h⟩
    · have g := (hm _ (up x le_rfl (by omega) h)).1; exact ⟨g, a g⟩
  have hr := (hm _ (down u (by omega) le_rfl hpos.2)).2.1
  have hu := (hm _ (left v (by omega) le_rfl hpos.1)).2.2.2
  refine hf x y u v hpos.1 hpos.2 (by omega) (by omega) ?_ ?_
    ⟨fun a l r => ⟨down a l r hpos.2, up a l r hu⟩,
      fun a l r => ⟨left a l r hpos.1, right a l r hr⟩⟩
  · by_contra! h
    have e := ht _ (down (x.val + 1) (by omega) (by omega) hpos.2) _ (by simp [Step])
      (down x le_rfl (by omega) hpos.2) _ (by simp [Step])
      (down (x.val + 2) (by omega) (by omega) hpos.2)
    · simpa using (congrArg Prod.fst e)
  · by_contra! h
    have e := ht _ (left (y.val + 1) (by omega) (by omega) hpos.1) _ (by simp [Step])
      (left y le_rfl (by omega) hpos.1) _ (by simp [Step])
      (left (y.val + 2) (by omega) (by omega) hpos.1)
    · simpa using (congrArg Prod.snd e)

/-! ### The lattice and the six choices of a tile -/

private def loc (m i j : ℕ) (p : Pt) : Pt :=
  (41 + 37 * m + 4 * i + 5 * j + p.1, 41 + 5 * (m - i) + 4 * j + p.2)

private def tag (p : Pt) := (5 * p.1 + 4 * p.2) % 41

private theorem tag_loc {m i : ℕ} (hi : i < m) (j : ℕ) (p : Pt) :
    tag (loc m i j p) = tag p := by
  simp only [tag, loc]
  omega

private theorem loc_step (m i j : ℕ) (p q : Pt) : Step (loc m i j p) (loc m i j q) ↔ Step p q := by
  simp only [Step, loc]; omega

private def mask : List Pt :=
  [(3, 3), (4, 1), (5, 4), (2, 5), (1, 2), (3, 0), (6, 3), (3, 6), (0, 3),
   (3, 2), (4, 3), (3, 4), (2, 3), (4, 2), (4, 4), (2, 4), (2, 2),
   (5, 1), (5, 5), (1, 5), (1, 1), (1, 3), (5, 3)]

private theorem mask_bound : ∀ p ∈ mask, p.1 ≤ 6 ∧ p.2 ≤ 6 := by decide +kernel

set_option maxHeartbeats 2000000 in
-- Check the only possible neighbors across tiles among all pairs of offsets.
private theorem tags : ∀ p ∈ mask, ∀ q ∈ mask,
    (tag p = tag q → p = q) ∧
    ((tag p + 5) % 41 = tag q → q = (p.1 + 1, p.2) ∨ p = (5, 5) ∧ q = (1, 1)) ∧
    ((tag p + 4) % 41 = tag q → q = (p.1, p.2 + 1) ∨ p = (1, 5) ∧ q = (5, 1)) := by
  decide +kernel

private theorem loc_unique {m i j k l : ℕ} {p q : Pt} (hi : i < m) (hk : k < m)
    (hp : p ∈ mask) (hq : q ∈ mask) (e : loc m i j p = loc m k l q) :
    i = k ∧ j = l ∧ p = q := by
  have eq := (tags _ hp _ hq).1 (by rw [← tag_loc hi j, e, tag_loc hk])
  subst q
  simp only [loc, Prod.mk.injEq] at e
  exact ⟨by omega, by omega, rfl⟩

-- 0 is ordinary, 1 and 2 allow a positive and negative tap respectively.
-- 3 and 4 are the single pins just outside the first and last columns.
private abbrev Tile := Fin 5
private abbrev Mode := Fin 8

private def pins (t : Tile) : List Pt :=
  if t = 3 then [(5, 5)] else if t = 4 then [(1, 1)] else
    [(3, 0), (3, 6)] ++ (if t = 1 then [] else [(0, 3)]) ++ (if t = 2 then [] else [(6, 3)])

private def bases (t : Tile) : List Pt :=
  if t < 3 then [(3, 3), (4, 1), (5, 4), (2, 5), (1, 2)] else []

-- The center chooses north, east, south, west, a positive tap, or a negative tap.
-- The last two modes belong to the boundary pins.
private def extra (k : Mode) : List Pt :=
  match k.val with
  | 0 => [(3, 2), (5, 1), (4, 4), (2, 4), (1, 1)]
  | 1 => [(4, 3), (5, 1), (5, 5), (2, 4), (2, 2)]
  | 2 => [(3, 4), (4, 2), (5, 5), (1, 5), (2, 2)]
  | 3 => [(2, 3), (4, 2), (4, 4), (1, 5), (1, 1)]
  | 4 => [(3, 2), (5, 1), (4, 4), (2, 4), (1, 3)]
  | 5 => [(3, 4), (4, 2), (5, 3), (1, 5), (2, 2)]
  | _ => []

private def ink (t : Tile) (k : Mode) := pins t ++ bases t ++ extra k

private abbrev Allowed (t : Tile) (k : Mode) :=
  t < 3 ∧ k < 4 ∨ t = 1 ∧ k = 4 ∨ t = 2 ∧ k = 5 ∨ t = 3 ∧ k = 6 ∨ t = 4 ∧ k = 7

private theorem shapes : ∀ t : Tile,
    (∀ p ∈ pins t, p ∈ mask ∧ p ∉ bases t) ∧ (∀ p ∈ bases t, p ∈ mask) := by decide +kernel

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 4000000 in
-- The kernel checks the neighbors of every painted square for each allowed mode.
private theorem pieces : ∀ (t : Tile) (k : Mode), Allowed t k →
    (∀ p ∈ ink t k, p ∈ mask ∧ ∀ q ∈ ink t k, Step p q → ∀ r ∈ ink t k, Step p r → q = r) ∧
    (∀ p ∈ pins t, ∀ q ∈ ink t k, ¬Step p q) ∧
    (∀ p ∈ bases t, ∃ q ∈ ink t k, Step p q) ∧
    ((3, 2) ∈ ink t k → (3, 4) ∉ ink t k) ∧
    ((4, 4) ∈ ink t k → (5, 3) ∉ ink t k) ∧
    ((1, 3) ∈ ink t k → (2, 2) ∉ ink t k) := by decide +kernel

private structure Layout (m n : ℕ) (T : ℕ → ℕ → Tile) (K : ℕ → ℕ → Mode) : Prop where
  ok : ∀ i j, i < m → j < n → Allowed (T i j) (K i j)
  east : ∀ i j, i < m → j + 1 < n → (5, 5) ∈ ink (T i j) (K i j) →
    (1, 1) ∉ ink (T i (j + 1)) (K i (j + 1))
  north : ∀ i j, i + 1 < m → j < n → (5, 1) ∈ ink (T i j) (K i j) →
    (1, 5) ∉ ink (T (i + 1) j) (K (i + 1) j)

section Lattice

variable {m n : ℕ} {T : ℕ → ℕ → Tile} {K : ℕ → ℕ → Mode}

private def Black (m n : ℕ) (T : ℕ → ℕ → Tile) (K : ℕ → ℕ → Mode) (z : Pt) :=
  ∃ i j, i < m ∧ j < n ∧ ∃ p ∈ ink (T i j) (K i j), loc m i j p = z

set_option maxHeartbeats 1800000 in
-- The four directions require solving the lattice equations with congruences modulo 41.
private theorem Layout.neighbor (h : Layout m n T K) {i j a b : ℕ} {p q : Pt}
    (hi : i < m) (hj : j < n) (ha : a < m) (hb : b < n)
    (hp : p ∈ ink (T i j) (K i j)) (hq : q ∈ ink (T a b) (K a b))
    (hs : Step (loc m i j p) (loc m a b q)) : i = a ∧ j = b := by
  have hp' := ((pieces _ _ (h.ok i j hi hj)).1 _ hp).1
  have hq' := ((pieces _ _ (h.ok a b ha hb)).1 _ hq).1
  have fwd {i j a b : ℕ} {p q : Pt} (hi : i < m) (hj : j < n) (ha : a < m) (hb : b < n)
      (hp : p ∈ ink (T i j) (K i j)) (hq : q ∈ ink (T a b) (K a b))
      (hp' : p ∈ mask) (hq' : q ∈ mask)
      (he : (loc m i j p).1 + 1 = (loc m a b q).1 ∧ (loc m i j p).2 = (loc m a b q).2 ∨
        (loc m i j p).2 + 1 = (loc m a b q).2 ∧ (loc m i j p).1 = (loc m a b q).1) :
      i = a ∧ j = b := by
    have ht := tag_loc hi j p
    have hu := tag_loc ha b q
    simp only [loc, tag] at ht hu he
    rcases he with he | he
    · rcases (tags _ hp' _ hq').2.1 (by unfold tag; omega) with rfl | ⟨rfl, rfl⟩
      · dsimp at he; omega
      · dsimp at he
        obtain rfl : i = a := by omega
        obtain rfl : b = j + 1 := by omega
        exact (h.east i j hi hb hp hq).elim
    · rcases (tags _ hp' _ hq').2.2 (by unfold tag; omega) with rfl | ⟨rfl, rfl⟩
      · dsimp at he; omega
      · dsimp at he
        obtain rfl : i = a + 1 := by omega
        obtain rfl : j = b := by omega
        exact (h.north a j hi hj hq hp).elim
  rcases hs with ⟨e | e, d⟩ | ⟨e | e, d⟩
  · exact fwd hi hj ha hb hp hq hp' hq' (.inl ⟨e, d⟩)
  · obtain ⟨rfl, rfl⟩ := fwd ha hb hi hj hq hp hq' hp' (.inl ⟨e, d.symm⟩); exact ⟨rfl, rfl⟩
  · exact fwd hi hj ha hb hp hq hp' hq' (.inr ⟨e, d⟩)
  · obtain ⟨rfl, rfl⟩ := fwd ha hb hi hj hq hp hq' hp' (.inr ⟨e, d.symm⟩); exact ⟨rfl, rfl⟩

private theorem Layout.thin (h : Layout m n T K) : Thin (Black m n T K) := by
  rintro _ ⟨i, j, hi, hj, p, hp, rfl⟩ _ s ⟨a, b, ha, hb, q, hq, rfl⟩ _ t ⟨c, d, hc, hd, r, hr, rfl⟩
  obtain ⟨rfl, rfl⟩ := h.neighbor hi hj ha hb hp hq s
  obtain ⟨rfl, rfl⟩ := h.neighbor hi hj hc hd hp hr t
  exact congrArg (loc m i j) (((pieces _ _ (h.ok i j hi hj)).1 _ hp).2 _ hq
    ((loc_step _ _ _ _ _).mp s) _ hr ((loc_step _ _ _ _ _).mp t))

-- The offset residue of each boundary cell must occur in the mask. For a short box
-- the eight endpoints of the sides leave only three possible lower-left residues.
private def seen (r : ℕ) := r % 41 ∈ mask.map tag

private instance instDecidableSeen (r : ℕ) : Decidable (seen r) := by unfold seen; infer_instance

set_option maxHeartbeats 2000000 in
-- Check all four box dimensions at every residue.
private theorem boundaryTable : ∀ (r : Fin 41) (a b : Fin 2),
    seen (r.val + 37) → seen (r.val + 4 * (b.val + 1)) →
    seen (r.val + 36) → seen (r.val + 5 * (a.val + 1)) →
    seen (r.val + 5 * a.val + 37) → seen (r.val + 5 * a.val + 4 * (b.val + 1)) →
    seen (r.val + 4 * b.val + 36) → seen (r.val + 4 * b.val + 5 * (a.val + 1)) →
    (r.val = 27 ∧ b.val = 0) ∨ (r.val = 32 ∧ a.val = 0 ∧ b.val = 0) ∨ r.val = 22 := by
  decide +kernel

set_option maxHeartbeats 600000 in
-- Recover the two incompatible offsets in each of the three residue cases.
private theorem Layout.noFrame (h : Layout m n T K) (x y u v : ℕ)
    (hx : 0 < x) (hy : 0 < y) (hxu : x ≤ u) (hyv : y ≤ v)
    (hu : u ≤ x + 1) (hv : v ≤ y + 1) : ¬Framed (Black m n T K) x y u v := by
  intro hf
  have mem {z : Pt} (hz : Black m n T K z) (r : ℕ) (he : tag z = r % 41) : seen r := by
    obtain ⟨i, j, hi, hj, p, hp, rfl⟩ := hz
    exact List.mem_map.mpr ⟨p, ((pieces _ _ (h.ok i j hi hj)).1 _ hp).1,
      (tag_loc hi j p).symm.trans he⟩
  have force {z : Pt} (hz : Black m n T K z) (q : Pt) (hq : q ∈ mask) (he : tag z = tag q) :
      ∃ i j, i < m ∧ j < n ∧ q ∈ ink (T i j) (K i j) ∧ loc m i j q = z := by
    obtain ⟨i, j, hi, hj, p, hp, rfl⟩ := hz
    have hp' := ((pieces _ _ (h.ok i j hi hj)).1 _ hp).1
    obtain rfl := (tags _ hp' _ hq).1 ((tag_loc hi j p).symm.trans he)
    exact ⟨i, j, hi, hj, hp, rfl⟩
  obtain ⟨d, t⟩ := hf.1 x le_rfl hxu
  obtain ⟨l, r⟩ := hf.2 y le_rfl hyv
  obtain ⟨d', t'⟩ := hf.1 u hxu le_rfl
  obtain ⟨l', r'⟩ := hf.2 v hyv le_rfl
  have cases := boundaryTable ⟨tag (x, y), Nat.mod_lt _ (by decide)⟩
    ⟨u - x, by omega⟩ ⟨v - y, by omega⟩ (mem d _ (by simp only [tag]; omega))
    (mem t _ (by simp only [tag]; omega)) (mem l _ (by simp only [tag]; omega))
    (mem r _ (by simp only [tag]; omega)) (mem d' _ (by simp only [tag]; omega))
    (mem t' _ (by simp only [tag]; omega)) (mem l' _ (by simp only [tag]; omega))
    (mem r' _ (by simp only [tag]; omega))
  simp only [tag] at cases
  rcases cases with ⟨e, eb⟩ | ⟨e, ea, eb⟩ | e
  · obtain ⟨i, j, hi, hj, h1, hloc⟩ := force d (3, 2) (by decide) (by simp only [tag]; omega)
    obtain ⟨a, b, ha, _, h2, hloc'⟩ := force t (3, 4) (by decide) (by simp only [tag]; omega)
    clear e
    simp only [loc, Prod.mk.injEq] at hloc hloc'
    obtain rfl : i = a := by omega
    obtain rfl : j = b := by omega
    exact (pieces _ _ (h.ok i j hi hj)).2.2.2.1 h1 h2
  · obtain ⟨i, j, hi, hj, h1, hloc⟩ := force t (4, 4) (by decide) (by simp only [tag]; omega)
    obtain ⟨a, b, ha, _, h2, hloc'⟩ := force r (5, 3) (by decide) (by simp only [tag]; omega)
    clear e
    simp only [loc, Prod.mk.injEq] at hloc hloc'
    obtain rfl : i = a := by omega
    obtain rfl : j = b := by omega
    exact (pieces _ _ (h.ok i j hi hj)).2.2.2.2.1 h1 h2
  · obtain ⟨i, j, hi, hj, h1, hloc⟩ := force l (1, 3) (by decide) (by simp only [tag]; omega)
    obtain ⟨a, b, ha, _, h2, hloc'⟩ := force d (2, 2) (by decide) (by simp only [tag]; omega)
    clear e
    simp only [loc, Prod.mk.injEq] at hloc hloc'
    obtain rfl : i = a := by omega
    obtain rfl : j = b := by omega
    exact (pieces _ _ (h.ok i j hi hj)).2.2.2.2.2 h1 h2

end Lattice

private def Printed (m n : ℕ) (T : ℕ → ℕ → Tile) (B : Pt → Prop) :=
  ∀ i j, i < m → j < n → (∀ p ∈ pins (T i j), Alone B (loc m i j p)) ∧
    (∀ p ∈ bases (T i j), Gate B (loc m i j p))

private def cover (m n : ℕ) (T : ℕ → ℕ → Tile) (f : Tile → List Pt) :=
  (List.range m).flatMap fun i => (List.range n).flatMap fun j =>
    (f (T i j)).map (loc m i j)

private def side (m n : ℕ) := 100 + 41 * m + 5 * n

private def mark (m n : ℕ) (T : ℕ → ℕ → Tile) (p : Pt) : ℕ :=
  if p ∈ cover m n T pins then 1 else if p ∈ cover m n T bases then 2 else 0

private def board (m n : ℕ) (T : ℕ → ℕ → Tile) : ChocoBananaInstance :=
  (List.range (side m n)).map fun x => (List.range (side m n)).map fun y => mark m n T (x, y)

section Board

variable {m n : ℕ} {T : ℕ → ℕ → Tile} {K : ℕ → ℕ → Mode}

private theorem mem_cover {f : Tile → List Pt} {z : Pt} : z ∈ cover m n T f ↔
    ∃ i j, i < m ∧ j < n ∧ ∃ p ∈ f (T i j), loc m i j p = z := by
  simp only [cover, List.mem_flatMap, List.mem_map, List.mem_range]
  grind

private theorem board_size (m n : ℕ) (T : ℕ → ℕ → Tile) :
    rows (board m n T) = side m n ∧ cols (board m n T) = side m n ∧ WellFormed (board m n T) := by
  have hp : 0 < side m n := by unfold side; omega
  have h : (List.range (side m n)) ≠ [] := by simp; omega
  have hr : rows (board m n T) = side m n := by simp [rows, board]
  have hc : cols (board m n T) = side m n := by
    unfold cols board
    cases he : List.range (side m n) with
    | nil => contradiction
    | cons x l =>
      have hl := congrArg List.length he
      simp only [List.length_range, List.length_cons] at hl
      simp [hl]
  refine ⟨hr, hc, by rw [hr]; exact hp, by rw [hc]; exact hp, ?_⟩
  intro row hrow
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrow
  simp [hc]

private theorem board_clue (p : Cell (rows (board m n T)) (cols (board m n T))) :
    clue (board m n T) p = mark m n T (xy p) := by
  obtain ⟨hr, hc, _⟩ := board_size m n T
  have hx : p.1.val < side m n := lt_of_lt_of_eq p.1.isLt hr
  have hy : p.2.val < side m n := lt_of_lt_of_eq p.2.isLt hc
  simp [clue, board, List.getD_eq_getElem?_getD, hx, hy, xy]

private theorem loc_bounds {i j : ℕ} {p : Pt} (hi : i < m) (hj : j < n) (hp : p ∈ mask) :
    0 < (loc m i j p).1 ∧ (loc m i j p).1 + 1 < side m n ∧
    0 < (loc m i j p).2 ∧ (loc m i j p).2 + 1 < side m n := by
  have := mask_bound _ hp
  simp only [side, loc]; omega

private theorem extract (h : ChocoBananaFeasible (board m n T)) : ∃ B, Printed m n T B := by
  obtain ⟨b, _, hw, hc⟩ := h
  refine ⟨liftColor b, ?_⟩
  have point {i j : ℕ} {p : Pt} (hi : i < m) (hj : j < n) (hp : p ∈ mask) :
      ∃ z : Cell (rows (board m n T)) (cols (board m n T)), xy z = loc m i j p := by
    obtain ⟨hr, hs, _⟩ := board_size m n T
    have := loc_bounds hi hj hp
    exact ⟨(⟨_, hr.symm ▸ Nat.lt_of_succ_lt this.2.1⟩,
      ⟨_, hs.symm ▸ Nat.lt_of_succ_lt this.2.2.2⟩), rfl⟩
  intro i j hi hj
  constructor
  · intro p hp
    obtain ⟨z, hz⟩ := point hi hj (((shapes _).1 _ hp).1)
    rw [← hz]
    apply alone_of_one hw
    have e : clue (board m n T) z = 1 := by
      rw [board_clue, hz, mark, ite_eq_left (mem_cover.mpr ⟨i, j, hi, hj, p, hp, rfl⟩)]
    exact (hc z (by omega)).trans e
  · intro p hp
    obtain ⟨z, hz⟩ := point hi hj ((shapes _).2 _ hp)
    rw [← hz]
    apply gate_of_two hw
    have hn : loc m i j p ∉ cover m n T pins := by
      intro h
      obtain ⟨a, c, ha, _, q, hq, he⟩ := mem_cover.mp h
      have hq' := (shapes _).1 _ hq
      obtain ⟨rfl, rfl, rfl⟩ := loc_unique ha hi hq'.1 ((shapes _).2 _ hp) he
      exact hq'.2 hp
    have e : clue (board m n T) z = 2 := by
      rw [board_clue, hz, mark, ite_eq_right hn,
        ite_eq_left (mem_cover.mpr ⟨i, j, hi, hj, p, hp, rfl⟩)]
    exact (hc z (by omega)).trans e

private theorem Layout.feasible (h : Layout m n T K) (hex : ∃ p, Black m n T K p) :
    ChocoBananaFeasible (board m n T) := by
  classical
  let B := Black m n T K
  let b := fun p : Cell (rows (board m n T)) (cols (board m n T)) => decide (B (xy p))
  have hb : ∀ p, b p = true ↔ B (xy p) := fun _ => decide_eq_true_iff
  obtain ⟨hr, hs, _⟩ := board_size m n T
  have hm : ∀ p, B p → 0 < p.1 ∧ p.1 + 1 < rows (board m n T) ∧
      0 < p.2 ∧ p.2 + 1 < cols (board m n T) := by
    rintro _ ⟨i, j, hi, hj, p, hp, rfl⟩
    rw [hr, hs]
    exact loc_bounds hi hj (((pieces _ _ (h.ok i j hi hj)).1 _ hp).1)
  refine ⟨b, ?_, noWhiteBox hb h.thin hm hex h.noFrame, ?_⟩
  · intro p hp
    rcases shortArea hb h.thin hp with he | ⟨q, e, _, he⟩
    · rw [he]; exact singleRect p
    · rw [he]; exact pairRect e
  · intro z
    rw [board_clue, mark]
    split
    · next hz =>
      intro _
      obtain ⟨i, j, hi, hj, p, hp, he⟩ := mem_cover.mp hz
      have hi' : p ∈ ink (T i j) (K i j) := by simp [ink, hp]
      have bz := (hb z).mpr ⟨i, j, hi, hj, p, hi', he⟩
      rcases shortArea hb h.thin bz with ha | ⟨y, e, by', _⟩
      · simp [ha]
      obtain ⟨a, c, ha, hc, q, hq, eq⟩ := (hb y).mp by'
      rw [← he, ← eq] at e
      obtain ⟨rfl, rfl⟩ := h.neighbor hi hj ha hc hi' hq e
      exact ((pieces _ _ (h.ok i j hi hj)).2.1 _ hp _ hq ((loc_step _ _ _ _ _).mp e)).elim
    · split
      · next hz =>
        intro _
        obtain ⟨i, j, hi, hj, p, hp, he⟩ := mem_cover.mp hz
        have hi' : p ∈ ink (T i j) (K i j) := by simp [ink, hp]
        have bz := (hb z).mpr ⟨i, j, hi, hj, p, hi', he⟩
        rcases shortArea hb h.thin bz with ha | ⟨y, e, _, ha⟩
        · obtain ⟨q, hq, hstep⟩ := (pieces _ _ (h.ok i j hi hj)).2.2.1 _ hp
          have bq : B (loc m i j q) := ⟨i, j, hi, hj, q, hq, rfl⟩
          have H := hm _ bq
          let y : Cell (rows (board m n T)) (cols (board m n T)) :=
            (⟨(loc m i j q).1, by omega⟩, ⟨(loc m i j q).2, by omega⟩)
          have hy := (hb y).mpr bq
          have s : Step (xy z) (xy y) := he ▸ (loc_step m i j p q).mpr hstep
          have e := (sameEdge (p := z) (q := y) (b := b)).mpr ⟨s, bz.trans hy.symm⟩
          have hmem := inArea.mpr e.reachable
          rw [ha, Set.mem_singleton_iff] at hmem
          exact (e.ne hmem.symm).elim
        · exact Set.ncard_eq_two.mpr ⟨z, y, fun h => e.ne (congrArg xy h), ha⟩
      · simp

end Board

/-! ### Reading a tile from an arbitrary solution -/

private theorem Gate.block {B : Pt → Prop} {p q r : Pt} (h : Gate B p) (e : Step p q)
    (d : Step q r) (hne : r ≠ p) (hq : B q) : ¬B r := fun hr => hne (h.2.2 q e hq r d hr)

private theorem Gate.options {B : Pt → Prop} {m i j x y : ℕ}
    (h : Gate B (loc m i j (x + 1, y + 1))) :
    B (loc m i j (x, y + 1)) ∨ B (loc m i j (x + 2, y + 1)) ∨
    B (loc m i j (x + 1, y)) ∨ B (loc m i j (x + 1, y + 2)) := by
  obtain ⟨q, hq, hB⟩ := h.2.1
  have eq : q = loc m i j (x, y + 1) ∨ q = loc m i j (x + 2, y + 1) ∨
      q = loc m i j (x + 1, y) ∨ q = loc m i j (x + 1, y + 2) := by
    simp only [Prod.ext_iff, loc, Step] at hq ⊢; omega
  rcases eq with rfl | rfl | rfl | rfl <;> tauto

private structure Signals (F : Pt → Prop) (t : Tile) : Prop where
  vertical : F (5, 1) ∨ F (1, 5)
  positive : t ≠ 2 → ¬ F (5, 5) → F (1, 1) ∨ F (0, 2) ∨ t = 1 ∧ F (5, 1)
  negative : t ≠ 1 → ¬ F (1, 1) → F (5, 5) ∨ F (6, 4) ∨ t = 2 ∧ F (1, 5)

private theorem readTile {m i j : ℕ} {B : Pt → Prop} {t : Tile} (ht : t < 3)
    (hp : ∀ p ∈ pins t, Alone B (loc m i j p)) (hg : ∀ p ∈ bases t, Gate B (loc m i j p)) :
    Signals (fun p => B (loc m i j p)) t := by
  have rc : ∀ t : Tile, t < 3 → (3, 0) ∈ pins t ∧ (3, 6) ∈ pins t ∧
      (t ≠ 1 → (0, 3) ∈ pins t) ∧ (t ≠ 2 → (6, 3) ∈ pins t) := by decide +kernel
  obtain ⟨pn, ps, pw, pe⟩ := rc t ht
  have kill (p : Pt) (hp' : p ∈ pins t) (q : Pt) (s : Step p q) :=
    (hp p hp').2 _ ((loc_step m i j p q).mpr s)
  have hn := kill _ pn (3, 1) (by decide)
  have hn' := kill _ pn (4, 0) (by decide)
  have hs := kill _ ps (2, 6) (by decide)
  have hs' := kill _ ps (3, 5) (by decide)
  have hw (e : t ≠ 1) := kill _ (pw e) (1, 3) (by decide)
  have hw' (e : t ≠ 1) := kill _ (pw e) (0, 2) (by decide)
  have he (e : t ≠ 2) := kill _ (pe e) (5, 3) (by decide)
  have he' (e : t ≠ 2) := kill _ (pe e) (6, 4) (by decide)
  have c := hg (3, 3) (by simp [bases, ht])
  have n := (hg (4, 1) (by simp [bases, ht])).options (x := 3) (y := 0)
  have s := (hg (2, 5) (by simp [bases, ht])).options (x := 1) (y := 4)
  have w := (hg (1, 2) (by simp [bases, ht])).options (x := 0) (y := 1)
  have e := (hg (5, 4) (by simp [bases, ht])).options (x := 4) (y := 3)
  have ban (q r : Pt) (a : Step (3, 3) q) (b : Step q r) (d : r ≠ (3, 3)) :=
    c.block ((loc_step _ _ _ _ _).mpr a) ((loc_step _ _ _ _ _).mpr b) (by
      intro h; apply d; simpa only [loc, Prod.mk.injEq, Nat.add_left_cancel_iff,
        Prod.ext_iff] using h)
  have nw := ban (3, 2) (2, 2) (by decide) (by decide) (by decide)
  have ne := ban (3, 2) (4, 2) (by decide) (by decide) (by decide)
  have en := ban (4, 3) (4, 2) (by decide) (by decide) (by decide)
  have es := ban (4, 3) (4, 4) (by decide) (by decide) (by decide)
  have ee := ban (4, 3) (5, 3) (by decide) (by decide) (by decide)
  have se := ban (3, 4) (4, 4) (by decide) (by decide) (by decide)
  have sw := ban (3, 4) (2, 4) (by decide) (by decide) (by decide)
  have wn := ban (2, 3) (2, 2) (by decide) (by decide) (by decide)
  have ws := ban (2, 3) (2, 4) (by decide) (by decide) (by decide)
  have ww := ban (2, 3) (1, 3) (by decide) (by decide) (by decide)
  have center := c.options (x := 2) (y := 2)
  norm_num only [Nat.reduceAdd] at n s w e center
  constructor <;> grind only

/-! ### Passing signals between tiles -/

-- Rows below the cut read positive literals. Every row has a pin at each end.
private def kind (c n : ℕ) (H : ℕ → ℕ → Bool) (i j : ℕ) : Tile :=
  if j = 0 then 3 else if j < n + 1 then
    if H i (j - 1) then if i < c then 1 else 2 else 0
  else 4

private def Hit (m n c : ℕ) (H : ℕ → ℕ → Bool) :=
  ∃ v : ℕ → Bool, ∀ i < m, ∃ k < n, H i k = true ∧ v k = decide (i < c)

section Matrix

variable {m n c : ℕ} {H : ℕ → ℕ → Bool}

private theorem middle {i j : ℕ} (hj : j < n) :
    kind c n H i (j + 1) = if H i j then if i < c then 1 else 2 else 0 := by
  simp [kind, hj]

set_option maxHeartbeats 1200000 in
-- Propagation in both directions uses the coordinate equations at each port.
private theorem readRows (h : ChocoBananaFeasible (board m (n + 2) (kind c n H))) :
    Hit m n c H := by
  classical
  obtain ⟨B, hB⟩ := extract h
  let F := fun i j p => B (loc m i j p)
  have real (i j : ℕ) (hj : j < n) : kind c n H i (j + 1) < 3 := by
    rw [middle hj]; split_ifs <;> decide
  have sig (i j : ℕ) (hi : i < m) (hj : j < n) :
      Signals (F i (j + 1)) (kind c n H i (j + 1)) :=
    readTile (real i j hj) (hB i (j + 1) hi (by omega)).1 (hB i (j + 1) hi (by omega)).2
  have vertical (i j : ℕ) (hi : i + 1 < m) (hj : j < n)
      (e : F i (j + 1) (5, 1)) : ¬ F (i + 1) (j + 1) (1, 5) := by
    have g := (hB i (j + 1) (by omega) (by omega)).2 (4, 1) (by simp [bases, real i j hj])
    exact g.block ((loc_step _ _ _ _ _).mpr (by decide : Step (4, 1) (5, 1)))
      (r := loc m (i + 1) (j + 1) (1, 5)) (by simp only [Step, loc]; omega)
      (by intro eq; simp only [loc, Prod.mk.injEq] at eq; omega) e
  have forward (j : ℕ) (hj : j < n) (i a : ℕ) (hia : i < a) (ha : a < m)
      (e : F i (j + 1) (5, 1)) : ¬ F a (j + 1) (1, 5) := by
    induction a with
    | zero => omega
    | succ a ih =>
      apply vertical _ _ ha hj
      by_cases he : i = a
      · rwa [← he]
      exact (sig a j (by omega) hj).vertical.resolve_right (ih (by omega) (by omega))
  have left (i : ℕ) (hi : i < m) : Alone B (loc m i 0 (5, 5)) :=
    (hB i 0 hi (by omega)).1 _ (by simp [kind, pins])
  have right (i : ℕ) (hi : i < m) : Alone B (loc m i (n + 1) (1, 1)) :=
    (hB i (n + 1) hi (by omega)).1 _ (by simp [kind, pins])
  have goLeft (i j : ℕ) (hi : i < m) (hj : j < n)
      (hw : F i (j + 1) (1, 1) ∨ F i (j + 1) (0, 2)) : ¬ F i j (5, 5) := by
    have g := (hB i (j + 1) hi (by omega)).2 (1, 2) (by simp [bases, real i j hj])
    rcases hw with hw | hw
    · exact g.block ((loc_step _ _ _ _ _).mpr (by decide : Step (1, 2) (1, 1)))
        (r := loc m i j (5, 5)) (by simp only [Step, loc]; omega)
        (by intro eq; simp only [loc, Prod.mk.injEq] at eq; omega) hw
    · exact g.block ((loc_step _ _ _ _ _).mpr (by decide : Step (1, 2) (0, 2)))
        (r := loc m i j (5, 5)) (by simp only [Step, loc]; omega)
        (by intro eq; simp only [loc, Prod.mk.injEq] at eq; omega) hw
  have goRight (i j : ℕ) (hi : i < m) (hj : j < n)
      (he : F i (j + 1) (5, 5) ∨ F i (j + 1) (6, 4)) : ¬ F i (j + 2) (1, 1) := by
    have g := (hB i (j + 1) hi (by omega)).2 (5, 4) (by simp [bases, real i j hj])
    rcases he with he | he
    · exact g.block ((loc_step _ _ _ _ _).mpr (by decide : Step (5, 4) (5, 5)))
        (r := loc m i (j + 2) (1, 1)) (by simp only [Step, loc]; omega)
        (by intro eq; simp only [loc, Prod.mk.injEq] at eq; omega) he
    · exact g.block ((loc_step _ _ _ _ _).mpr (by decide : Step (5, 4) (6, 4)))
        (r := loc m i (j + 2) (1, 1)) (by simp only [Step, loc]; omega)
        (by intro eq; simp only [loc, Prod.mk.injEq] at eq; omega) he
  let V := fun j => ∃ i, i < c ∧ F i (j + 1) (5, 1)
  refine ⟨fun j => decide (V j), ?_⟩
  intro i hi
  by_cases hpos : i < c
  · suffices ∀ j ≤ n, F i j (5, 5) ∨ ∃ k < n, H i k = true ∧ V k by
      have hn := (right i hi).2 (loc m i n (5, 5)) (by simp only [Step, loc]; omega)
      obtain ⟨k, hk, hk', hv⟩ := (this n le_rfl).resolve_left hn
      exact ⟨k, hk, hk', by simp [hpos, hv]⟩
    intro j hj
    induction j with
    | zero => exact .inl (left i hi).1
    | succ j ih =>
      rcases ih (by omega) with he | hr
      · by_cases ho : F i (j + 1) (5, 5)
        · exact .inl ho
        have hd : j < n := hj
        have hs := (sig i j hi hd).positive
          (by rw [middle hd, ite_eq_left hpos]; split <;> decide) ho
        rcases hs with h | h | ⟨h, hv⟩
        · exact (goLeft i j hi hd (.inl h) he).elim
        · exact (goLeft i j hi hd (.inr h) he).elim
        · exact .inr ⟨j, hd, by rw [middle hd] at h; split_ifs at h <;> grind, i, hpos, hv⟩
      · exact .inr hr
  · have pass (d : ℕ) (hd : d ≤ n) :
        F i (n - d + 1) (1, 1) ∨ ∃ k < n, H i k = true ∧ ¬ V k := by
      induction d with
      | zero => exact .inl (right i hi).1
      | succ d ih =>
        let j := n - (d + 1)
        have hj : j < n := by unfold j; omega
        rcases ih (by omega) with hw | hr
        · rw [show n - d + 1 = j + 2 by unfold j; omega] at hw
          by_cases ho : F i (j + 1) (1, 1)
          · exact .inl ho
          have hs := (sig i j hi hj).negative
            (by rw [middle hj, ite_eq_right hpos]; split <;> decide) ho
          rcases hs with h | h | ⟨h, hv⟩
          · exact (goRight i j hi hj (.inl h) hw).elim
          · exact (goRight i j hi hj (.inr h) hw).elim
          · refine .inr ⟨j, hj, by rw [middle hj] at h; split_ifs at h <;> grind, ?_⟩
            rintro ⟨a, ha, he⟩
            exact forward j hj a i (by omega) hi he hv
        · exact .inr hr
    have hn := (left i hi).2 (loc m i (n - n + 1) (1, 1)) (by simp only [Step, loc]; omega)
    obtain ⟨k, hk, hk', hv⟩ := (pass n le_rfl).resolve_left hn
    exact ⟨k, hk, hk', by simp [hpos, hv]⟩

-- Before the chosen column the east gate points out, afterwards the west one does.
-- At the chosen column neither does. The vertical choice is constant in a column.
private def chooseMode (n : ℕ) (v : ℕ → Bool) (a j : ℕ) : Mode :=
  if j = 0 then 6 else if j < n + 1 then
    if j < a + 1 then if v (j - 1) then 1 else 2
    else if j = a + 1 then if v (j - 1) then 4 else 5
    else if v (j - 1) then 0 else 3
  else 7

private theorem tips : ∀ (t : Tile) (k : Mode), Allowed t k →
    ((5, 5) ∈ ink t k → k = 1 ∨ k = 2 ∨ k = 6) ∧
    ((1, 1) ∈ ink t k → k = 0 ∨ k = 3 ∨ k = 7) ∧
    ((5, 1) ∈ ink t k → k = 0 ∨ k = 1 ∨ k = 4) ∧
    ((1, 5) ∈ ink t k → k = 2 ∨ k = 3 ∨ k = 5) := by decide +kernel

private theorem choose_ok {i a : ℕ} {v : ℕ → Bool} (hh : H i a = true)
    (hv : v a = decide (i < c)) (j : ℕ) :
    Allowed (kind c n H i j) (chooseMode n v a j) := by
  by_cases e : j = a + 1
  · subst j
    simp only [kind, chooseMode, Nat.add_sub_cancel, Nat.lt_irrefl, hh, hv, decide_eq_true_eq]
    split_ifs <;> decide
  unfold kind chooseMode
  split_ifs <;> decide

private theorem paintRows (hm : 0 < m) (h : Hit m n c H) :
    ChocoBananaFeasible (board m (n + 2) (kind c n H)) := by
  classical
  obtain ⟨v, hv⟩ := h
  choose! a ha hH hV using hv
  let K := fun i => chooseMode n v (a i)
  have ok (i j : ℕ) (hi : i < m) : Allowed (kind c n H i j) (K i j) :=
    choose_ok (hH i hi) (hV i hi) j
  have good : Layout m (n + 2) (kind c n H) K := by
    refine ⟨fun i j hi _ => ok i j hi, ?_, ?_⟩
    · intro i j hi hj h1 h2
      have e := (tips _ _ (ok i j hi)).1 h1
      have w := (tips _ _ (ok i (j + 1) hi)).2.1 h2
      have hia := ha i hi
      have s : j < a i + 1 := by
        unfold K chooseMode at e
        split_ifs at e <;> first | omega | contradiction
      unfold K chooseMode at w
      split_ifs at w <;> first | omega | contradiction
    · intro i j hi hj h1 h2
      have e := (tips _ _ (ok i j (by omega))).2.2.1 h1
      have w := (tips _ _ (ok (i + 1) j hi)).2.2.2 h2
      unfold K chooseMode at e w
      cases he : v (j - 1) with
      | false =>
        simp only [he, Bool.false_eq_true, ↓reduceIte] at e
        split_ifs at e <;> revert e <;> decide
      | true =>
        simp only [he, ↓reduceIte] at w
        split_ifs at w <;> revert w <;> decide
  apply good.feasible
  exact ⟨_, 0, 0, hm, by omega, (5, 5), by simp [ink, kind, pins], rfl⟩

end Matrix

/-! ### From monotone clauses to a matrix -/

open Cslib.Logic.LegacyPL
open MonotoneThreeSat (MonotoneThreeSatInstance MonotoneThreeSatFeasible
  monotoneThreeSatDec)

private def bad (n : ℕ) (l : CNFClause) :=
  !decide (l.length = 3) || l.any (fun p => !decide (p.1 < n)) ||
    (l.any Prod.snd && l.any (fun p => !p.2))

private theorem valid (I : MonotoneThreeSatInstance) :
    I.2.any (bad I.1) = false ↔ MonotoneThreeSat.WellFormed I := by
  simp only [bad, List.any_eq_false, MonotoneThreeSat.WellFormed]
  grind [List.any_eq_true, List.any_eq_false]

private abbrev Data := List ℕ × CNF × CNF

private def group (φ : CNF) : Data :=
  (Cslib.CookLevin.varsOf φ, φ.filter (fun l => l.any Prod.snd),
    φ.filter (fun l => !l.any Prod.snd))

private def clauses (d : Data) := d.2.1 ++ d.2.2

-- Binary variable names need not be bounded by the input length. Use the position of
-- the first occurrence as the column, and leave the other occurrences' columns unused.
private def before (xs : List ℕ) (x j : ℕ) :=
  xs.zipIdx.any fun a => decide (a.1 = x) && decide (a.2 < j)

private def incident (d : Data) (i j : ℕ) :=
  (((clauses d).drop i).take 1).any fun l =>
    l.any fun p => before d.1 p.1 (j + 1) && !before d.1 p.1 j

private theorem before_iff {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) (j : ℕ) :
    before xs x j = true ↔ xs.idxOf x < j := by
  rw [← List.mem_take_iff_idxOf_lt hx, before, List.any_eq_true]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, i⟩, hi, rfl, hij⟩
    obtain ⟨_, hlt, he⟩ := List.mem_zipIdx hi
    simp only [Nat.zero_add, Nat.sub_zero] at hlt he
    exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by rw [List.getElem_take]; exact he.symm⟩
  · intro h
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
    rw [List.getElem_take] at he
    simp only [List.length_take] at hi
    refine ⟨(x, i), List.mem_iff_getElem.mpr ⟨i, by simp; omega, ?_⟩, rfl, by dsimp; omega⟩
    simp [he]

private theorem clause_mem {φ : CNF} {l : CNFClause} : l ∈ clauses (group φ) ↔ l ∈ φ := by
  simp only [clauses, group, List.mem_append, List.mem_filter, Bool.not_eq_true']
  cases l.any Prod.snd <;> simp

private theorem incident_iff {φ : CNF} {i : ℕ} (hi : i < (clauses (group φ)).length) (j : ℕ) :
    incident (group φ) i j = true ↔
      ∃ p ∈ (clauses (group φ))[i], (group φ).1.idxOf p.1 = j := by
  rw [incident, List.take_one_drop_eq_of_lt_length hi, List.any_cons, List.any_nil,
    Bool.or_false, List.any_eq_true]
  apply exists_congr
  intro p
  apply and_congr_right
  intro hp
  have h : p.1 ∈ (group φ).1 := Cslib.CookLevin.mem_varsOf (b := p.2) hp
    (clause_mem.mp (List.getElem_mem hi))
  rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, before_iff h, before_iff h]
  omega

private theorem polarity {I : MonotoneThreeSatInstance} (hw : MonotoneThreeSat.WellFormed I)
    {i : ℕ} (hi : i < (clauses (group I.2)).length) {p : ℕ × Bool}
    (hp : p ∈ (clauses (group I.2))[i]) : p.2 = decide (i < (group I.2).2.1.length) := by
  have hh := (hw _ (clause_mem.mp (List.getElem_mem hi))).2.2
  let L := (clauses (group I.2))[i]
  have hpos : L.any Prod.snd = true ↔ i < (group I.2).2.1.length := by
    unfold L
    unfold clauses at hi ⊢
    by_cases he : i < (group I.2).2.1.length
    · rw [List.getElem_append_left he]
      exact iff_of_true (List.mem_filter.mp (List.getElem_mem he)).2 he
    · rw [List.getElem_append_right (Nat.le_of_not_gt he)]
      have hh' := List.mem_filter.mp (List.getElem_mem (l := (group I.2).2.2)
        (n := i - (group I.2).2.1.length) (by rw [List.length_append] at hi; omega))
      exact iff_of_false (by simpa using hh'.2) he
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ← hpos, List.any_eq_true]
  exact ⟨fun h => ⟨p, hp, h⟩, fun ⟨q, hq, hq'⟩ => by
    rcases hh with h | h
    · exact h p hp
    · exact (Bool.false_ne_true ((h q hq).symm.trans hq')).elim⟩

private theorem hits_iff {I : MonotoneThreeSatInstance} (hw : MonotoneThreeSat.WellFormed I) :
    Hit (clauses (group I.2)).length (group I.2).1.length (group I.2).2.1.length
      (incident (group I.2)) ↔ MonotoneThreeSatFeasible I := by
  constructor
  · rintro ⟨v, hv⟩
    let f := fun x => v ((group I.2).1.idxOf x)
    refine ⟨(List.range I.1).map f, by simp, ?_⟩
    intro l hl
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (clause_mem.mpr hl)
    obtain ⟨j, _, he, hval⟩ := hv i hi
    obtain ⟨p, hp, rfl⟩ := (incident_iff hi j).mp he
    have hx := (hw _ hl).2.1 p hp
    refine ⟨p, hp, ?_⟩
    rw [CNFLiteral.satisfies_def,
      List.getD_eq_getElem _ _ (by simpa only [List.length_map, List.length_range] using hx),
      List.getElem_map, List.getElem_range]
    exact hval.trans (polarity hw hi hp).symm
  · rintro ⟨a, _, ha⟩
    refine ⟨fun j => a.getD ((group I.2).1.getD j 0) false, ?_⟩
    intro i hi
    obtain ⟨p, hp, he⟩ := ha _ (clause_mem.mp (List.getElem_mem hi))
    have hmem : p.1 ∈ (group I.2).1 := Cslib.CookLevin.mem_varsOf (b := p.2) hp
      (clause_mem.mp (List.getElem_mem hi))
    have hj := List.idxOf_lt_length_iff.mpr hmem
    refine ⟨_, hj, (incident_iff hi _).mpr ⟨p, hp, rfl⟩, ?_⟩
    dsimp only
    rw [List.getD_eq_getElem _ _ hj, List.getElem_idxOf]
    exact (CNFLiteral.satisfies_def.mp he).trans (polarity hw hi hp)

private def emit (d : Data) :=
  if (clauses d).length = 0 then board 1 3 (kind 1 1 (fun _ _ => true))
  else board (clauses d).length (d.1.length + 2) (kind d.2.1.length d.1.length (incident d))

private def reduce (I : MonotoneThreeSatInstance) : ChocoBananaInstance :=
  if I.2.any (bad I.1) then [] else emit (group I.2)

private theorem correct (I : MonotoneThreeSatInstance) :
    (MonotoneThreeSat.WellFormed I ∧ MonotoneThreeSatFeasible I) ↔
      (WellFormed (reduce I) ∧ ChocoBananaFeasible (reduce I)) := by
  rw [← valid, reduce]
  cases e : I.2.any (bad I.1) with
  | true => simp [WellFormed, rows]
  | false =>
    simp only [true_and, Bool.false_eq_true, ↓reduceIte]
    rw [← hits_iff ((valid I).mp e), emit]
    split
    · next h =>
      exact iff_of_true ⟨fun _ => true, fun _ hi => by omega⟩
        ⟨(board_size _ _ _).2.2, paintRows (n := 1) (by decide)
          ⟨fun _ => true, fun _ hi => ⟨0, by decide, rfl, by simp [hi]⟩⟩⟩
    · next h =>
      exact ⟨fun hh => ⟨(board_size _ _ _).2.2, paintRows (by omega) hh⟩,
        fun hh => readRows hh.2⟩

/-! ### Polynomial time on the canonical encoding -/

open BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
open PolyRaw (const pair fst snd boolOp natAdd natMul natSub natEq natLt listMap listFlatMap)

section Computation

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem rawFilter {f : α → List β} {p : α → β → Bool} (hf : PolyRaw f)
    (hp : PolyRaw (fun z : α × β => p z.1 z.2)) : PolyRaw fun x => (f x).filter (p x) := by
  refine (listFlatMap (f := fun x y => if p x y then [y] else []) hf
    (hp.ite (PolyRaw.singleton snd) PolyRaw.nil)).congr fun x => ?_
  induction f x with
  | nil => rfl
  | cons a l ih => cases he : p x a <;> simp [he, ih]

private theorem rawAny {f : α → List β} {p : α → β → Bool} (hf : PolyRaw f)
    (hp : PolyRaw (fun z : α × β => p z.1 z.2)) : PolyRaw fun x => (f x).any (p x) := by
  refine ((pair (const 0) ((rawFilter (p := p) hf hp).comp PolyRaw.length)).comp natLt).congr
    fun x => ?_
  rw [Bool.eq_iff_iff]
  simp [List.length_pos_iff_exists_mem]

private theorem rawBad : PolyRaw (fun q : ℕ × CNFClause => bad q.1 q.2) := by
  have hc : PolyRaw (fun q : ℕ × CNFClause => q.2) := snd
  have len := (pair (hc.comp PolyRaw.length) (const 3)).comp natEq
  have out := rawAny (p := fun q p => !decide (p.1 < q.1)) hc
    (boolOp (fun b _ => !b) ((pair (snd.comp fst) (fst.comp fst)).comp natLt) (const false))
  have pos := rawAny (p := fun _ p => p.2) hc (snd.comp snd)
  have neg := rawAny (p := fun _ p => !p.2) hc (boolOp (fun b _ => !b) (snd.comp snd) (const false))
  exact boolOp (· || ·) (boolOp (fun a b => !a || b) len out) (boolOp (· && ·) pos neg)

private theorem rawGroup : PolyRaw group := by
  have φ : PolyRaw (fun l : CNF => l) := PolyRaw.id
  have pos : PolyRaw (fun q : CNF × CNFClause => q.2.any Prod.snd) :=
    rawAny (p := fun _ (p : ℕ × Bool) => p.2) snd (snd.comp snd)
  have vars : PolyRaw Cslib.CookLevin.varsOf :=
    listFlatMap (f := fun (_ : CNF) (l : CNFClause) => l.map Prod.fst) φ
      (listMap (f := fun _ (p : ℕ × Bool) => p.1) snd (snd.comp fst))
  exact pair vars
    (pair (rawFilter (p := fun _ l => l.any Prod.snd) φ pos)
      (rawFilter (p := fun _ l => !l.any Prod.snd) φ (boolOp (fun a _ => !a) pos (const false))))

private theorem rawBefore {xs : α → List ℕ} {x j : α → ℕ} (hs : PolyRaw xs) (hx : PolyRaw x)
    (hj : PolyRaw j) : PolyRaw fun z => before (xs z) (x z) (j z) :=
  rawAny (p := fun z (a : ℕ × ℕ) => decide (a.1 = x z) && decide (a.2 < j z))
    (hs.comp PolyRaw.zipIdx)
    (boolOp (· && ·) ((pair (snd.comp fst) (fst.comp hx)).comp natEq)
      ((pair (snd.comp snd) (fst.comp hj)).comp natLt))

private theorem rawClauses : PolyRaw clauses :=
  (snd.comp fst).append (snd.comp snd)

private theorem rawIncident {d : α → Data} {i j : α → ℕ} (hd : PolyRaw d) (hi : PolyRaw i)
    (hj : PolyRaw j) : PolyRaw fun z => incident (d z) (i z) (j z) := by
  have sel := (pair (hd.comp rawClauses) hi).comp PolyRaw.dropTakeOne
  let p := fun (z : α) (l : ℕ × Bool) =>
    before (d z).1 l.1 (j z + 1) && !before (d z).1 l.1 (j z)
  refine rawAny (p := fun z c => c.any (p z)) sel ?_
  refine rawAny (p := fun z l => p z.1 l) snd ?_
  have xs : PolyRaw (fun q : (α × CNFClause) × (ℕ × Bool) => (d q.1.1).1) :=
    fst.comp (fst.comp (hd.comp fst))
  have hj' : PolyRaw (fun q : (α × CNFClause) × (ℕ × Bool) => j q.1.1) := fst.comp (fst.comp hj)
  exact boolOp (fun a b => a && !b) (rawBefore xs (snd.comp fst) (hj'.comp PolyRaw.succ))
    (rawBefore xs (snd.comp fst) hj')

private def tiles (d : Data) := kind d.2.1.length d.1.length (incident d)

private theorem rawShape (f : Tile → List Pt) {d : α → Data} {i j : α → ℕ} (hd : PolyRaw d)
    (hi : PolyRaw i) (hj : PolyRaw j) : PolyRaw fun z => f (tiles (d z) (i z) (j z)) := by
  have left := (pair hj (const 0)).comp natEq
  have inside := (pair hj (((hd.comp fst).comp PolyRaw.length).comp PolyRaw.succ)).comp natLt
  have sign := (pair hi (((hd.comp snd).comp fst).comp PolyRaw.length)).comp natLt
  have hit := rawIncident hd hi (natSub hj (const 1))
  refine (left.ite (const (f 3)) (inside.ite (hit.ite (sign.ite (const (f 1)) (const (f 2)))
    (const (f 0))) (const (f 4)))).congr fun z => ?_
  simp only [tiles, kind, decide_eq_true_eq, apply_ite f]

private theorem rawLoc {m i j : α → ℕ} {p : α → Pt} (hm : PolyRaw m) (hi : PolyRaw i)
    (hj : PolyRaw j) (hp : PolyRaw p) : PolyRaw fun z => loc (m z) (i z) (j z) (p z) :=
  pair (natAdd (natAdd (natAdd (natAdd (const 41) (natMul (const 37) hm))
    (natMul (const 4) hi)) (natMul (const 5) hj)) (hp.comp fst))
    (natAdd (natAdd (natAdd (const 41) (natMul (const 5) (natSub hm hi)))
      (natMul (const 4) hj)) (hp.comp snd))

private theorem rawStamp (f : Tile → List Pt) {d : α → Data} {i j : α → ℕ}
    (hd : PolyRaw d) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw fun z => (f (tiles (d z) (i z) (j z))).map (loc (clauses (d z)).length (i z) (j z)) :=
  listMap (f := fun z p => loc (clauses (d z)).length (i z) (j z) p)
    (rawShape f hd hi hj) (rawLoc (fst.comp (hd.comp (rawClauses.comp PolyRaw.length)))
      (fst.comp hi) (fst.comp hj) snd)

set_option maxHeartbeats 2000000 in
-- The two nested flat maps carry the formula and both binary indices as context.
private theorem rawCover (f : Tile → List Pt) :
    PolyRaw fun d : Data => cover (clauses d).length (d.1.length + 2) (tiles d) f := by
  have hr := rawClauses.comp PolyRaw.rangeLength
  have hc : PolyRaw (fun d : Data => List.range (d.1.length + 2)) := by
    refine ((PolyRaw.append fst (const [0, 0])).comp PolyRaw.rangeLength).congr fun d => ?_
    simp
  let row := fun (d : Data) (i j : ℕ) => (f (tiles d i j)).map (loc (clauses d).length i j)
  have hs : PolyRaw (fun z : (Data × ℕ) × ℕ => row z.1.1 z.1.2 z.2) :=
    rawStamp f (fst.comp fst) (fst.comp snd) snd
  have hy : PolyRaw (fun z : Data × ℕ => (List.range (z.1.1.length + 2)).flatMap (row z.1 z.2)) :=
    listFlatMap (f := fun (z : Data × ℕ) j => row z.1 z.2 j) (fst.comp hc) hs
  exact listFlatMap (f := fun (d : Data) i => (List.range (d.1.length + 2)).flatMap (row d i)) hr hy

private theorem rawMem {l : α → List Pt} {p : α → Pt} (hl : PolyRaw l) (hp : PolyRaw p) :
    PolyRaw (fun a => decide (p a ∈ l a)) := by
  refine (rawAny (p := fun a q => decide (q.1 = (p a).1) && decide (q.2 = (p a).2)) hl
    (boolOp (· && ·) ((pair (snd.comp fst) (fst.comp (hp.comp fst))).comp natEq)
      ((pair (snd.comp snd) (fst.comp (hp.comp snd))).comp natEq))).congr fun a => ?_
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    ← Prod.ext_iff, exists_eq_right]

private theorem rawMark {d : α → Data} {p : α → Pt} (hd : PolyRaw d) (hp : PolyRaw p) :
    PolyRaw fun a => mark (clauses (d a)).length ((d a).1.length + 2) (tiles (d a)) (p a) := by
  refine ((rawMem (hd.comp (rawCover pins)) hp).ite (const 1)
    ((rawMem (hd.comp (rawCover bases)) hp).ite (const 2) (const 0))).congr fun a => ?_
  simp only [mark, decide_eq_true_eq]

private theorem rawRange :
    PolyRaw fun d : Data => List.range (side (clauses d).length (d.1.length + 2)) := by
  have h : PolyRaw (fun z : CNF × List ℕ => side z.1.length (z.2.length + 2)) :=
    natAdd (natAdd (const 100) (natMul (const 41) (fst.comp PolyRaw.length)))
      (natMul (const 5) (natAdd (snd.comp PolyRaw.length) (const 2)))
  refine (pair rawClauses fst).comp (h.range (Polynomial.C 110 + Polynomial.C 46 * Polynomial.X) ?_)
  rintro ⟨l, ns⟩
  have hl := PolyRaw.length_le_encode_list l
  have hn := PolyRaw.length_le_encode_list ns
  simp [side, PolyRaw.encode_pair, length_delimit]
  omega

set_option maxHeartbeats 1000000 in
-- The nested maps over both board coordinates elaborate with the full input encoding.
private theorem rawBoard : PolyRaw fun d : Data =>
    board (clauses d).length (d.1.length + 2) (tiles d) := by
  let cell := fun (d : Data) (x y : ℕ) => mark (clauses d).length (d.1.length + 2) (tiles d) (x, y)
  refine listMap (f := fun d x =>
    (List.range (side (clauses d).length (d.1.length + 2))).map (cell d x)) rawRange ?_
  exact listMap (f := fun (p : Data × ℕ) y => cell p.1 p.2 y) (fst.comp rawRange)
    (rawMark (fst.comp fst) (pair (fst.comp snd) snd))

private theorem rawReduce : PolyRaw reduce := by
  have h : PolyRaw emit := by
    have emp := (pair (rawClauses.comp PolyRaw.length) (const 0)).comp natEq
    refine (emp.ite (const (board 1 3 (kind 1 1 (fun _ _ => true)))) rawBoard).congr fun d => ?_
    simp only [emit, tiles, decide_eq_true_eq]
  have badTest : PolyRaw (fun I : MonotoneThreeSatInstance => I.2.any (bad I.1)) :=
    rawAny (p := fun I l => bad I.1 l) snd ((pair (fst.comp fst) snd).comp rawBad)
  exact badTest.ite PolyRaw.nil (snd.comp (rawGroup.comp h))

end Computation

/-- **SAT reduces to CHOCO BANANA.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Iwamoto and Tokunaga (2024), Theorem 1. -/
public theorem satDec_polyManyOneRed_chocoBanana :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec chocoBananaDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans (MonotoneThreeSat.monotoneThreeSat_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨fun x => bitEncode ((bitDecode (α := MonotoneThreeSatInstance) x).elim [] reduce),
      (PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat (polyCanonical_list
        (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
          (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
            FrameLoop.polyDecodable_bool)))) rawReduce []).comp
        MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, ?_⟩
  intro x
  cases e : bitDecode (α := MonotoneThreeSatInstance) x with
  | none => simp [monotoneThreeSatDec, chocoBananaDec, e, bitDecode_bitEncode, WellFormed, rows]
  | some I =>
    simp only [monotoneThreeSatDec, chocoBananaDec, e, Option.elim_some, bitDecode_bitEncode]
    exact decide_eq_decide.mpr (correct I)

end MetaMathlibExt.Complexity.NPComplete.ChocoBanana
