/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DisjointConnectingPathsPlanarDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Tactic.Linarith
import MathlibExt.GraphTheory.OpenGardenProblem46634Wanted

/-!
# SAT reduces to DISJOINT CONNECTING PATHS for planar graphs

Use the padded incidence matrix of dense SAT. Each row tests a clause, and each pair
of columns carries a variable and its negation. A tile routes two pairs using at least
one of its north and south ports, and at least one of its west and east ports unless
it is an incidence and uses the north port. Relays between tiles reserve one of two
facing ports. Their terminals separate the tiles even for paths not following the
intended routes. The drawing and the local cuts use the same two finite edge lists.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DisjointConnectingPathsPlanar

open MetaMathlibExt BitstringEncoding ComplexityTheory Cslib.Complexity
open Cslib.Complexity.PolynomialEncoding DisjointConnectingPaths
open DominatingSetPartialGrid.Construction DominatingSetPartialGrid.PadDense

private abbrev Pt := ℕ × ℕ
private abbrev Bits := List Bool
private abbrev Edges := List Pt

-- The ports 0,1,2,3 are north, east, south and west. The two pairs inside the tile
-- are (4,5) and (6,7). Vertices 8 through 15 belong to the four relays.
private def core (b : Bool) : Edges :=
  [(16, 0), (17, 5), (18, 1), (18, 2), (19, 2), (20, 16), (20, 19), (16, 6), (4, 3)] ++
    if b then [(5, 0), (16, 4), (19, 3), (17, 1), (21, 17), (21, 18), (21, 6), (21, 7), (20, 7)]
    else [(17, 0), (16, 3), (19, 4), (5, 1), (19, 6), (17, 7), (18, 7), (20, 17), (20, 18)]

private def pairs : Edges := [(4, 5), (6, 7), (8, 9), (10, 11), (12, 13), (14, 15)]

-- External labels 22,23,24 denote the eastern neighbor's west port, the southern
-- neighbor's north port, and the eastern neighbor's north port, respectively.
-- Relays use the two consecutive terminals in each of the four groups below.
-- The east relay must use the east port here or west next door, and has only
-- the first choice in the last column. The west relay blocks the first column.
-- The downward relay joins successive rows and the top relay pairs opposite
-- literals. A disabled relay is just its terminal edge.
private def frame (right left down top : Bool) : Edges :=
  [(8, 1), (9, 1)] ++ (if right then [(8, 22), (9, 22)] else []) ++
  (if left then [(10, 3), (11, 3)] else [(10, 11)]) ++
  (if down then [(12, 2), (13, 2), (12, 23), (13, 23)] else [(12, 13)]) ++
  (if top then [(14, 0), (15, 0), (14, 24), (15, 24)] else [(14, 15)])

private def rim : Edges :=
  [(8, 1), (9, 1), (8, 22), (9, 22), (10, 3), (11, 3), (10, 11),
    (12, 2), (13, 2), (12, 23), (13, 23), (12, 13), (14, 0), (15, 0), (14, 24), (15, 24), (14, 15)]

private def cells (m w : ℕ) : List Pt :=
  (List.range m).flatMap fun i => (List.range w).map fun c => (i, c)

private def east (p : Pt) : Pt := (p.1, p.2 + 1)
private def south (p : Pt) : Pt := (p.1 + 1, p.2)
private def base (w : ℕ) (p : Pt) := 22 * (p.1 * w + p.2)
private def addr (w : ℕ) (p : Pt) (k : ℕ) : ℕ :=
  if k = 22 then base w (east p) + 3 else if k = 23 then base w (south p)
  else if k = 24 then base w (east p) else base w p + k

private def move (w : ℕ) (p e : Pt) : Pt := (addr w p e.1, addr w p e.2)
private def flag (w : ℕ) (a : Bits) (p : Pt) := a.getD (p.1 * w + p.2) false
private def fork (p : Pt) := decide (p.1 = 0) && decide (p.2 % 2 = 0)
private def relays (m w : ℕ) (p : Pt) :=
  frame (decide (p.2 + 1 < w)) (decide (p.2 = 0)) (decide (p.1 + 1 < m)) (fork p)
private def tile (m w : ℕ) (a : Bits) (p : Pt) := core (flag w a p) ++ relays m w p
private def board (m w : ℕ) (a : Bits) : DisjointConnectingPathsInstance :=
  (22 * (m * w), (cells m w).flatMap fun p => (tile m w a p).map (move w p),
    (cells m w).flatMap fun p => pairs.map (move w p))

private theorem mem_cells {p : Pt} {m w : ℕ} : p ∈ cells m w ↔ p.1 < m ∧ p.2 < w := by
  simp [cells, Prod.ext_iff]

private theorem cells_nd (m w : ℕ) : (cells m w).Nodup := by
  simp only [cells, List.nodup_flatMap]
  refine ⟨fun i _ => List.nodup_range.map (fun a b h => (Prod.mk.inj h).2), ?_⟩
  apply List.nodup_range.pairwise_of_forall_ne
  intro i _ j _ h a ha hb
  simp only [List.mem_map] at ha hb
  obtain ⟨c, _, rfl⟩ := ha
  obtain ⟨d, _, he⟩ := hb
  exact h (Prod.mk.inj he).1.symm

variable {m w : ℕ} {a : List Bool} {p q : ℕ × ℕ} {x y : ℕ}

private theorem addr_local (w : ℕ) (p : Pt) {x : ℕ} (hx : x < 22) :
    addr w p x = base w p + x := by
  simp [addr, show x ≠ 22 by omega, show x ≠ 23 by omega, show x ≠ 24 by omega]

private theorem addr_eq (hw : 2 ≤ w) (p : Pt) (hx : x < 25) (hy : y < 25)
    (h : addr w p x = addr w p y) : x = y := by
  simp only [addr, base, east, south, Nat.add_mul, Nat.one_mul] at h
  split_ifs at h <;> omega

private theorem unique_addr (hp : p ∈ cells m w) (hq : q ∈ cells m w)
    (hx : x < 22) (hy : y < 22) (h : addr w p x = addr w q y) : p = q ∧ x = y := by
  rw [addr_local _ _ hx, addr_local _ _ hy] at h
  unfold base at h
  have hp' := (mem_cells.mp hp).2
  have hq' := (mem_cells.mp hq).2
  have eq : p.1 = q.1 := by
    rcases lt_trichotomy p.1 q.1 with hlt | he | hgt
    · have := Nat.mul_le_mul_right w hlt
      rw [Nat.succ_mul] at this
      omega
    · exact he
    · have := Nat.mul_le_mul_right w hgt
      rw [Nat.succ_mul] at this
      omega
  rw [eq] at h
  exact ⟨Prod.ext eq (by omega), by omega⟩

private theorem private_addr (hp : p ∈ cells m w) (hq : q ∈ cells m w)
    (lo : 4 ≤ x) (hx : x < 22) (hy : y < 25) (h : addr w p x = addr w q y) :
    p = q ∧ x = y := by
  apply unique_addr hp hq hx _ h
  rw [addr_local _ _ hx, addr] at h
  unfold base at h
  split_ifs at h <;> omega

private theorem local_lt (hp : p ∈ cells m w) (hx : x < 22) : addr w p x < 22 * (m * w) := by
  rw [addr_local _ _ hx, base]
  obtain ⟨hi, hj⟩ := mem_cells.mp hp
  have := Nat.mul_le_mul_right w hi
  rw [Nat.succ_mul] at this
  omega

private theorem frame_sub (m w : ℕ) (p : Pt) : relays m w p ⊆ rim := by
  unfold relays
  generalize decide (p.2 + 1 < w) = r, decide (p.2 = 0) = l, decide (p.1 + 1 < m) = d
  generalize fork p = t
  cases r <;> cases l <;> cases d <;> cases t <;> decide

private theorem tile_sub {e : Pt} (h : e ∈ tile m w a p) :
    e ∈ core (flag w a p) ++ rim := by
  exact List.mem_append.mpr ((List.mem_append.mp h).imp id fun he => frame_sub m w p he)

private theorem shape (b : Bool) : (core b ++ rim).Nodup ∧ ∀ e ∈ core b ++ rim,
    4 ≤ e.1 ∧ e.1 < 22 ∧ e.2 < 25 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ core b ++ rim := by
  cases b <;> decide +kernel

private theorem tile_nd (m w : ℕ) (a : Bits) (p : Pt) : (tile m w a p).Nodup := by
  have hd := List.nodup_append.mp (shape (flag w a p)).1
  refine List.nodup_append.mpr ⟨hd.1, ?_, fun e h f h' => hd.2.2 e h f (frame_sub m w p h')⟩
  unfold relays
  generalize decide (p.2 + 1 < w) = r, decide (p.2 = 0) = l, decide (p.1 + 1 < m) = d
  generalize fork p = t
  cases r <;> cases l <;> cases d <;> cases t <;> decide

private theorem bounds {e : Pt} (h : e ∈ tile m w a p) :
    4 ≤ e.1 ∧ e.1 < 22 ∧ e.2 < 25 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ tile m w a p := by
  obtain ⟨l, u, v, n, r⟩ := (shape _).2 e (tile_sub h)
  exact ⟨l, u, v, n, fun h' => r (tile_sub h')⟩

private theorem valid_port (even : w % 2 = 0) (hp : p ∈ cells m w) {e : Pt}
    (he : e ∈ tile m w a p) :
    (e.2 = 22 ∨ e.2 = 24 → east p ∈ cells m w) ∧ (e.2 = 23 → south p ∈ cells m w) := by
  have test (b r l d t : Bool) : ∀ u ∈ core b ++ frame r l d t,
      (u.2 = 22 → r) ∧ (u.2 = 24 → t) ∧ (u.2 = 23 → d) := by
    cases b <;> cases r <;> cases l <;> cases d <;> cases t <;> decide +kernel
  have h := test (flag w a p) (decide (p.2 + 1 < w)) (decide (p.2 = 0))
    (decide (p.1 + 1 < m)) (fork p) e he
  simp only [decide_eq_true_eq, fork, Bool.and_eq_true] at h
  simp only [mem_cells, east, south] at hp ⊢
  grind

private theorem edge_mem {e : Pt} : e ∈ (board m w a).2.1 ↔
    ∃ p ∈ cells m w, ∃ f ∈ tile m w a p, move w p f = e := by
  simp only [board, List.mem_flatMap, List.mem_map]

private theorem pair_mem {e : Pt} : e ∈ (board m w a).2.2 ↔
    ∃ p ∈ cells m w, ∃ f ∈ pairs, move w p f = e := by
  simp only [board, List.mem_flatMap, List.mem_map]

private theorem ends : ∀ f ∈ pairs, 4 ≤ f.1 ∧ f.1 < 22 ∧ f.2 < 22 ∧ f.2 = f.1 + 1 := by
  decide

private theorem move_inj (hw : 2 ≤ w) (hp : p ∈ cells m w) (hq : q ∈ cells m w)
    {e f : Pt} (h : 4 ≤ e.1) (h₁ : e.1 < 22) (h₂ : e.2 < 25) (h₃ : f.1 < 25)
    (h₄ : f.2 < 25) (eq : move w p e = move w q f) : p = q ∧ e = f := by
  obtain ⟨rfl, he⟩ := private_addr hp hq h h₁ h₃ (congrArg Prod.fst eq)
  exact ⟨rfl, Prod.ext he (addr_eq hw p h₂ h₄ (congrArg Prod.snd eq))⟩

private theorem pair_inj (hw : 2 ≤ w) (hp : p ∈ cells m w) (hq : q ∈ cells m w)
    {e f : Pt} (he : e ∈ pairs) (hf : f ∈ pairs) (eq : move w p e = move w q f) :
    p = q ∧ e = f := by
  obtain ⟨h, l, r, _⟩ := ends e he
  obtain ⟨_, l', r', _⟩ := ends f hf
  exact move_inj hw hp hq h l (by omega) (by omega) (by omega) eq

private theorem collect_nd {α β : Type} {L : Pt → List α} {F : Pt → α → β}
    (nd : ∀ p ∈ cells m w, (L p).Nodup)
    (inj : ∀ p ∈ cells m w, ∀ q ∈ cells m w, ∀ e ∈ L p, ∀ f ∈ L q,
      F p e = F q f → p = q ∧ e = f) :
    ((cells m w).flatMap fun p => (L p).map (F p)).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun p hp => (nd p hp).map_on
    (fun e he f hf h => (inj p hp p hp e he f hf h).2), ?_⟩
  apply (cells_nd m w).pairwise_of_forall_ne
  intro p hp q hq ne z hz hz'
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
  obtain ⟨f, hf, eq⟩ := List.mem_map.mp hz'
  exact ne (inj p hp q hq e he f hf eq.symm).1

private theorem pairs_nd (hw : 2 ≤ w) : (board m w a).2.2.Nodup := by
  exact collect_nd (L := fun _ => pairs) (F := move w) (fun _ _ => by decide)
    (fun _ hp _ hq _ he _ hf => pair_inj hw hp hq he hf)

private theorem valid (hw : 2 ≤ w) (even : w % 2 = 0) :
    DisjointConnectingPaths.WellFormed (board m w a) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine collect_nd (L := tile m w a) (F := move w) (fun p _ => tile_nd m w a p) ?_
    intro p hp q hq e he f hf
    obtain ⟨l, r, t, _⟩ := bounds he
    obtain ⟨_, r', t', _⟩ := bounds hf
    exact move_inj hw hp hq l r t (by omega) t'
  · intro e he
    obtain ⟨p, hp, f, hf, rfl⟩ := edge_mem.mp he
    obtain ⟨l, r, t, ne, rev⟩ := bounds hf
    refine ⟨local_lt hp r, ?_, fun eq => ne (addr_eq hw p (by omega) t eq), ?_⟩
    · obtain ⟨east_ok, south_ok⟩ := valid_port even hp hf
      change addr w p f.2 < 22 * (m * w)
      by_cases h : f.2 < 22
      · exact local_lt hp h
      rcases (show f.2 = 22 ∨ f.2 = 23 ∨ f.2 = 24 by omega) with h'|h'|h'
      · rw [h']; exact local_lt (east_ok (.inl h')) (x := 3) (by decide)
      · rw [h']; simpa [addr] using local_lt (south_ok h') (x := 0) (by decide)
      · rw [h']; simpa [addr] using local_lt (east_ok (.inr h')) (x := 0) (by decide)
    · intro h
      obtain ⟨q, hq, g, hg, eq⟩ := edge_mem.mp h
      obtain ⟨l', r', t', _⟩ := bounds hg
      obtain ⟨rfl, rfl⟩ := move_inj hw hq hp (f := (f.2, f.1)) l' r' t' t (r.trans (by decide)) eq
      exact rev hg
  · intro e he
    obtain ⟨p, hp, f, hf, rfl⟩ := pair_mem.mp he
    exact ⟨local_lt hp (ends f hf).2.1, local_lt hp (ends f hf).2.2.1⟩
  · let ts := pairs.flatMap fun e => [e.1, e.2]
    have small : ∀ x ∈ ts, x < 22 := by decide
    have h : (board m w a).2.2.flatMap (fun e => [e.1, e.2]) =
        (cells m w).flatMap fun p => ts.map (addr w p) := by
      rw [board, List.flatMap_assoc]
      rfl
    rw [h]
    exact collect_nd (L := fun _ => ts) (F := addr w) (fun _ _ => by decide)
      (fun _ hp _ hq _ he _ hf => unique_addr hp hq (small _ he) (small _ hf))

/-! ### A periodic drawing -/

-- A tile occupies a square of side 40. Even including the external labels, all
-- coordinates are below 80, so only adjacent squares can give intersecting edges.
private def coord (b : Bool) (k : ℕ) : Pt :=
  ([(20, 10), (30, 20), (20, 30), (10, 20)] ++
   (if b then [(12, 16), (25, 12), (20, 15), (22, 23)]
    else [(11, 23), (29, 17), (15, 20), (25, 20)]) ++
   [(36, 18), (36, 22), (3, 12), (6, 15), (18, 36), (22, 36), (38, 1), (38, 4)] ++
   (if b then [(15, 15), (27, 15), (26, 26), (14, 26), (19, 20), (24, 20)]
    else [(14, 14), (26, 14), (26, 26), (14, 26), (20, 21), (19, 21)]) ++
   [(50, 20), (20, 50), (60, 10)] : List Pt).getD k (0, 0)

private def shift (p z : Pt) : Pt := (40 * p.2 + z.1, 40 * p.1 + z.2)
private def det (u v z : Pt) : ℤ :=
  ((v.1 : ℤ) - u.1) * (z.2 - (u.2 : ℤ)) - ((v.2 : ℤ) - u.2) * (z.1 - (u.1 : ℤ))

private abbrev sep (u v x y : Pt) :=
  max u.1 v.1 < min x.1 y.1 ∨ max u.2 v.2 < min x.2 y.2 ∨
    0 < det u v x * det u v y ∨
    (x = u ∨ x = v) ∧ det u v y ≠ 0 ∨ (y = u ∨ y = v) ∧ det u v x ≠ 0

private abbrev safe (u v x y : Pt) :=
  u = x ∧ v = y ∨ sep u v x y ∨ sep x y u v

private abbrev check (b c : Bool) (p q : Pt) :=
  ∀ e ∈ core b ++ rim, ∀ f ∈ core c ++ rim,
    safe (shift p (coord b e.1)) (shift p (coord b e.2))
      (shift q (coord c f.1)) (shift q (coord c f.2))

set_option maxHeartbeats 4000000 in
-- Check every pair of segments within each of the two tile drawings.
private theorem small_check (b : Bool) : check b b (0, 0) (0, 0) := by
  cases b <;> decide +kernel

set_option maxHeartbeats 8000000 in
-- Check all neighboring segment pairs for four offsets and four pairs of tile types.
private theorem near_check (b c : Bool) :
    check b c (0, 0) (0, 1) ∧ check b c (0, 0) (1, 0) ∧
    check b c (0, 0) (1, 1) ∧ check b c (0, 1) (1, 0) := by
  cases b <;> cases c <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem coord_ok (b : Bool) :
    (∀ i : Fin 22, (coord b i).1 < 40 ∧ (coord b i).2 < 40 ∧
      ∀ j : Fin 22, coord b i = coord b j → i = j) ∧
    ∀ i : Fin 25, (coord b i).1 < 80 ∧ (coord b i).2 < 80 := by
  cases b <;> decide +kernel

private theorem shift_safe (p u v x y : Pt) (h : safe u v x y) :
    safe (shift p u) (shift p v) (shift p x) (shift p y) := by
  have dt (a b c : Pt) : det (shift p a) (shift p b) (shift p c) = det a b c := by
    simp [det, shift]
  have eq (a b : Pt) : shift p a = shift p b ↔ a = b := by simp [shift, Prod.ext_iff]
  simp only [safe, sep, dt, eq, max_lt_iff, lt_min_iff] at h ⊢
  simpa only [shift, Nat.add_lt_add_iff_left] using h

private theorem safe_symm {u v x y : Pt} (h : safe u v x y) : safe x y u v := by
  rcases h with ⟨rfl, rfl⟩ | h | h
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inr h)
  · exact .inr (.inl h)

private theorem tile_check (b c : Bool) (p q : Pt) (eq : p = q → b = c) : check b c p q := by
  have far (s t : Pt) (d e : Bool) (h : s.1 + 2 ≤ t.1 ∨ s.2 + 2 ≤ t.2) : check d e s t := by
    intro u hu v _
    obtain ⟨_, ha, hb, _⟩ := (shape d).2 u hu
    have h₁ := (coord_ok d).2 ⟨u.1, by omega⟩
    have h₂ := (coord_ok d).2 ⟨u.2, hb⟩
    apply Or.inr; apply Or.inl
    simp only [shift, sep, max_lt_iff, lt_min_iff]
    dsimp only at h₁ h₂
    rcases h with h | h
    · exact .inr (.inl (by omega))
    · exact .inl (by omega)
  have add (r s t : Pt) (d e : Bool) (h : check d e s t) : check d e (r + s) (r + t) := by
    intro u hu v hv
    have he (i j : Pt) : shift (r + i) j = shift r (shift i j) := by
      simp [shift, Nat.mul_add, Nat.add_assoc]
    simp only [he]
    exact shift_safe _ _ _ _ _ (h u hu v hv)
  have rev (s t : Pt) (d e : Bool) (h : check d e s t) : check e d t s :=
    fun u hu v hv => safe_symm (h v hv u hu)
  by_cases h : p.1 + 2 ≤ q.1 ∨ p.2 + 2 ≤ q.2
  · exact far _ _ _ _ h
  by_cases g : q.1 + 2 ≤ p.1 ∨ q.2 + 2 ≤ p.2
  · exact rev _ _ _ _ (far _ _ _ _ g)
  have ne := near_check b c
  have en := near_check c b
  rcases (show p = q ∨ q = p + (0, 1) ∨ q = p + (1, 0) ∨ q = p + (1, 1) ∨
      p = q + (0, 1) ∨ p = q + (1, 0) ∨ p = q + (1, 1) ∨
      (p = (p.1, q.2) + (0, 1) ∧ q = (p.1, q.2) + (1, 0)) ∨
      (p = (q.1, p.2) + (1, 0) ∧ q = (q.1, p.2) + (0, 1)) by
        simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add]; omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [← eq rfl]
    exact add p _ _ _ _ (small_check b)
  · exact add p _ _ _ _ ne.1
  · exact add p _ _ _ _ ne.2.1
  · exact add p _ _ _ _ ne.2.2.1
  · exact rev _ _ _ _ (add q _ _ _ _ en.1)
  · exact rev _ _ _ _ (add q _ _ _ _ en.2.1)
  · exact rev _ _ _ _ (add q _ _ _ _ en.2.2.1)
  · exact (congrArg₂ (check b c) h₁ h₂).mpr (add _ _ _ _ _ ne.2.2.2)
  · exact (congrArg₂ (check b c) h₁ h₂).mpr (rev _ _ _ _ (add _ _ _ _ _ en.2.2.2))

private noncomputable def plane (p : Pt) : ℝ × ℝ := (p.1, p.2)

private theorem between_lt {a b c d : ℕ} {r s z : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hz : z = a + r * (b - (a : ℝ))) (hz' : z = c + s * (d - (c : ℝ)))
    (h : max a b < min c d) : False := by
  simp only [max_lt_iff, lt_min_iff] at h
  obtain ⟨⟨ac, bc⟩, ad, bd⟩ := h
  have aux {x : ℕ} (ax : a < x) (bx : b < x) : z < x := by
    have ha : (0:ℝ) < x - (a : ℝ) := sub_pos.mpr (by exact_mod_cast ax)
    have hb : (0:ℝ) < x - (b : ℝ) := sub_pos.mpr (by exact_mod_cast bx)
    rcases hr.eq_or_lt with he | hl
    · subst r; linarith
    linarith [mul_pos hl hb, mul_nonneg (sub_nonneg.mpr hr') ha.le]
  have hc := aux ac bc
  have hd := aux ad bd
  rcases hs.eq_or_lt with he | hl
  · subst s; linarith
  linarith [mul_pos hl (sub_pos.mpr hd), mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr hc.le)]

open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung
  (ori' ori'_swap segment_comm segment_sep segment_share)

private theorem separate {u v x y : Pt} {z : ℝ × ℝ}
    (h : sep u v x y) (hz : z ∈ SimpleGraph.Segment (plane u) (plane v))
    (hz' : z ∈ SimpleGraph.Segment (plane x) (plane y)) :
    (z = plane u ∨ z = plane v) ∧ (z = plane x ∨ z = plane y) := by
  have area (p : Pt) : ori' (plane u) (plane v) (plane p) = (det u v p : ℝ) := by
    simp [ori', plane, det]
  have common (p q : Pt) (hp : p = u ∨ p = v) (hn : det u v q ≠ 0)
      (hg : z ∈ SimpleGraph.Segment (plane p) (plane q)) : z = plane p := by
    have hne : ori' (plane u) (plane v) (plane q) ≠ 0 := by rw [area]; exact_mod_cast hn
    rcases hp with rfl | rfl
    · exact segment_share _ _ _ hne ⟨hz, hg⟩
    · rw [segment_comm] at hz
      exact segment_share _ _ _ (by rwa [ori'_swap, neg_ne_zero]) ⟨hz, hg⟩
  rcases h with h | h | h | ⟨h, hn⟩ | ⟨h, hn⟩
  · obtain ⟨r, hr, hr', a, _⟩ := hz
    obtain ⟨s, hs, hs', c, _⟩ := hz'
    exact (between_lt hr hr' hs hs' a c h).elim
  · obtain ⟨r, hr, hr', _, b⟩ := hz
    obtain ⟨s, hs, hs', _, d⟩ := hz'
    exact (between_lt hr hr' hs hs' b d h).elim
  · have ht : 0 < ori' (plane u) (plane v) (plane x) * ori' (plane u) (plane v) (plane y) := by
      rw [area, area]
      exact_mod_cast h
    exact (show False from segment_sep _ _ _ _ ht ⟨hz, hz'⟩).elim
  · have he := common x y h hn hz'
    exact ⟨h.imp (fun e => he.trans (congrArg plane e)) (fun e => he.trans (congrArg plane e)),
      .inl he⟩
  · rw [segment_comm] at hz'
    have he := common y x h hn hz'
    exact ⟨h.imp (fun e => he.trans (congrArg plane e)) (fun e => he.trans (congrArg plane e)),
      .inr he⟩

private def point (w : ℕ) (a : Bits) (i : ℕ) : Pt :=
  let p := (i / 22 / w, i / 22 % w)
  shift p (coord (flag w a p) (i % 22))

private theorem point_local (a : Bits) (hp : p ∈ cells m w) (hx : x < 22) :
    point w a (addr w p x) = shift p (coord (flag w a p) x) := by
  have hc := (mem_cells.mp hp).2
  have eq : ((p.1 * w + p.2) / w, (p.1 * w + p.2) % w) = p := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hc, Nat.add_zero]
  rw [addr_local _ _ hx]
  simp only [point, base, Nat.mul_add_div (by decide : 22 > 0), Nat.mul_add_mod,
    Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hx, Nat.add_zero, eq]

private theorem point_edge (even : w % 2 = 0) (hp : p ∈ cells m w) {e : Pt}
    (he : e ∈ tile m w a p) :
    point w a (addr w p e.2) = shift p (coord (flag w a p) e.2) := by
  obtain ⟨he', hs⟩ := valid_port even hp he
  have ht := (bounds he).2.2.1
  by_cases h : e.2 < 22
  · exact point_local _ hp h
  rcases (show e.2 = 22 ∨ e.2 = 23 ∨ e.2 = 24 by omega) with h'|h'|h'
  · rw [h', show addr w p 22 = addr w (east p) 3 by rfl,
      point_local _ (he' (.inl h')) (by decide)]
    cases flag w a p <;> cases flag w a (east p) <;> simp [coord, shift, east, Nat.mul_add]
  · rw [h', show addr w p 23 = addr w (south p) 0 by rfl,
      point_local _ (hs h') (by decide)]
    cases flag w a p <;> cases flag w a (south p) <;> simp [coord, shift, south, Nat.mul_add]
  · rw [h', show addr w p 24 = addr w (east p) 0 by rfl,
      point_local _ (he' (.inr h')) (by decide)]
    cases flag w a p <;> cases flag w a (east p) <;> simp [coord, shift, east, Nat.mul_add]

private theorem point_inj (w : ℕ) (a : Bits) : Function.Injective (point w a) := by
  intro i j h
  let p : Pt := (i / 22 / w, i / 22 % w)
  let q : Pt := (j / 22 / w, j / 22 % w)
  let u : Fin 22 := ⟨i % 22, by omega⟩
  let v : Fin 22 := ⟨j % 22, by omega⟩
  change shift p (coord (flag w a p) u) = shift q (coord (flag w a q) v) at h
  have hu := (coord_ok (flag w a p)).1 u
  have hv := (coord_ok (flag w a q)).1 v
  simp only [shift, Prod.mk.injEq] at h
  have he : p = q := Prod.ext (by omega) (by omega)
  rw [← he] at h
  have huv := hu.2.2 v (Prod.ext (by omega) (by omega))
  have hd := congrArg Prod.fst he
  have hr := congrArg Prod.snd he
  have hx := Nat.div_add_mod (i / 22) w
  have hy := Nat.div_add_mod (j / 22) w
  have he' := congrArg Fin.val huv
  dsimp [p, q, u, v] at hd hr he'
  rw [hd, hr] at hx
  omega

private theorem planar (even : w % 2 = 0) : (Graph (board m w a)).IsPlanar := by
  let f : Fin (board m w a).1 → ℝ × ℝ := fun i => plane (point w a i)
  have inj : Function.Injective f := by
    intro i j h
    apply Fin.ext
    apply point_inj w a
    simpa only [f, plane, Prod.mk.injEq, Nat.cast_inj, Prod.ext_iff] using h
  have draw {i j k l : Fin (board m w a).1}
      (h : (i.val, j.val) ∈ (board m w a).2.1) (g : (k.val, l.val) ∈ (board m w a).2.1)
      (ne : ({i, j} : Set _) ≠ {k, l}) {z : ℝ × ℝ}
      (hz : z ∈ SimpleGraph.Segment (f i) (f j)) (gz : z ∈ SimpleGraph.Segment (f k) (f l)) :
      (z = f i ∨ z = f j) ∧ (z = f k ∨ z = f l) := by
    have ok : safe (point w a i) (point w a j) (point w a k) (point w a l) := by
      obtain ⟨p, hp, e, he, hi⟩ := edge_mem.mp h
      obtain ⟨q, hq, g', hg, hk⟩ := edge_mem.mp g
      rw [← (Prod.mk.inj hi).1, ← (Prod.mk.inj hi).2, ← (Prod.mk.inj hk).1,
        ← (Prod.mk.inj hk).2, point_local _ hp (bounds he).2.1, point_edge even hp he,
        point_local _ hq (bounds hg).2.1, point_edge even hq hg]
      exact tile_check _ _ p q (congrArg (flag w a)) e (tile_sub he) g' (tile_sub hg)
    rcases ok with ⟨hi, hj⟩ | h' | h'
    · exact (ne (by rw [inj (congrArg plane hi : f i = f k),
        inj (congrArg plane hj : f j = f l)])).elim
    · exact separate h' hz gz
    · exact (separate h' gz hz).symm
  refine Or.inr ⟨f, inj, fun _ _ h => inj.ne h.ne, ?_⟩
  intro i j k l h g ne z hz
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h g
  change (z = f i ∨ z = f j) ∧ (z = f k ∨ z = f l)
  obtain ⟨hu, hv⟩ := hz
  rcases h.2 with h | h <;> rcases g.2 with g | g
  · exact draw h g ne hu hv
  · have hh := draw h g (by rwa [Set.pair_comm l k]) hu (by rwa [segment_comm])
    exact ⟨hh.1, hh.2.symm⟩
  · have hh := draw h g (by rwa [Set.pair_comm j i]) (by rwa [segment_comm]) hv
    exact ⟨hh.1.symm, hh.2⟩
  · have hh := draw h g (by rwa [Set.pair_comm j i, Set.pair_comm l k])
      (by rwa [segment_comm]) (by rwa [segment_comm])
    exact ⟨hh.1.symm, hh.2.symm⟩

/-! ### Routes from an assignment -/

private abbrev step (es : Edges) (u v : ℕ) := (u, v) ∈ es ∨ (v, u) ∈ es
private def traceOf (e : Pt) (l : List ℕ) := e.1 :: (l ++ [e.2])

private theorem walk_of_chain {i : DisjointConnectingPathsInstance}
    (wf : DisjointConnectingPaths.WellFormed i) (u v : Fin i.1) (l : List ℕ)
    (c : (u.val :: (l ++ [v.val])).IsChain (step i.2.1)) :
    ∃ r : (Graph i).Walk u v, r.support.map Fin.val = u.val :: (l ++ [v.val]) := by
  have adj {s t : ℕ} (h : step i.2.1 s t) : t < i.1 ∧ s ≠ t := by
    rcases h with h | h
    · exact ⟨(wf.1.2 _ h).2.1, (wf.1.2 _ h).2.2.1⟩
    · exact ⟨(wf.1.2 _ h).1, (wf.1.2 _ h).2.2.1.symm⟩
  have edge (s t : Fin i.1) (hs : step i.2.1 s t) : (Graph i).Adj s t :=
    (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun h => (adj hs).2 (congrArg Fin.val h), hs⟩
  induction l generalizing u with
  | nil => exact ⟨.cons (edge u v (List.isChain_cons_cons.mp c).1) .nil, rfl⟩
  | cons t l ih =>
    obtain ⟨hs, ht⟩ := List.isChain_cons_cons.mp c
    obtain ⟨r, hr⟩ := ih ⟨t, (adj hs).1⟩ ht
    exact ⟨.cons (edge _ _ hs) r, by simp only [SimpleGraph.Walk.support_cons,
      List.map_cons, hr, List.cons_append]⟩

-- One explicit route per demand. The Boolean v selects north rather than south;
-- h selects west rather than east. A true occurrence with v uses neither horizontal port.
private def inner (b v h : Bool) (s : ℕ) : List ℕ :=
  if b then
    if v then if s = 4 then [16, 0] else [21]
    else if h then if s = 4 then [3, 19, 2, 18, 21, 17] else [16, 20]
    else if s = 4 then [16, 20, 19, 2, 18, 1, 17] else [21]
  else if h then
    if s = 4 then [3, 16, if v then 0 else 20, 17] else [19, if v then 20 else 2, 18]
  else if s = 4 then [19, if v then 20 else 2, 18, 1] else [16, if v then 0 else 20, 17]

private def route (b v h l d t : Bool) (e : Pt) : List ℕ :=
  if e.1 = 8 then [if h || (b && v) then 1 else 22]
  else if e.1 = 10 then if l then [3] else []
  else if e.1 = 12 then if d then [if v then 2 else 23] else []
  else if e.1 = 14 then if t then [if v then 24 else 0] else []
  else inner b v h e.1

private abbrev owns (b v h l d t : Bool) (x : ℕ) :=
  (x < 22 ∧ (x = 0 → v || t) ∧ (x = 3 → h || l)) ∨
  (x = 22 ∧ (h || (b && v)) = false) ∨ (x = 23 ∧ d ∧ v = false) ∨ (x = 24 ∧ t ∧ v)

private def track (b v h l d t : Bool) (e : Pt) := traceOf e (route b v h l d t e)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4000000 in
-- Check the supports of all six paths for each setting of the six tile flags.
private theorem track_ok : ∀ b v h l d t : Bool, (l = true → h = false) → ∀ e ∈ pairs,
    (track b v h l d t e).Nodup ∧
    (∀ x ∈ track b v h l d t e, owns b v h l d t x) ∧
    (∀ f ∈ pairs, e ≠ f → ∀ x ∈ track b v h l d t e, x ∉ track b v h l d t f) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
-- Check each successive edge for the 128 choices of signals and boundary flags.
private theorem track_chain : ∀ b v h r l d t : Bool, (r || h || (b && v)) = true →
    ∀ e ∈ pairs, (track b v h l d t e).IsChain (step (core b ++ frame r l d t)) := by
  decide +kernel

private structure Signals (m w : ℕ) (a : Bits) where
  v : ℕ → Bool
  h : Pt → Bool
  start : ∀ p ∈ cells m w, p.2 = 0 → h p = false
  flow : ∀ p ∈ cells m w, h (east p) = (h p || (flag w a p && v p.2))
  last : ∀ p ∈ cells m w, w ≤ p.2 + 1 → h (east p) = true
  opposite : ∀ k, k % 2 = 0 → v (k + 1) = !v k

private def tracks (s : Signals m w a) (p e : Pt) :=
  track (flag w a p) (s.v p.2) (s.h p) (decide (p.2 = 0)) (decide (p.1 + 1 < m)) (fork p) e

private abbrev owned (s : Signals m w a) (p : Pt) (x : ℕ) :=
  owns (flag w a p) (s.v p.2) (s.h p) (decide (p.2 = 0)) (decide (p.1 + 1 < m)) (fork p) x

private theorem right_ok (s : Signals m w a) (hp : p ∈ cells m w) :
    (decide (p.2 + 1 < w) || s.h p || (flag w a p && s.v p.2)) = true := by
  rw [Bool.or_assoc, ← s.flow p hp, Bool.or_eq_true, decide_eq_true_eq]
  exact or_iff_not_imp_left.mpr fun h => s.last p hp (by omega)

private def home (p : Pt) (x : ℕ) : Pt :=
  if x = 22 then east p else if x = 23 then south p else if x = 24 then east p else p
private def port (x : ℕ) : ℕ := if x = 22 then 3 else if x = 23 ∨ x = 24 then 0 else x

private theorem owned_home (s : Signals m w a) (even : w % 2 = 0) (hp : p ∈ cells m w)
    (hx : owned s p x) : home p x ∈ cells m w ∧ port x < 22 ∧
    addr w p x = addr w (home p x) (port x) := by
  have hr := right_ok s hp
  simp only [owned, owns, fork, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.or_eq_false_iff] at hx hr
  simp only [home, port, addr, mem_cells, east, south] at hp ⊢
  split_ifs <;> grind

private theorem owned_unique (s : Signals m w a) (even : w % 2 = 0) (hp : p ∈ cells m w)
    (hq : q ∈ cells m w) (hx : owned s p x) (hy : owned s q y)
    (eq : addr w p x = addr w q y) : p = q := by
  obtain ⟨hp', hb, hx'⟩ := owned_home s even hp hx
  obtain ⟨hq', hc, hy'⟩ := owned_home s even hq hy
  rw [hx', hy'] at eq
  obtain ⟨ha, hd⟩ := unique_addr hp' hq' hb hc eq
  have hlocal {u z : Pt} {i j : ℕ} (hu : u ∈ cells m w)
      (hi : owned s u i) (hj : owned s z j) (hl : j < 22)
      (he : home u i = home z j) (ht : port i = port j) : u = z := by
    have hj' : (j = 0 → s.v z.2 || fork z) ∧ (j = 3 → s.h z || decide (z.2 = 0)) := by
      unfold owned owns at hj
      grind
    rw [show home z j = z by unfold home; split_ifs <;> first | rfl | omega] at he
    rw [show port j = j by unfold port; split_ifs <;> omega] at ht
    subst z j
    rcases hi with h | ⟨rfl, h⟩ | ⟨rfl, _, h⟩ | ⟨rfl, h, hv⟩
    · unfold home; split_ifs <;> first | rfl | omega
    · have hh := hj'.2 rfl
      change (s.h (east u) || decide (u.2 + 1 = 0)) = true at hh
      simp [s.flow _ hu, h] at hh
    · have hh := hj'.1 rfl
      change (s.v u.2 || fork (south u)) = true at hh
      simp [fork, south, h] at hh
    · have hh := hj'.1 rfl
      change (s.v (u.2 + 1) || fork (east u)) = true at hh
      have heven : u.2 % 2 = 0 := by
        simp only [fork, Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.2
      simp [s.opposite _ heven, hv, fork, east, show (u.2 + 1) % 2 ≠ 0 by omega] at hh
  by_cases ly : y < 22
  · exact hlocal hp hx hy ly ha hd
  by_cases lx : x < 22
  · exact (hlocal hq hy hx lx ha.symm hd.symm).symm
  simp only [owned, owns, fork, Bool.and_eq_true, decide_eq_true_eq] at hx hy
  simp only [home, port, east, south, Prod.ext_iff] at ha hd ⊢
  split_ifs at ha hd <;> grind

private theorem tracks_props (s : Signals m w a) (hp : p ∈ cells m w) {e : Pt} (he : e ∈ pairs) :
    (tracks s p e).Nodup ∧ (∀ x ∈ tracks s p e, owned s p x) ∧
    (∀ f ∈ pairs, e ≠ f → ∀ x ∈ tracks s p e, x ∉ tracks s p f) :=
  track_ok _ _ _ _ _ _ (fun h => s.start p hp (of_decide_eq_true h)) e he

private theorem own_lt {s : Signals m w a} (h : owned s p x) : x < 25 := by
  rcases h with h | h | h | h <;> omega

private theorem paths_of_signals (hw : 2 ≤ w) (even : w % 2 = 0) (s : Signals m w a) :
    DisjointConnectingPathsFeasible (board m w a) := by
  let i := board m w a
  have wf : DisjointConnectingPaths.WellFormed i := valid hw even
  have spec (j : Fin i.2.2.length) := pair_mem.mp (List.get_mem i.2.2 j)
  choose pos hpos demand hdemand hd using spec
  let u (j : Fin i.2.2.length) : Fin i.1 := ⟨(i.2.2.get j).1, (wf.2.1 _ (i.2.2.get_mem j)).1⟩
  let v (j : Fin i.2.2.length) : Fin i.1 := ⟨(i.2.2.get j).2, (wf.2.1 _ (i.2.2.get_mem j)).2⟩
  have routed (j : Fin i.2.2.length) : ∃ r : (Graph i).Walk (u j) (v j),
      r.support.map Fin.val = (tracks s (pos j) (demand j)).map (addr w (pos j)) := by
    let p := pos j
    have step_ok {x y : ℕ} (h : (x, y) ∈ tile m w a p) :
        (addr w p x, addr w p y) ∈ i.2.1 := edge_mem.mpr ⟨p, hpos j, (x, y), h, rfl⟩
    have ch : (tracks s p (demand j)).IsChain (step (tile m w a p)) :=
      track_chain _ _ _ _ _ _ _ (right_ok s (hpos j)) _ (hdemand j)
    have ch' : ((tracks s p (demand j)).map (addr w p)).IsChain (step i.2.1) :=
      (List.isChain_map _).mpr (ch.imp fun _ _ h => h.imp step_ok step_ok)
    have shape' : (tracks s (pos j) (demand j)).map (addr w (pos j)) =
        (u j).val :: (((route (flag w a p) (s.v p.2) (s.h p) (decide (p.2 = 0))
          (decide (p.1 + 1 < m)) (fork p) (demand j)).map (addr w p)) ++ [(v j).val]) := by
      simp only [tracks, track, traceOf, List.map_cons, List.map_append, List.map_nil, u, v,
        ← hd j, move, p]
    rw [shape']
    apply walk_of_chain wf
    rw [← shape']
    exact ch'
  choose r hr using routed
  refine ⟨fun j => ⟨u j, v j, r j⟩, ?_, ?_⟩
  · intro j
    refine ⟨rfl, rfl, (SimpleGraph.Walk.isPath_def _).mpr (List.Nodup.of_map Fin.val ?_)⟩
    change ((r j).support.map Fin.val).Nodup
    rw [hr]
    obtain ⟨nd, h, _⟩ := tracks_props s (hpos j) (hdemand j)
    exact nd.map_on fun x hx y hy => addr_eq hw _ (own_lt (h x hx)) (own_lt (h y hy))
  · intro j k ne z hz hz'
    have hx := List.mem_map_of_mem (f := Fin.val) (show z ∈ (r j).support from hz)
    have hy := List.mem_map_of_mem (f := Fin.val) (show z ∈ (r k).support from hz')
    rw [hr] at hx hy
    obtain ⟨x, hx, hxz⟩ := List.mem_map.mp hx
    obtain ⟨y, hy, hyz⟩ := List.mem_map.mp hy
    obtain ⟨_, ha, hc⟩ := tracks_props s (hpos j) (hdemand j)
    have hb := (tracks_props s (hpos k) (hdemand k)).2.1
    have eq := hxz.trans hyz.symm
    have ep := owned_unique s even (hpos j) (hpos k) (ha x hx) (hb y hy) eq
    have ex : x = y := addr_eq hw _ (own_lt (ha x hx)) (own_lt (hb y hy)) (by rwa [ep] at eq)
    have de : demand j ≠ demand k := by
      intro h
      apply ne
      apply List.nodup_iff_injective_get.mp (show i.2.2.Nodup from pairs_nd hw)
      rw [← hd j, ← hd k, ep, h]
    exact hc _ (hdemand k) de x hx (by rwa [ep, ex])

/-! ### Necessary port use -/

-- We only need which path occupies a vertex and the fact that the path leaves any
-- set containing the source but not the target.
private structure Traffic (m w : ℕ) (a : Bits) where
  use : Pt → ℕ → ℕ → Prop
  exclusive : ∀ p ∈ cells m w, ∀ q ∈ cells m w, ∀ i j z, use p i z → use q j z → p = q ∧ i = j
  terminals : ∀ p ∈ cells m w, ∀ e ∈ pairs,
    use p e.1 (addr w p e.1) ∧ use p e.1 (addr w p e.2)
  leave : ∀ p ∈ cells m w, ∀ e ∈ pairs, ∀ S : ℕ → Prop, S (addr w p e.1) → ¬ S (addr w p e.2) →
    ∃ x y, S x ∧ ¬ S y ∧ step (board m w a).2.1 x y ∧ use p e.1 y

private theorem walk_leaves {i : DisjointConnectingPathsInstance} (S : ℕ → Prop)
    {u v : Fin i.1} (r : (Graph i).Walk u v) (hu : S u) (hv : ¬S v) :
    ∃ x y, S x ∧ ¬ S y ∧ step i.2.1 x y ∧ y ∈ r.support.map Fin.val := by
  induction r with
  | nil => exact (hv hu).elim
  | @cons u v z h r ih =>
    by_cases hh : S v
    · obtain ⟨x, y, hx, hy, he, hr⟩ := ih hh hv
      exact ⟨x, y, hx, hy, he, List.mem_cons_of_mem _ hr⟩
    · exact ⟨u, v, hu, hh, ((SimpleGraph.fromRel_adj _ _ _).mp h).2,
        List.mem_map_of_mem (List.mem_cons_of_mem _ r.start_mem_support)⟩

private theorem traffic_of_paths (hw : 2 ≤ w) (h : DisjointConnectingPathsFeasible (board m w a)) :
    Nonempty (Traffic m w a) := by
  obtain ⟨r, hr, dis⟩ := h
  let l := (board m w a).2.2
  let U : Pt → ℕ → ℕ → Prop := fun p t z => ∃ j : Fin l.length,
    l.get j = move w p (t, t + 1) ∧ (t, t + 1) ∈ pairs ∧ z ∈ (r j).2.2.support.map Fin.val
  have get (p : Pt) (hp : p ∈ cells m w) (e : Pt) (he : e ∈ pairs) :
      ∃ j : Fin l.length, l.get j = move w p (e.1, e.1 + 1) ∧ (e.1, e.1 + 1) ∈ pairs ∧
        (r j).1.val = addr w p e.1 ∧ (r j).2.1.val = addr w p e.2 := by
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp
      (show move w p e ∈ l from pair_mem.mpr ⟨p, hp, e, he, rfl⟩)
    have eq : (e.1, e.1 + 1) = e := Prod.ext rfl (ends _ he).2.2.2.symm
    refine ⟨j, by rwa [eq], by rwa [eq], ?_, ?_⟩
    · exact (hr j).1.trans (congrArg Prod.fst hj)
    · exact (hr j).2.1.trans (congrArg Prod.snd hj)
  refine ⟨⟨U, ?_, ?_, ?_⟩⟩
  · rintro p hp q hq t u z ⟨i, hi, he, hz⟩ ⟨j, hj, hf, hz'⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hz'
    have heq : y = x := Fin.ext hyx
    subst y
    have ij : i = j := Classical.byContradiction fun ne => dis i j ne hx hy
    subst j
    obtain ⟨pq, tu⟩ := pair_inj hw hp hq he hf (hi.symm.trans hj)
    exact ⟨pq, (Prod.mk.inj tu).1⟩
  · intro p hp e he
    obtain ⟨j, hj, hm, hs, ht⟩ := get p hp e he
    exact ⟨⟨j, hj, hm, hs ▸ List.mem_map_of_mem (r j).2.2.start_mem_support⟩,
      ⟨j, hj, hm, ht ▸ List.mem_map_of_mem (r j).2.2.end_mem_support⟩⟩
  · intro p hp e he S hs ht
    obtain ⟨j, hj, hm, hu, hv⟩ := get p hp e he
    obtain ⟨x, y, hx, hy, hxy, hm'⟩ := walk_leaves S (r j).2.2 (hu.symm ▸ hs) (hv.symm ▸ ht)
    exact ⟨x, y, hx, hy, hxy, j, hj, hm, hm'⟩

private def atPort (T : Traffic m w a) (p : Pt) (s x : ℕ) := T.use p s (addr w p x)
private def taken (T : Traffic m w a) (p : Pt) (x : ℕ) := atPort T p 4 x ∨ atPort T p 6 x

private theorem blocked (T : Traffic m w a) (hp : p ∈ cells m w) (hq : q ∈ cells m w)
    {s z : ℕ} (hs : 8 ≤ s) (h : T.use q s (addr w p z)) : ¬taken T p z := by
  rintro (h' | h') <;> have := (T.exclusive _ hp _ hq _ _ _ h' h).2 <;> omega

private theorem rim_term (T : Traffic m w a) (hp : p ∈ cells m w) {e : Pt} (he : e ∈ rim) :
    ∃ s, 8 ≤ s ∧ T.use p s (addr w p e.1) := by
  have test : ∀ u ∈ rim, ∃ f ∈ pairs, 8 ≤ f.1 ∧ (u.1 = f.1 ∨ u.1 = f.2) := by decide
  obtain ⟨f, hf, hs, h⟩ := test e he
  refine ⟨f.1, hs, ?_⟩
  rcases h with h | h <;> rw [h]
  · exact (T.terminals p hp f hf).1
  · exact (T.terminals p hp f hf).2

private theorem core_end (b : Bool) : ∀ e ∈ core b, e.1 < 22 ∧ e.2 < 22 := by
  cases b <;> decide

private theorem core_step (T : Traffic m w a) (hp : p ∈ cells m w) {s u v : ℕ}
    (hs : s = 4 ∨ s = 6) (hu : u < 22) (hu' : u < 8 ∨ 16 ≤ u)
    (h : step (board m w a).2.1 (addr w p u) v) (hv : T.use p s v) :
    ∃ k, step (core (flag w a p)) u k ∧ v = addr w p k := by
  rcases h with h | h
  · obtain ⟨q, hq, e, he, eq⟩ := edge_mem.mp h
    obtain ⟨rfl, heq⟩ := unique_addr hq hp (bounds he).2.1 hu (Prod.mk.inj eq).1
    rcases List.mem_append.mp (tile_sub he) with hc | hc
    · exact ⟨e.2, Or.inl (by rwa [← heq, Prod.mk.eta]), (Prod.mk.inj eq).2.symm⟩
    have ht : ∀ f ∈ rim, 8 ≤ f.1 ∧ f.1 < 16 := by decide
    have := ht e hc
    omega
  · obtain ⟨q, hq, e, he, eq⟩ := edge_mem.mp h
    rcases List.mem_append.mp (tile_sub he) with hc | hc
    · obtain ⟨rfl, heq⟩ := unique_addr hq hp ((core_end _ e hc).2) hu (Prod.mk.inj eq).2
      exact ⟨e.1, Or.inr (by rwa [← heq, Prod.mk.eta]), (Prod.mk.inj eq).1.symm⟩
    obtain ⟨t, ht, hit⟩ := rim_term T hq hc
    rw [(Prod.mk.inj eq).1] at hit
    have := (T.exclusive _ hp _ hq _ _ _ hv hit).2
    omega

-- A cut certificate gives the side containing the source and its possible exits,
-- ignoring the other pair's terminals. Each certificate below is checked on 18 edges.
private abbrev cut (b : Bool) (s t : ℕ) (side out : List ℕ) :=
  (s = 4 ∧ t = 6 ∨ s = 6 ∧ t = 4) ∧ s ∈ side ∧ s + 1 ∉ side ∧
  (∀ u ∈ side, u < 22 ∧ (u < 8 ∨ 16 ≤ u)) ∧
  ∀ e ∈ core b, (e.1 ∈ side → e.2 ∉ side → e.2 ∈ t :: (t + 1) :: out) ∧
               (e.2 ∈ side → e.1 ∉ side → e.1 ∈ t :: (t + 1) :: out)

private theorem cut_hit (T : Traffic m w a) (hp : p ∈ cells m w) {b : Bool}
    (hb : flag w a p = b) (s t : ℕ) (side out : List ℕ) (hc : cut b s t side out) :
    ∃ k ∈ out, atPort T p s k := by
  obtain ⟨ht, h1, h2, h3, h4⟩ := hc
  have he : (s, s + 1) ∈ pairs ∧ (t, t + 1) ∈ pairs ∧ s ≠ t ∧ s + 1 < 22 := by
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  let S := fun z => ∃ k ∈ side, addr w p k = z
  have hn : ¬ S (addr w p (s + 1)) := by
    rintro ⟨k, hk, eq⟩
    exact h2 ((unique_addr hp hp (h3 _ hk).1 he.2.2.2 eq).2 ▸ hk)
  obtain ⟨_, v, ⟨u, hu, rfl⟩, hv, hstep, hit⟩ := T.leave p hp _ he.1 S ⟨s, h1, rfl⟩ hn
  obtain ⟨k, hk, rfl⟩ := core_step T hp (by omega) (h3 u hu).1 (h3 u hu).2 hstep hit
  rw [hb] at hk
  have hnk : k ∉ side := fun hh => hv ⟨k, hh, rfl⟩
  have hm : k ∈ t :: (t + 1) :: out := by
    rcases hk with h | h
    · exact (h4 _ h).1 hu hnk
    · exact (h4 _ h).2 hu hnk
  have other := T.terminals p hp _ he.2.1
  simp only [List.mem_cons] at hm
  rcases hm with rfl | rfl | h
  · exact (he.2.2.1 (T.exclusive _ hp _ hp _ _ _ hit other.1).2).elim
  · exact (he.2.2.1 (T.exclusive _ hp _ hp _ _ _ hit other.2).2).elim
  · exact ⟨k, h, hit⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
-- Verify ten cut certificates and combine their restrictions by disjointness.
private theorem tile_rule (T : Traffic m w a) (hp : p ∈ cells m w) :
    (taken T p 0 ∨ taken T p 2) ∧
    (taken T p 3 ∨ taken T p 1 ∨ flag w a p = true ∧ taken T p 0) := by
  have dis (k : ℕ) (h : atPort T p 4 k) (g : atPort T p 6 k) : False := by
    have := (T.exclusive _ hp _ hp _ _ _ h g).2
    contradiction
  unfold taken
  cases hb : flag w a p
  · have hit := cut_hit T hp hb
    have c1 := hit 4 6 [3, 4, 16, 19] [0, 2, 20] (by decide)
    have c2 := hit 6 4 [3, 6, 16, 19] [0, 2, 20] (by decide)
    have c3 := hit 4 6 [4] [1, 3, 19] (by decide)
    have c4 := hit 4 6 [0, 2, 4, 16, 18, 19, 20] [1, 3, 17] (by decide)
    have c5 := hit 4 6 [2, 4, 18, 19] [1, 3, 20] (by decide)
    have c6 := hit 6 4 [0, 3, 6, 16] [19, 17, 20] (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_and_right,
      exists_or, exists_eq_left] at c1 c2 c3 c4 c5 c6
    grind
  · have hit := cut_hit T hp hb
    have c1 := hit 4 6 [3, 4, 16, 19, 20] [0, 2] (by decide)
    have c2 := hit 4 6 [4] [0, 1, 3, 16] (by decide)
    have c3 := hit 4 6 [2, 4, 16, 18, 19, 20] [0, 1, 3, 21] (by decide)
    have c4 := hit 6 4 [6] [16, 21] (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_and_right,
      exists_or, exists_eq_left] at c1 c2 c3 c4
    grind

private theorem relay_hit (T : Traffic m w a) (hp : p ∈ cells m w) (s : ℕ)
    (hs : (s, s + 1) ∈ pairs) (hl : 8 ≤ s) :
    ∃ k, (s, k) ∈ relays m w p ∧ atPort T p s k := by
  have ht := ends _ hs
  have hu : s < 16 := by simp [pairs] at hs; omega
  have hn : addr w p (s + 1) ≠ addr w p s := fun eq =>
    Nat.succ_ne_self _ (unique_addr hp hp ht.2.2.1 ht.2.1 eq).2
  obtain ⟨_, z, rfl, _, h, hz⟩ := T.leave p hp _ hs (· = addr w p s) rfl hn
  have hr (b : Bool) : ∀ e ∈ core b, e.1 < 8 ∨ 16 ≤ e.1 := by cases b <;> decide
  have hb : ∀ e ∈ rim, e.2 ≠ s := by
    simp [pairs] at hs
    simp [rim]; omega
  have hc (b : Bool) : ∀ e ∈ core b, e.2 < 8 ∨ 16 ≤ e.2 := by cases b <;> decide
  rcases h with h | h
  · obtain ⟨q, hq, e, he, eq⟩ := edge_mem.mp h
    obtain ⟨rfl, es⟩ := unique_addr hp hq ht.2.1 (bounds he).2.1 (Prod.mk.inj eq).1.symm
    refine ⟨e.2, ?_, ?_⟩
    · change s = e.1 at es
      rw [es, Prod.mk.eta]
      exact (List.mem_append.mp he).resolve_left fun hh => by have := hr _ e hh; omega
    · rwa [atPort, (Prod.mk.inj eq).2]
  · obtain ⟨q, hq, e, he, eq⟩ := edge_mem.mp h
    have es := (private_addr hp hq ht.1 ht.2.1 (bounds he).2.2.1 (Prod.mk.inj eq).2.symm).2
    rcases List.mem_append.mp (tile_sub he) with h | h
    · have := hc _ e h; omega
    exact (hb e h es.symm).elim

private theorem relay_rule (T : Traffic m w a) (hp : p ∈ cells m w) :
    (taken T p 1 → p.2 + 1 < w ∧ ¬taken T (east p) 3) ∧
    (p.2 = 0 → ¬taken T p 3) ∧
    (p.1 + 1 < m → taken T (south p) 0 → ¬taken T p 2) ∧
    (fork p → east p ∈ cells m w → taken T p 0 → ¬taken T (east p) 0) := by
  obtain ⟨x, hx, ux⟩ := relay_hit T hp 8 (by decide) (by decide)
  obtain ⟨y, hy, uy⟩ := relay_hit T hp 10 (by decide) (by decide)
  obtain ⟨z, hz, uz⟩ := relay_hit T hp 12 (by decide) (by decide)
  obtain ⟨t, ht, ut⟩ := relay_hit T hp 14 (by decide) (by decide)
  have branch (b : Prop) [Decidable b] (e : Pt) (l r : Edges) :
      e ∈ (if b then l else r) ↔ (b ∧ e ∈ l) ∨ (¬b ∧ e ∈ r) := by
    by_cases h : b <;> simp [h]
  simp [relays, frame, branch] at hx hy hz ht
  obtain ⟨hi, hc⟩ := mem_cells.mp hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hn : x ≠ 1 := by rintro rfl; exact blocked T hp hp (by decide : 8 ≤ 8) ux h
    obtain ⟨rfl, hr⟩ : x = 22 ∧ p.2 + 1 < w := by grind
    exact ⟨hr, blocked T (p := east p) (z := 3) (mem_cells.mpr ⟨hi, hr⟩) hp (by decide : 8 ≤ 8) ux⟩
  · intro h
    have he : y = 3 := by grind
    subst y
    exact blocked T hp hp (by decide : 8 ≤ 10) uy
  · intro hd h
    have he : z = 2 ∨ z = 23 := by grind
    rcases he with rfl | rfl
    · exact blocked T hp hp (by decide : 8 ≤ 12) uz
    · exact (blocked T (p := south p) (z := 0) (mem_cells.mpr ⟨hd, hc⟩) hp
        (by decide : 8 ≤ 12) uz h).elim
  · intro hf he h
    have ht' : t = 0 ∨ t = 24 := by grind
    rcases ht' with rfl | rfl
    · exact (blocked T hp hp (by decide : 8 ≤ 14) ut h).elim
    · exact blocked T (z := 0) he hp (by decide : 8 ≤ 14) ut

/-! ### Reading and writing the signals -/

-- If neither horizontal port can be used, the only way through is a true
-- incidence at the north port. Otherwise a path using the east port excludes
-- west at the next tile. The final tile cannot use east, so this search stops.
private theorem row_hit (T : Traffic m w a) (hw : 0 < w) (i : ℕ) (hi : i < m) :
    ∃ j < w, flag w a (i, j) = true ∧ taken T (i, j) 0 := by
  by_contra no
  have pass (j : ℕ) (hj : j < w) : taken T (i, j) 1 := by
    induction j with
    | zero =>
      have hp : (i, 0) ∈ cells m w := mem_cells.mpr ⟨hi, hw⟩
      exact ((tile_rule T hp).2.resolve_left ((relay_rule T hp).2.1 rfl)).resolve_right
        (fun h => no ⟨0, hj, h⟩)
    | succ j ih =>
      have hp : (i, j) ∈ cells m w := mem_cells.mpr ⟨hi, by omega⟩
      have hq : (i, j + 1) ∈ cells m w := mem_cells.mpr ⟨hi, hj⟩
      have hn := ((relay_rule T hp).1 (ih (by omega))).2
      exact ((tile_rule T hq).2.resolve_left hn).resolve_right (fun h => no ⟨j + 1, hj, h⟩)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  have hp : (i, j) ∈ cells m (j + 1) := mem_cells.mpr ⟨hi, by simp⟩
  exact (Nat.lt_irrefl _) ((relay_rule T hp).1 (pass j (by omega))).1

-- North use propagates upward. The relay between the two top ports permits
-- at most one polarity to reach the top, giving a consistent assignment.
private theorem column_hit (T : Traffic m w a) {i j : ℕ} (hi : i < m) (hj : j < w)
    (h : taken T (i, j) 0) : taken T (0, j) 0 := by
  induction i with
  | zero => exact h
  | succ i ih =>
    have hp : (i, j) ∈ cells m w := mem_cells.mpr ⟨by omega, hj⟩
    exact ih (by omega) ((tile_rule T hp).1.resolve_right ((relay_rule T hp).2.2.1 hi h))

open Cslib.Complexity.DenseSAT

private theorem read_assignment {n : ℕ} {φ : CNF} (hn : 0 < n)
    (hc : ∀ c ∈ φ, c.length ≤ n)
    (T : Traffic φ.length (2 * n) (paddedBits n φ)) : ∃ A, cnfSat φ A := by
  classical
  refine ⟨List.ofFn (fun k : Fin n => decide (taken T (0, 2 * k.val) 0)), ?_⟩
  intro c h
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp h
  obtain ⟨j, hj, lit, ht⟩ := row_hit T (by omega) i i.isLt
  have hl := (getD_paddedBits hc i.isLt hj).mp lit
  have top := column_hit T i.isLt hj ht
  refine ⟨j / 2, decide (j % 2 = 0), hl, ?_⟩
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_ofFn]
  simp only [Option.some.injEq]
  by_cases even : j % 2 = 0
  · simp [even, show 2 * (j / 2) = j by omega, top]
  · have hp : (0, 2 * (j / 2)) ∈ cells φ.length (2 * n) :=
      mem_cells.mpr ⟨by have := i.isLt; omega, by omega⟩
    have eq : east (0, 2 * (j / 2)) = (0, j) := Prod.ext rfl (by dsimp [east]; omega)
    have hq : east (0, 2 * (j / 2)) ∈ cells φ.length (2 * n) := by
      rw [eq]; exact mem_cells.mpr ⟨by have := i.isLt; omega, hj⟩
    have neg : ¬taken T (0, 2 * (j / 2)) 0 := fun ha =>
      (relay_rule T hp).2.2.2 (by simp [fork]) hq ha (by rwa [eq])
    simp [even, neg]

private theorem send_assignment {n : ℕ} {φ : CNF} (hc : ∀ c ∈ φ, c.length ≤ n)
    {A : Bits} (hA : cnfSat φ A) : Nonempty (Signals φ.length (2 * n) (paddedBits n φ)) := by
  classical
  let v := fun k : ℕ => decide (A.getD (k / 2) false = decide (k % 2 = 0))
  let f := flag (2 * n) (paddedBits n φ)
  let seen := fun p : Pt => ∃ j < p.2, f (p.1, j) = true ∧ v j = true
  refine ⟨⟨v, fun p => decide (seen p), ?_, ?_, ?_, ?_⟩⟩
  · intro p _ h
    simp [seen, h]
  · intro p _
    rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    change (∃ j < p.2 + 1, f (p.1, j) = true ∧ v j = true) ↔ seen p ∨ f p = true ∧ v p.2 = true
    constructor
    · rintro ⟨j, hj, h⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hl | rfl
      · exact Or.inl ⟨j, hl, h⟩
      exact Or.inr h
    · rintro (⟨j, hj, h⟩ | h)
      · exact ⟨j, by omega, h⟩
      exact ⟨p.2, by omega, h⟩
  · intro p hp last
    obtain ⟨hi, hj⟩ := mem_cells.mp hp
    have hmem := List.getElem_mem (l := φ) hi
    obtain ⟨j, b, hj', hb⟩ := hA _ hmem
    have hjn : j < n := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj').choose (hc _ hmem)
    let k := if b then 2 * j else 2 * j + 1
    have hk : k < 2 * n := by unfold k; split <;> omega
    have hd : k / 2 = j := by unfold k; split <;> omega
    have he : decide (k % 2 = 0) = b := by cases b <;> simp [k]
    apply decide_eq_true
    refine ⟨k, show k < p.2 + 1 by omega, ?_, ?_⟩
    · exact (getD_paddedBits hc hi hk).mpr (by rwa [hd, he])
    · simp [v, hd, he, List.getD_eq_getElem?_getD, hb]
  · intro k hk
    simp [v, hk, show (k + 1) / 2 = k / 2 by omega, show (k + 1) % 2 ≠ 0 by omega]

private theorem board_correct {n : ℕ} {φ : CNF} (hn : 0 < n) (hc : ∀ c ∈ φ, c.length ≤ n) :
    (∃ A, cnfSat φ A) ↔ DisjointConnectingPathsFeasible
      (board φ.length (2 * n) (paddedBits n φ)) := by
  constructor
  · rintro ⟨A, hA⟩
    obtain ⟨s⟩ := send_assignment hc hA
    exact paths_of_signals (by omega) (by omega) s
  · intro h
    obtain ⟨T⟩ := traffic_of_paths (by omega) h
    exact read_assignment hn hc T

/-! ### Polynomial-time generation -/

open StreamScan PolyRaw

-- Split off one unary header of the padded formula. Only true bits preceding
-- the first false belong to the header; everything after it is payload.
private def prefixStep (live b : Bool) : Bool × Bits :=
  (live && b, if live && b then [true] else [])
private def restStep (live b : Bool) : Bool × Bits :=
  (live && b, if live then [] else [b])
private def header := scan prefixStep (fun _ => []) true
private def rest := scan restStep (fun _ => []) true
private def emit (x : Bits) :=
  board (header (rest x)).length (header x ++ header x).length (rest (rest x))

private theorem unary (n : ℕ) (x : Bits) :
    header (List.replicate n true ++ false :: x) = List.replicate n true ∧
    rest (List.replicate n true ++ false :: x) = x := by
  have dead (y : Bits) : scan prefixStep (fun _ => []) false y = [] ∧
      scan restStep (fun _ => []) false y = y := by
    induction y with
    | nil => exact ⟨rfl, rfl⟩
    | cons b y ih => simp [scan, prefixStep, restStep, ih.1, ih.2]
  induction n with
  | zero => exact dead x
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    exact ⟨congrArg (true :: ·) ih.1, ih.2⟩

private theorem read_bit : PolyRaw (fun p : Bits × ℕ => p.1.getD p.2 false) := by
  refine (PolyRaw.dropTakeOne.comp (PolyRaw.of_bits (FrameLoop.polyHead polyId))).congr ?_
  rintro ⟨x, k⟩
  dsimp only
  by_cases h : k < x.length
  · rw [List.take_one_drop_eq_of_lt_length h, List.getD_eq_getElem _ _ h]; rfl
  · rw [List.drop_eq_nil_of_le (by omega), List.getD_eq_default _ _ (by omega)]; rfl

section
variable {α : Type} [BitstringEncoding α] {M W : α → ℕ} {P : α → ℕ × ℕ} {A : α → List Bool}

private theorem poly_tile (hm : PolyRaw M) (hw : PolyRaw W) (ha : PolyRaw A) (hp : PolyRaw P) :
    PolyRaw (fun z => tile (M z) (W z) (A z) (P z)) := by
  have hi := hp.comp PolyRaw.fst
  have hj := hp.comp PolyRaw.snd
  have hbit := (ha.pair ((hi.natMul hw).natAdd hj)).comp read_bit
  have hc : PolyRaw (fun z => core (flag (W z) (A z) (P z))) := by
    unfold core flag
    exact append (const _) (PolyRaw.ite hbit (const _) (const _))
  have hr := ((hj.comp succ).pair hw).comp natLt
  have hl := (hj.pair (const 0)).comp natEq
  have hd := ((hi.comp succ).pair hm).comp natLt
  have hmod : PolyRaw (fun z => (P z).2 % 2) :=
    (hj.pair (const 2)).comp BinaryNatArith.natMod_raw
  have ht : PolyRaw (fun z => fork (P z)) := boolOp (· && ·)
    ((hi.pair (const 0)).comp natEq) ((hmod.pair (const 0)).comp natEq)
  exact append hc (append (append (append (append (const _)
    (PolyRaw.ite hr (const _) (const _))) (PolyRaw.ite hl (const _) (const _)))
    (PolyRaw.ite hd (const _) (const _))) (PolyRaw.ite ht (const _) (const _)))

private theorem poly_addr (hw : PolyRaw W) (hp : PolyRaw P) {K : α → ℕ} (hk : PolyRaw K) :
    PolyRaw (fun z => addr (W z) (P z) (K z)) := by
  have hi := hp.comp PolyRaw.fst
  have hj := hp.comp PolyRaw.snd
  have he := (const 22).natMul ((hi.natMul hw).natAdd (hj.comp succ))
  have hs := (const 22).natMul (((hi.comp succ).natMul hw).natAdd hj)
  have hb := (const 22).natMul ((hi.natMul hw).natAdd hj)
  have eq (k : ℕ) := (hk.pair (const k)).comp natEq
  simpa only [decide_eq_true_eq, addr, base, east, south] using
    (PolyRaw.ite (eq 22) (he.natAdd (const 3)) (PolyRaw.ite (eq 23) hs
      (PolyRaw.ite (eq 24) he (hb.natAdd hk))))

private theorem poly_move (hw : PolyRaw W) (hp : PolyRaw P) {E : α → Edges} (he : PolyRaw E) :
    PolyRaw (fun z => (E z).map (move (W z) (P z))) := by
  refine listMap (f := fun z => move (W z) (P z)) he ?_
  exact pair (poly_addr (fst.comp hw) (fst.comp hp) (snd.comp fst))
    (poly_addr (fst.comp hw) (fst.comp hp) (snd.comp snd))

private theorem poly_board {H L : α → Bits} (hh : PolyRaw H) (hl : PolyRaw L) (ha : PolyRaw A) :
    PolyRaw (fun z => board (H z).length (L z).length (A z)) := by
  have hm := hh.comp PolyRaw.length
  have hw := hl.comp PolyRaw.length
  have hc : PolyRaw (fun z => cells (H z).length (L z).length) := by
    refine listFlatMap (f := fun z i => (List.range (L z).length).map (fun c => (i, c)))
      (hh.comp rangeLength) ?_
    exact listMap (f := fun (z : α × ℕ) (c : ℕ) => (z.2, c)) (fst.comp (hl.comp rangeLength))
      ((fst.comp snd).pair snd)
  refine pair ((const 22).natMul (hm.natMul hw)) (pair ?_ ?_)
  · refine listFlatMap (f := fun z p => (tile (H z).length (L z).length (A z) p).map
      (move (L z).length p)) hc ?_
    exact poly_move (fst.comp hw) snd (poly_tile (fst.comp hm) (fst.comp hw) (fst.comp ha) snd)
  · refine listFlatMap (f := fun z p => pairs.map (move (L z).length p)) hc ?_
    exact poly_move (fst.comp hw) snd (const _)

end

private theorem poly_emit : IsPolyTime emit := by
  have hh : PolyRaw header := of_bits (polyScan _ _ _)
  have hr : PolyRaw rest := of_bits (polyScan _ _ _)
  exact (poly_board (hr.comp hh) (hh.append hh) (hr.comp hr)).isPolyTime

private theorem correct (x : Bits) :
    denseSatDec x = disjointConnectingPathsPlanarDec (bitEncode (emit (padDense x))) := by
  classical
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, disjointConnectingPathsPlanarDec, bitDecode_bitEncode, decide_eq_true_eq]
  change (∃ A, cnfSat (decodeCNF x) A) ↔ _
  by_cases h : decodeCNF x = []
  · have he : emit (padDense x) = (0, [], []) := by
      rw [show padDense x = [] by simp [padDense, h]]
      rfl
    rw [he, h]
    have hw : DisjointConnectingPaths.WellFormed (0, [], []) := by
      simp [DisjointConnectingPaths.WellFormed]
    exact ⟨fun _ => ⟨⟨hw, Or.inl (by rintro ⟨i⟩; exact Fin.elim0 i)⟩,
      Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩, fun _ => ⟨[], by simp [cnfSat]⟩⟩
  obtain ⟨_, hn⟩ := decodeCNF_nonempty_length (w := x) (by simp [h])
  have he : emit (padDense x) = board (decodeCNF x).length (2 * (x.length / 2))
      (paddedBits (x.length / 2) (decodeCNF x)) := by
    simp only [padDense, List.isEmpty_iff, h, ↓reduceIte, emit, (unary _ _).1, (unary _ _).2,
      List.length_append, List.length_replicate, two_mul]
  rw [he, board_correct hn (decodeCNF_clause_length_le x)]
  exact ⟨fun g => ⟨⟨valid (by omega) (by omega), planar (by omega)⟩, g⟩, And.right⟩

/-- **SAT reduces to DISJOINT CONNECTING PATHS for planar graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND40], comment; Lynch (1975). -/
public theorem satDec_polyManyOneRed_disjointConnectingPathsPlanar :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec disjointConnectingPathsPlanarDec :=
  (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    SatVerifier.Machine.satDec_mem_NP).trans
    ⟨fun x => bitEncode (emit (padDense x)), (isPolyTime_padDense.comp poly_emit).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, correct⟩

end MetaMathlibExt.Complexity.NPComplete.DisjointConnectingPathsPlanar
