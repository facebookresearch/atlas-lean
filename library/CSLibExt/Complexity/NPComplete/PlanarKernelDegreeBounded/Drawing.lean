/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.Tiles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Drawing a rectangular array of kernel circuits

The four ports are the only points of a cell on its sides. The four extra
vertices for the boundary attachments lie strictly inside the square. Thus each
horizontal or vertical link runs across an empty gap between squares.
The integer tables certify the intersections within each cell, even
with both boundary attachments present.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.PlanarKernelDegreeBounded

open SimpleGraph SimpleGraph.PlanarGrid
open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung
  (segment_comm segment_sep segment_share)
open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung renaming ori' → turn

namespace Tile

/-- All possible local connections as geometric edges. The two
directions of the top boundary pair use a single segment. -/
def wires (k : ℕ) : List Arc :=
  core k ++ [(36, 0), (37, 38), (38, 39), (39, 37), (37, 35)]

private def orient (a b c : Site) :=
  (b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2)

private def proper (k : ℕ) (e f : Arc) : Bool :=
  let a := site k e.1
  let b := site k e.2
  let c := site k f.1
  let d := site k f.2
  if e.1 == f.1 || e.2 == f.1 then orient a b d != 0
  else if e.1 == f.2 || e.2 == f.2 then orient a b c != 0
  else decide (0 < orient a b c * orient a b d) || decide (0 < orient c d a * orient c d b)

private def pairs (k : ℕ) : List Arc → Bool
  | [] => true
  | e :: l => l.all (proper k e) && pairs k l

private def layout (k : ℕ) : Bool :=
  (points k).length == 40 && decide (points k).Nodup &&
  site k 0 == (0,-2424000) && site k 1 == (-2424000,0) &&
  site k 25 == (0,2424000) && site k 35 == (2424000,0) &&
  ((List.range 40).all fun i => i < 2 || i == 25 || i == 35 ||
    decide (|((site k i).1)| < 2424000 ∧ |((site k i).2)| < 2424000)) &&
  pairs k (wires k)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
-- Check the absent tile's coordinates and all unordered wire pairs by reduction.
private theorem checked0 : layout 0 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
-- Check the positive tile's coordinates and all unordered wire pairs by reduction.
private theorem checked1 : layout 1 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
-- Check the negative tile's coordinates and all unordered wire pairs by reduction.
private theorem checked2 : layout 2 = true := by decide +kernel

private theorem layout_ok (k : ℕ) : layout k = true := by
  by_cases e : k = 1
  · rw [e]; exact checked1
  by_cases f : k = 2
  · rw [f]; exact checked2
  have a : points k = points 0 := by simp [points, select, e, f]
  have b : core k = core 0 := by simp [core, select, e, f]
  have g : site k = site 0 := by funext i; simp [site, a]
  have h : proper k = proper 0 := by unfold proper; rw [g]
  have m (l : List Arc) : pairs k l = pairs 0 l := by
    induction l with
    | nil => rfl
    | cons u l ih => rw [pairs, pairs, h, ih]
  unfold layout
  rw [a, g, m, wires, b]
  exact checked0

private theorem facts (k : ℕ) :
    (points k).length = 40 ∧ (points k).Nodup ∧ site k 0 = (0,-2424000) ∧
    site k 1 = (-2424000,0) ∧ site k 25 = (0,2424000) ∧ site k 35 = (2424000,0) ∧
    (∀ i < 40, i < 2 ∨ i = 25 ∨ i = 35 ∨
      |(site k i).1| < 2424000 ∧ |(site k i).2| < 2424000) ∧ pairs k (wires k) = true := by
  have h := layout_ok k
  simp only [layout, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, List.mem_range] at h
  simpa only [and_assoc, or_assoc] using h

/-- The ports 0, 1, 25 and 35 lie at the north, west, south and east
side midpoints respectively, taking increasing second coordinate as south. -/
theorem ports_at (k : ℕ) : site k 0 = (0,-2424000) ∧ site k 1 = (-2424000,0) ∧
    site k 25 = (0,2424000) ∧ site k 35 = (2424000,0) := by
  obtain ⟨_, _, h, i, j, m, _⟩ := facts k
  exact ⟨h, i, j, m⟩

/-- The forty local points are distinct. -/
theorem site_inj (k : ℕ) {i j : ℕ} (hi : i < 40) (hj : j < 40)
    (h : site k i = site k j) : i = j := by
  obtain ⟨hl, hn, _⟩ := facts k
  have a : i < (points k).length := by omega
  have b : j < (points k).length := by omega
  rw [site, site, List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b] at h
  exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hn)
    (a₁ := ⟨i, a⟩) (a₂ := ⟨j, b⟩) h)

end Tile

/-- Grid centers in one coordinate have pitch six million. -/
def center (i : ℕ) : ℝ := 6000000 * (i : ℝ)

/-- Translate a slot of a tile to the specified row and column. -/
def place (r c k i : ℕ) : Point :=
  (center c + (Tile.site k i).1, center r + (Tile.site k i).2)

private def Safe (a b c d : Point) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨
    ∀ z ∈ Segment a b, z ∈ Segment c d → (z = a ∨ z = b) ∧ (z = c ∨ z = d)

variable {a b u v z : Point}

private theorem Safe.symm (h : Safe a b u v) : Safe u v a b := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  exact .inr (.inr fun z hz hw => (h z hw hz).symm)

private theorem Safe.flip (h : Safe a b u v) : Safe a b v u := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inl ⟨rfl, rfl⟩
  refine .inr (.inr fun z hz hw => ?_)
  rw [segment_comm] at hw
  exact ⟨(h z hz hw).1, (h z hz hw).2.symm⟩

private theorem safe_share (e : a = u ∨ b = u) (h : turn a b v ≠ 0) : Safe a b u v := by
  refine .inr (.inr fun z hz hw => ?_)
  rcases e with rfl | rfl
  · have eq : z = a := segment_share _ _ _ h ⟨hz, hw⟩
    exact ⟨.inl eq, .inl eq⟩
  rw [segment_comm] at hz
  have t : turn b a v ≠ 0 := by
    rw [turn_swap, turn_rot b v a, turn_rot v a b]
    exact neg_ne_zero.mpr h
  have eq : z = b := segment_share _ _ _ t ⟨hz, hw⟩
  exact ⟨.inr eq, .inl eq⟩

private theorem safe_sep (h : 0 < turn a b u * turn a b v) : Safe a b u v :=
  .inr (.inr fun _ hz hw => False.elim (segment_sep _ _ _ _ h ⟨hz, hw⟩))

namespace Tile

private theorem turn_place (r c k i j l : ℕ) :
    turn (place r c k i) (place r c k j) (place r c k l) =
      (orient (site k i) (site k j) (site k l) : ℝ) := by
  simp only [turn, place, orient, Int.cast_sub, Int.cast_mul]
  ring

private theorem proper_safe {k : ℕ} {e f : Arc} (r c : ℕ) (h : proper k e f = true) :
    Safe (place r c k e.1) (place r c k e.2) (place r c k f.1) (place r c k f.2) := by
  simp only [proper, Bool.or_eq_true, beq_iff_eq] at h
  split at h
  · rename_i he
    apply safe_share (he.imp (congrArg _) (congrArg _))
    rw [turn_place]
    exact_mod_cast bne_iff_ne.mp h
  split at h
  · rename_i he
    apply Safe.flip
    apply safe_share (he.imp (congrArg _) (congrArg _))
    rw [turn_place]
    exact_mod_cast bne_iff_ne.mp h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · apply safe_sep
    rw [turn_place, turn_place]
    exact_mod_cast h
  apply Safe.symm
  apply safe_sep
  rw [turn_place, turn_place]
  exact_mod_cast h

private theorem pairs_safe {k : ℕ} {e f : Arc} (r c : ℕ) {l : List Arc}
    (h : pairs k l = true) (he : e ∈ l) (hf : f ∈ l) :
    Safe (place r c k e.1) (place r c k e.2) (place r c k f.1) (place r c k f.2) := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    simp only [pairs, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.mp he with rfl | h1 <;> rcases List.mem_cons.mp hf with rfl | h2
    · exact .inl ⟨rfl, rfl⟩
    · exact proper_safe _ _ (h.1 _ h2)
    · exact (proper_safe _ _ (h.1 _ h1)).symm
    exact ih h.2 h1 h2

private theorem bounds {k : ℕ} {e : Arc} (h : e ∈ wires k) : e.1 < 40 ∧ e.2 < 40 := by
  simp only [wires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | rfl | rfl | rfl | rfl | rfl
  · have := earlier h
    omega
  all_goals decide

end Tile

private def Box (i : ℕ) (x : ℝ) : Prop :=
  center i - 2424000 ≤ x ∧ x ≤ center i + 2424000

private def Gap (i : ℕ) (x : ℝ) : Prop :=
  center i + 2424000 ≤ x ∧ x ≤ center (i+1) - 2424000

private def Side (i j : ℕ) (x y : ℝ) : Prop :=
  Box i x ∧ (x = center i - 2424000 ∨ x = center i + 2424000 → y = center j)

private def Cell (r c : ℕ) (a : Point) : Prop :=
  Side c r a.1 a.2 ∧ Side r c a.2 a.1

private theorem cell_place (r c k : ℕ) {i : ℕ} (hi : i < 40) : Cell r c (place r c k i) := by
  obtain ⟨_, _, h, j, m, n, w, _⟩ := Tile.facts k
  rcases w i hi with e | rfl | rfl | ⟨hx, hy⟩
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals simp [Cell, Side, Box, place, h, j]
    all_goals linarith
  · simp [Cell, Side, Box, place, m]; constructor
    all_goals linarith
  · simp [Cell, Side, Box, place, n]; constructor
    all_goals linarith
  have x : |((Tile.site k i).1 : ℝ)| < 2424000 := by exact_mod_cast hx
  have y : |((Tile.site k i).2 : ℝ)| < 2424000 := by exact_mod_cast hy
  rw [abs_lt] at x y
  simp only [Cell, Side, Box, place]
  refine ⟨⟨⟨by linarith, by linarith⟩, ?_⟩, ⟨⟨by linarith, by linarith⟩, ?_⟩⟩ <;>
    rintro (e | e) <;> linarith

variable {r c s d i j k : ℕ} {x : ℝ}

private theorem pitch (h : i < j) : center i + 6000000 ≤ center j := by
  have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  unfold center
  linarith

private theorem box_unique (h : Box i x) (g : Box j x) : i = j := by
  rcases lt_trichotomy i j with e | e | e
  · linarith [pitch e, h.2, g.1]
  · exact e
  linarith [pitch e, g.2, h.1]

private theorem gap_unique (h : Gap i x) (g : Gap j x) : i = j := by
  have e (u : ℕ) : center (u+1) = center u + 6000000 := by simp [center]; ring
  rcases lt_trichotomy i j with b | b | b
  · linarith [pitch b, e i, h.2, g.1]
  · exact b
  linarith [pitch b, e j, g.2, h.1]

private theorem gap_side (h : Box i x) (g : Gap j x) :
    (x = center i - 2424000 ∨ x = center i + 2424000) ∧
    (x = center j + 2424000 ∨ x = center (j+1) - 2424000) := by
  rcases le_or_gt i j with b | b
  · have e : center i ≤ center j := by unfold center; gcongr
    exact ⟨.inr (by linarith [h.2, g.1]), .inl (by linarith [h.2, g.1])⟩
  have e : center (j+1) ≤ center i := by
    have := Nat.succ_le_of_lt b
    unfold center
    gcongr
  exact ⟨.inl (by linarith [h.1, g.2]), .inr (by linarith [h.1, g.2])⟩

private theorem center_box (i : ℕ) : Box i (center i) := ⟨by linarith, by linarith⟩

private theorem center_gap (h : Gap i (center j)) : False := by
  rcases (gap_side (center_box _) h).1 with e | e <;> linarith

/-- With one fixed mode per grid cell, equality of translated points at
slots below 40 forces equality of rows, columns, and slots. -/
theorem place_inj (m : ℕ → ℕ → ℕ) (hi : i < 40) (hj : j < 40)
    (e : place r c (m r c) i = place s d (m s d) j) : r = s ∧ c = d ∧ i = j := by
  have h := cell_place r c (m r c) hi
  have g := cell_place s d (m s d) hj
  rw [e] at h
  obtain rfl := box_unique h.1.1 g.1.1
  obtain rfl := box_unique h.2.1 g.2.1
  refine ⟨rfl, rfl, Tile.site_inj (m r c) hi hj ?_⟩
  simpa [place, Prod.ext_iff] using e

private theorem between {l h a b x t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (he : x = a + t * (b - a)) (ha : l ≤ a ∧ a ≤ h) (hb : l ≤ b ∧ b ≤ h) :
    l ≤ x ∧ x ≤ h := by
  constructor
  · linarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ha.1),
      mul_nonneg ht (sub_nonneg.mpr hb.1)]
  linarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ha.2),
    mul_nonneg ht (sub_nonneg.mpr hb.2)]

private theorem side_hit {l h a b x t : ℝ} (ht : 0 < t) (hu : t < 1)
    (he : x = a + t * (b - a)) (ha : l ≤ a ∧ a ≤ h) (hb : l ≤ b ∧ b ≤ h)
    (e : x = l ∨ x = h) : x = a ∧ x = b := by
  have tu := sub_pos.mpr hu
  rcases e with rfl | rfl
  · have h₁ := mul_nonneg tu.le (sub_nonneg.mpr ha.1)
    have h₂ := mul_nonneg ht.le (sub_nonneg.mpr hb.1)
    exact ⟨ha.1.eq_or_lt.resolve_right fun lt => by linarith [mul_pos tu (sub_pos.mpr lt)],
      hb.1.eq_or_lt.resolve_right fun lt => by linarith [mul_pos ht (sub_pos.mpr lt)]⟩
  have h₁ := mul_nonneg tu.le (sub_nonneg.mpr ha.2)
  have h₂ := mul_nonneg ht.le (sub_nonneg.mpr hb.2)
  exact ⟨(ha.2.eq_or_lt.resolve_right fun lt => by linarith [mul_pos tu (sub_pos.mpr lt)]).symm,
    (hb.2.eq_or_lt.resolve_right fun lt => by linarith [mul_pos ht (sub_pos.mpr lt)]).symm⟩

private theorem box_of_segment (ha : Cell r c a) (hb : Cell r c b) (hz : z ∈ Segment a b) :
    Box c z.1 ∧ Box r z.2 := by
  obtain ⟨t, ht, hu, hx, hy⟩ := hz
  exact ⟨between ht hu hx ha.1.1 hb.1.1, between ht hu hy ha.2.1 hb.2.1⟩

private theorem hit_endpoint (ha : Cell r c a) (hb : Cell r c b) (hz : z ∈ Segment a b)
    (hg : Gap j z.1 ∨ Gap j z.2) : z = a ∨ z = b := by
  have ⟨hx, hy⟩ := box_of_segment ha hb hz
  obtain ⟨t, ht, hu, ex, ey⟩ := hz
  rcases ht.eq_or_lt with e | ht
  · subst t; exact .inl (Prod.ext (by simpa using ex) (by simpa using ey))
  rcases hu.eq_or_lt with e | hu
  · subst t; exact .inr (Prod.ext (by simpa using ex) (by simpa using ey))
  have ab : a = b := by
    rcases hg with h | h
    · have e := (gap_side hx h).1
      obtain ⟨a₁, b₁⟩ := side_hit ht hu ex ha.1.1 hb.1.1 e
      exact Prod.ext (a₁.symm.trans b₁)
        ((ha.1.2 (a₁ ▸ e)).trans (hb.1.2 (b₁ ▸ e)).symm)
    have e := (gap_side hy h).1
    obtain ⟨a₂, b₂⟩ := side_hit ht hu ey ha.2.1 hb.2.1 e
    exact Prod.ext ((ha.2.2 (a₂ ▸ e)).trans (hb.2.2 (b₂ ▸ e)).symm)
      (a₂.symm.trans b₂)
  subst b
  exact .inl (Prod.ext (by simpa using ex) (by simpa using ey))

private theorem gap_width (i : ℕ) : center i + 2424000 ≤ center (i+1) - 2424000 := by
  linarith [pitch (Nat.lt_succ_self i)]

private theorem horiz (hz : z ∈ Segment (center c + 2424000, center r)
    (center (c + 1) - 2424000, center r)) : Gap c z.1 ∧ z.2 = center r := by
  obtain ⟨t, ht, hu, hx, hy⟩ := hz
  exact ⟨between ht hu hx ⟨le_rfl, gap_width c⟩ ⟨gap_width c, le_rfl⟩, by simpa using hy⟩

private theorem vert (hz : z ∈ Segment (center c, center r + 2424000)
    (center c, center (r + 1) - 2424000)) : z.1 = center c ∧ Gap r z.2 := by
  obtain ⟨t, ht, hu, hx, hy⟩ := hz
  exact ⟨by simpa using hx, between ht hu hy ⟨le_rfl, gap_width r⟩ ⟨gap_width r, le_rfl⟩⟩

private theorem cell_horiz (ha : Cell r c a) (hb : Cell r c b) (s d : ℕ) :
    Safe a b (center d + 2424000, center s) (center (d+1) - 2424000, center s) := by
  refine .inr (.inr fun z hz hw => ?_)
  obtain ⟨hg, e⟩ := horiz hw
  refine ⟨hit_endpoint ha hb hz (.inl hg), ?_⟩
  exact (gap_side (box_of_segment ha hb hz).1 hg).2.imp
    (fun h => Prod.ext h e) (fun h => Prod.ext h e)

private theorem cell_vert (ha : Cell r c a) (hb : Cell r c b) (s d : ℕ) :
    Safe a b (center d, center s + 2424000) (center d, center (s+1) - 2424000) := by
  refine .inr (.inr fun z hz hw => ?_)
  obtain ⟨e, hg⟩ := vert hw
  refine ⟨hit_endpoint ha hb hz (.inr hg), ?_⟩
  exact (gap_side (box_of_segment ha hb hz).2 hg).2.imp
    (fun h => Prod.ext e h) (fun h => Prod.ext e h)

/-- The allowed geometric segments for any grid of tile modes.
The cross-cell segments run between facing ports. -/
inductive Wire (m : ℕ → ℕ → ℕ) : Point → Point → Prop
  | inside (r c : ℕ) {e : Arc} (he : e ∈ Tile.wires (m r c)) :
      Wire m (place r c (m r c) e.1) (place r c (m r c) e.2)
  | horizontal (r c : ℕ) : Wire m (center c + 2424000, center r)
      (center (c + 1) - 2424000, center r)
  | vertical (r c : ℕ) : Wire m (center c, center r + 2424000)
      (center c, center (r + 1) - 2424000)

variable {m : ℕ → ℕ → ℕ}

private theorem inside_safe {e : Arc} (he : e ∈ Tile.wires (m r c)) (h : Wire m u v) :
    Safe (place r c (m r c) e.1) (place r c (m r c) e.2) u v := by
  have ha := cell_place r c (m r c) (Tile.bounds he).1
  have hb := cell_place r c (m r c) (Tile.bounds he).2
  cases h with
  | horizontal s d => exact cell_horiz ha hb s d
  | vertical s d => exact cell_vert ha hb s d
  | @inside s d f hf =>
    by_cases eq : r = s ∧ c = d
    · obtain ⟨rfl, rfl⟩ := eq
      obtain ⟨_, _, _, _, _, _, _, ok⟩ := Tile.facts (m r c)
      exact Tile.pairs_safe r c ok he hf
    refine .inr (.inr fun z hz hw => (eq ?_).elim)
    have hu := cell_place s d (m s d) (Tile.bounds hf).1
    have hv := cell_place s d (m s d) (Tile.bounds hf).2
    have g := box_of_segment ha hb hz
    have f := box_of_segment hu hv hw
    exact ⟨box_unique g.2 f.2, box_unique g.1 f.1⟩

private theorem Wire.safe (h : Wire m a b) (g : Wire m u v) : Safe a b u v := by
  cases h with
  | inside _ _ he => exact inside_safe he g
  | horizontal r c =>
    cases g with
    | inside _ _ he => exact (inside_safe he (.horizontal r c)).symm
    | vertical _ _ =>
      refine .inr (.inr fun z hz hw => ?_)
      have e := (horiz hz).1
      rw [(vert hw).1] at e
      exact (center_gap e).elim
    | horizontal s d =>
      by_cases eq : r = s ∧ c = d
      · obtain ⟨rfl, rfl⟩ := eq
        exact .inl ⟨rfl, rfl⟩
      refine .inr (.inr fun z hz hw => (eq ?_).elim)
      obtain ⟨h, e⟩ := horiz hz
      obtain ⟨g, f⟩ := horiz hw
      exact ⟨box_unique (center_box r) (e.symm.trans f ▸ center_box s), gap_unique h g⟩
  | vertical r c =>
    cases g with
    | inside _ _ he => exact (inside_safe he (.vertical r c)).symm
    | horizontal _ _ =>
      refine .inr (.inr fun z hz hw => ?_)
      have e := (vert hz).2
      rw [(horiz hw).2] at e
      exact (center_gap e).elim
    | vertical s d =>
      by_cases eq : r = s ∧ c = d
      · obtain ⟨rfl, rfl⟩ := eq
        exact .inl ⟨rfl, rfl⟩
      refine .inr (.inr fun z hz hw => (eq ?_).elim)
      obtain ⟨e, h⟩ := vert hz
      obtain ⟨f, g⟩ := vert hw
      exact ⟨gap_unique h g, box_unique (center_box c) (e.symm.trans f ▸ center_box d)⟩

/-- If every adjacent pair of a simple graph maps to a wire of the same
array in either direction, any injective such map is a planar drawing. -/
theorem planar_of_wires {V : Type*} (G : SimpleGraph V) (p : V → Point)
    (hi : Function.Injective p) (m : ℕ → ℕ → ℕ)
    (hw : ∀ ⦃a b⦄, G.Adj a b → Wire m (p a) (p b) ∨ Wire m (p b) (p a)) :
    G.IsPlanar := by
  refine .inr ⟨p, hi, fun _ _ h => hi.ne h.ne, ?_⟩
  intro a b c d hab hcd ne
  have safe : Safe (p a) (p b) (p c) (p d) := by
    rcases hw hab with h | h <;> rcases hw hcd with g | g
    · exact h.safe g
    · exact (h.safe g).flip
    · exact (g.safe h).flip.symm
    exact (g.safe h).flip.symm.flip
  rw [ne_eq, Set.pair_eq_pair_iff] at ne
  rcases safe with ⟨e, f⟩ | ⟨e, f⟩ | h
  · exact (ne (.inl ⟨hi e, hi f⟩)).elim
  · exact (ne (.inr ⟨hi e, hi f⟩)).elim
  exact fun z hz => h z hz.1 hz.2

end MetaMathlibExt.Complexity.NPComplete.PlanarKernelDegreeBounded
