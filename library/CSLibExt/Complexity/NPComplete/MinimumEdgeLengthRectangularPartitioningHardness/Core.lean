/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningDefs
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Sharp local bounds for rectangular partitions

Remove two opposite corners of a square. Count two points for each adjacency internal to
one rectangle and one for each selected boundary contact. A contact is eligible only if its
rectangle is thin in the transverse direction. The bounds for sides three and four have
very different equality patterns. We certify both by removing one rectangle at a time,
with a table indexed by the remaining cells, and give explicit covers for the reverse bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning.Core

@[expose] public section

/-- A cell, indexed by its two nonnegative coordinates. -/
abbrev Cell := ℕ × ℕ

/-- A rectangle, given by its origin, width, and height as in `inRect`. -/
abbrev Rect := ℕ × ℕ × ℕ × ℕ

/-- The cells in a square of side `n` except its first and last corners, in row order. -/
def cells (n : ℕ) : List Cell :=
  ((List.range n).flatMap fun y => (List.range n).map fun x => (x, y)).filter fun p =>
    p.1 + p.2 != 0 && p.1 + p.2 != 2 * n - 2

/-- Number of horizontal and vertical pairs of adjacent cells within `r`. -/
def bonds (r : Rect) : ℕ :=
  let (w, h) := r.2.2
  (w - 1) * h + w * (h - 1)

/-- A choice of contacts indexed first by axis (`true` for vertical), then by sign
(`true` for increasing coordinate). -/
abbrev Ports := Bool → Bool → Bool

/-- Local coordinates for a contact on axis `v` and side `pos`, used for cores of side
three or four. -/
def port (n : ℕ) (v pos : Bool) : Cell :=
  let x := if pos then n - 1 else 0
  let y := if pos then n - 2 else 1
  if v then (y, x) else (x, y)

/-- A contact is available when some rectangle contains its cell and has transverse size one. -/
def available (n : ℕ) (rs : List Rect) : Ports := fun v pos =>
  rs.any fun r => inRect r (port n v pos) && (if v then r.2.2.1 else r.2.2.2) == 1

/-- The number of selected contacts. -/
def weight (s : Ports) : ℕ :=
  (s false false).toNat + (s true false).toNat + (s false true).toNat + (s true true).toNat

/-- Twice the sum of internal adjacency counts, plus the selected boundary contacts. -/
def score (rs : List Rect) (s : Ports) : ℕ := 2 * (rs.map bonds).sum + weight s

/-- The score bound is 11 at size three and 30 otherwise, used here at size four. -/
def bound (n : ℕ) : ℕ := if n = 3 then 11 else 30

/-- At side three select one contact. Otherwise select no contacts or both ends of
one axis, the rule used at side four. -/
def allowed (n : ℕ) (s : Ports) : Prop :=
  if n = 3 then weight s = 1 else
    s false false = s false true ∧ s true false = s true true ∧
      ¬(s false false ∧ s true false)

/-- The cells of a rectangle, including the empty list for either zero dimension. -/
def footprint (r : Rect) : List Cell :=
  ((List.range r.2.2.1).map (r.1 + ·)) ×ˢ ((List.range r.2.2.2).map (r.2.1 + ·))

/-- The list `footprint` enumerates precisely the cells accepted by `inRect`. -/
theorem mem_footprint {r : Rect} {p : Cell} : p ∈ footprint r ↔ inRect r p := by
  obtain ⟨x, y⟩ := p
  simp only [footprint, List.mem_product, List.mem_map, List.mem_range, inRect, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩
    omega
  · intro h
    exact ⟨⟨x - r.1, by omega, by omega⟩, ⟨y - r.2.1, by omega, by omega⟩⟩

end

private def mask {α : Type} (ps : List α) (f : α → Bool) : ℕ :=
  (BitVec.ofBoolListLE (ps.map f)).toNat

private theorem test_mask {α : Type} (ps : List α) (f : α → Bool) (i : ℕ) :
    (mask ps f).testBit i = ((ps[i]?).map f).getD false := by
  rw [mask, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_map]

private def pattern (s : Ports) : ℕ :=
  mask [(false, false), (true, false), (false, true), (true, true)] (Function.uncurry s)

private def covered (rs : List Rect) (p : Cell) : Bool := rs.any (fun r => inRect r p)

private def occupy (n : ℕ) (rs : List Rect) : ℕ := mask (cells n) (covered rs)

private def full (n : ℕ) : ℕ := mask (cells n) (fun _ => true)

private theorem occupy_full {n : ℕ} {rs : List Rect} (h : IsRectPartition (cells n) rs) :
    occupy n rs = full n := by
  unfold occupy full mask
  have e : (cells n).map (covered rs) = (cells n).map (fun _ => true) :=
    List.map_congr_left fun p hp => List.any_eq_true.mpr (h.2.2 p hp)
  rw [e]

private theorem empty_score {n : ℕ} {rs : List Rect}
    (inside : ∀ r ∈ rs, ∀ p, inRect r p → p ∈ cells n) (hz : occupy n rs = 0) :
    score rs (available n rs) = 0 ∧ pattern (available n rs) = 0 := by
  have outside (r) (hr : r ∈ rs) (p) : ¬inRect r p := by
    intro hp
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (inside r hr p hp)
    have hm := congrArg (fun m : ℕ => m.testBit i) hz
    have hc : covered rs p := List.any_eq_true.mpr ⟨r, hr, hp⟩
    simp [occupy, test_mask, hi, hc] at hm
  have ha : available n rs = fun _ _ => false := by
    funext v pos
    apply List.any_eq_false.mpr
    intro r hr
    simp [outside r hr (port n v pos)]
  have hb : (rs.map bonds).sum = 0 := by
    apply List.sum_eq_zero
    intro a h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    have h0 := outside r hr (r.1, r.2.1)
    simp [inRect] at h0
    have : r.2.2.1 = 0 ∨ r.2.2.2 = 0 := by omega
    rcases this with h | h <;> simp [bonds, h]
  rw [ha, score, hb]
  decide +kernel

private theorem split_mask {n : ℕ} {r : Rect} {rs : List Rect}
    (h : ∀ t ∈ rs, RectDisjoint r t) :
    (occupy n [r] &&& occupy n (r :: rs)) = occupy n [r] ∧
      occupy n rs = occupy n (r :: rs) ^^^ occupy n [r] := by
  have disjoint (p) : ¬(inRect r p ∧ covered rs p) := by
    rintro ⟨hp, ht⟩
    obtain ⟨t, ht, htp⟩ := List.any_eq_true.mp ht
    exact h t ht p ⟨hp, htp⟩
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_xor, occupy, test_mask] <;>
    cases (cells n)[i]? with
    | none => rfl
    | some p =>
      have hd := disjoint p
      simp only [Option.map_some, Option.getD_some, covered, List.any_cons, List.any_nil,
        Bool.or_false] at *
      grind

private theorem split_score (n : ℕ) (r : Rect) (rs : List Rect) :
    score (r :: rs) (available n (r :: rs)) ≤
        score rs (available n rs) + score [r] (available n [r]) ∧
      pattern (available n (r :: rs)) = pattern (available n rs) ||| pattern (available n [r]) := by
  have ha (v pos) : available n (r :: rs) v pos =
      (available n rs v pos || available n [r] v pos) := by simp [available, Bool.or_comm]
  constructor
  · have h (v pos) : (available n (r :: rs) v pos).toNat ≤
        (available n rs v pos).toNat + (available n [r] v pos).toNat := by
      rw [ha]
      cases available n rs v pos <;> cases available n [r] v pos <;> decide
    simp only [score, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, weight]
    have := h true true
    have := h true false
    have := h false true
    have := h false false
    omega
  · apply Nat.eq_of_testBit_eq
    intro i
    simp only [pattern, test_mask, Nat.testBit_or]
    cases ([(false, false), (true, false), (false, true), (true, true)] : List (Bool × Bool))[i]?
    · rfl
    · exact ha _ _

-- For a rectangle the fields are its cells, its score and its eligible contacts.
-- For a table row they are remaining cells, a score bound and a set of contact patterns.
private abbrev Entry := ℕ × ℕ × ℕ

private def move (n : ℕ) (r : Rect) : Entry :=
  (occupy n [r], score [r] (available n [r]), pattern (available n [r]))

private def moves (n : ℕ) : List Entry :=
  (cells n).flatMap fun a => (cells n).filterMap fun b =>
    if a.1 ≤ b.1 ∧ a.2 ≤ b.2 then
      some (move n (a.1, a.2, b.1 + 1 - a.1, b.2 + 1 - a.2))
    else none

private theorem move_mem {n : ℕ} {r : Rect} {p : Cell}
    (inside : ∀ c, inRect r c → c ∈ cells n) (hp : inRect r p) : move n r ∈ moves n := by
  obtain ⟨x, y, w, h⟩ := r
  simp [inRect] at hp
  apply List.mem_flatMap.mpr
  refine ⟨(x, y), inside _ (by simp [inRect]; omega), List.mem_filterMap.mpr ?_⟩
  refine ⟨(x + w - 1, y + h - 1), inside _ (by simp [inRect]; omega), ?_⟩
  rw [ite_eq_left (by dsimp; omega)]
  dsimp
  rw [show x + w - 1 + 1 - x = w by omega, show y + h - 1 + 1 - y = h by omega]

private def patterns (b : ℕ) : List ℕ := (List.range 16).filter fun k => b.testBit k

private def transition (m cost b : ℕ) (d x : Entry) : Bool :=
  x.1 == m ^^^ d.1 && decide (x.2.1 + d.2.1 ≤ cost) &&
    (x.2.1 + d.2.1 != cost || (patterns x.2.2).all fun k => b.testBit (k ||| d.2.2))

private def check (ds rows : List Entry) (e : Entry) : Bool :=
  let (m, c, b) := e
  if m == 0 then c == 0 && b == 1 else
    (List.range 14).any fun i => m.testBit i && ds.all fun d =>
      !d.1.testBit i || (d.1 &&& m) != d.1 || rows.any (transition m c b d)

private theorem pattern_lt (s : Ports) : pattern s < 16 := by
  unfold pattern mask
  exact BitVec.isLt _

private theorem table_sound {n : ℕ} {rows : List Entry}
    (valid : rows.all (check (moves n) rows)) {rs : List Rect}
    (inside : ∀ r ∈ rs, ∀ c, inRect r c → c ∈ cells n) (disj : rs.Pairwise RectDisjoint)
    {cost b : ℕ} (row : (occupy n rs, cost, b) ∈ rows) :
    score rs (available n rs) ≤ cost ∧
      (score rs (available n rs) = cost → b.testBit (pattern (available n rs))) := by
  induction rs using (measure (fun xs : List Rect => xs.length)).wf.induction
      generalizing cost b with
  | h rs ih =>
    have hc := List.all_eq_true.mp valid _ row
    by_cases hz : occupy n rs = 0
    · obtain ⟨hs, hp⟩ := empty_score inside hz
      simp only [check, hz, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc
      rw [hs, hp, hc.1, hc.2]
      decide +kernel
    simp only [check, beq_iff_eq, hz, ↓reduceIte, List.any_eq_true, Bool.and_eq_true,
      List.all_eq_true] at hc
    obtain ⟨i, _, hi, step⟩ := hc
    obtain ⟨p, hp, hcov⟩ : ∃ p, (cells n)[i]? = some p ∧ covered rs p := by
      rw [occupy, test_mask] at hi
      cases e : (cells n)[i]? with
      | none => simp [e] at hi
      | some p => exact ⟨p, rfl, by simpa [e] using hi⟩
    obtain ⟨r, hr, hrp⟩ := List.any_eq_true.mp hcov
    let ts := rs.erase r
    have perm : rs.Perm (r :: ts) := List.perm_cons_erase hr
    have hd := List.pairwise_cons.mp ((perm.pairwise_iff
      (fun H c he => H c he.symm)).mp disj)
    have hm : occupy n rs = occupy n (r :: ts) := by
      have eq : covered rs = covered (r :: ts) := funext fun _ => perm.any_eq
      rw [occupy, occupy, eq]
    have ha : available n rs = available n (r :: ts) := funext fun _ => funext fun _ => perm.any_eq
    have hs : score rs = score (r :: ts) := by
      funext s
      rw [score, score, (perm.map bonds).sum_eq]
    obtain ⟨sub, rem⟩ := split_mask (n := n) hd.1
    have hi' : (occupy n [r]).testBit i := by
      simp [occupy, test_mask, hp, covered, hrp]
    have hsuc := step _ (move_mem (inside r hr) hrp)
    simp only [move, hm, hi', sub, bne_self_eq_false, Bool.not_true, Bool.false_or,
      List.any_eq_true] at hsuc
    obtain ⟨⟨m, c, k⟩, hrow, ht⟩ := hsuc
    simp only [transition, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
      decide_eq_true_eq, List.all_eq_true, ← rem] at ht
    rw [ht.1.1] at hrow
    have lt : ts.length < rs.length := by simp [perm.length_eq]
    have ins : ∀ t ∈ ts, ∀ p, inRect t p → p ∈ cells n := fun t h =>
      inside t (perm.symm.subset (List.mem_cons_of_mem _ h))
    obtain ⟨hle, he⟩ := ih ts lt ins hd.2 hrow
    obtain ⟨hle', he'⟩ := split_score n r ts
    rw [ha, hs]
    obtain ⟨⟨_, hcost⟩, htight⟩ := ht
    refine ⟨by omega, fun htop => ?_⟩
    rw [he']
    apply (htight.resolve_left (by omega))
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (pattern_lt _), he (by omega)⟩

private def rows3 : List Entry :=
  [(127, 11, 278), (54, 4, 1), (36, 2, 1), (52, 3, 16), (118, 5, 258), (100, 3, 258),
  (116, 4, 4128), (126, 10, 1), (108, 8, 1), (72, 3, 256), (104, 3, 256), (124, 9, 16),
  (88, 4, 4096), (16, 1, 16), (80, 2, 4096), (120, 5, 16), (48, 1, 16), (32, 0, 1), (112, 3, 16),
  (96, 2, 1), (64, 1, 256), (0, 0, 1)]

private def pieces3 : List Entry :=
  [(1, 1, 2), (3, 2, 0), (9, 3, 2), (27, 8, 0), (73, 6, 10), (2, 0, 0), (18, 2, 0), (4, 1, 1),
  (12, 3, 1), (28, 6, 5), (36, 2, 0), (108, 8, 0), (8, 0, 0), (24, 3, 4), (72, 3, 8), (16, 1, 4),
  (32, 0, 0), (96, 2, 0), (64, 1, 8)]

private def rows4 : List Entry :=
  [(16383, 30, 1057), (12014, 19, 256), (3276, 8, 1), (2184, 4, 1), (3208, 5, 16), (3272, 6, 1),
  (11468, 9, 256), (10376, 5, 256), (11400, 6, 4096), (11464, 7, 256), (11980, 11, 256),
  (10888, 7, 256), (11912, 8, 4096), (11976, 9, 256), (12012, 13, 256), (10920, 9, 256),
  (11944, 10, 4096), (12008, 13, 256), (16110, 20, 1), (7372, 8, 1), (6280, 4, 1), (7304, 5, 16),
  (7368, 6, 1), (15564, 10, 1), (14472, 6, 1), (15496, 7, 16), (15560, 8, 1), (16076, 11, 272),
  (14984, 7, 256), (16008, 9, 16), (16072, 9, 272), (16108, 14, 1), (15016, 9, 256),
  (16040, 10, 4096), (16104, 14, 1), (16366, 24, 544), (7628, 13, 2), (6536, 9, 2),
  (7560, 10, 32), (7624, 11, 2), (15820, 14, 512), (14728, 10, 512), (15752, 11, 8192),
  (15816, 12, 512), (16332, 19, 2), (15240, 15, 2), (16264, 16, 32), (16328, 17, 2),
  (16364, 19, 2), (15272, 15, 2), (16296, 16, 32), (16360, 18, 544), (16382, 29, 256),
  (7644, 18, 1), (6552, 14, 1), (4368, 4, 1), (6416, 4, 1), (6544, 8, 1), (7576, 15, 16),
  (5392, 5, 16), (7440, 5, 16), (7568, 9, 16), (7640, 16, 1), (5456, 6, 1), (7504, 6, 1),
  (7632, 10, 1), (15836, 19, 256), (14744, 15, 256), (12560, 5, 256), (14608, 6, 1),
  (14736, 9, 256), (15768, 16, 4096), (13584, 6, 4096), (15632, 7, 16), (15760, 10, 4096),
  (15832, 17, 256), (13648, 7, 256), (15696, 8, 1), (15824, 11, 256), (16348, 21, 258),
  (15256, 17, 258), (13072, 8, 1), (15120, 8, 1), (15248, 14, 1), (16280, 18, 4128),
  (14096, 9, 16), (16144, 9, 16), (16272, 15, 16), (16344, 19, 258), (14160, 10, 1),
  (16208, 10, 1), (16336, 16, 1), (16380, 28, 1), (15288, 24, 1), (13104, 14, 1), (8736, 5, 256),
  (12832, 5, 256), (13088, 8, 1), (15152, 14, 1), (10784, 5, 256), (14880, 7, 256),
  (15136, 8, 1), (15280, 16, 1), (10912, 7, 256), (15008, 7, 256), (15264, 14, 1),
  (16312, 25, 16), (14128, 15, 16), (9760, 6, 4096), (13856, 6, 4096), (14112, 9, 16),
  (16176, 15, 16), (11808, 6, 4096), (15904, 8, 4096), (16160, 9, 16), (16304, 17, 16),
  (11936, 8, 4096), (16032, 8, 4096), (16288, 15, 16), (16376, 26, 1), (14192, 16, 1),
  (9824, 9, 256), (1088, 2, 1), (9280, 3, 256), (9792, 5, 256), (13920, 10, 1), (5184, 2, 1),
  (13376, 4, 1), (13888, 5, 272), (14176, 11, 272), (5440, 4, 1), (13632, 5, 256),
  (14144, 10, 1), (16240, 18, 1), (11872, 9, 256), (3136, 2, 1), (11328, 3, 256),
  (11840, 5, 256), (15968, 12, 1), (7232, 4, 1), (15424, 6, 1), (15936, 7, 272), (16224, 12, 1),
  (7488, 4, 1), (15680, 6, 1), (16192, 10, 1), (16368, 19, 16), (12000, 11, 256), (3264, 4, 1),
  (2176, 2, 1), (3200, 3, 16), (11456, 5, 256), (10368, 3, 256), (11392, 4, 4096),
  (11968, 7, 256), (10880, 5, 256), (11904, 6, 4096), (16096, 12, 1), (7360, 4, 1), (6272, 2, 1),
  (7296, 3, 16), (15552, 6, 1), (14464, 4, 1), (15488, 5, 16), (16064, 7, 272), (14976, 5, 256),
  (16000, 7, 16), (16352, 17, 272), (7616, 10, 1), (6528, 8, 1), (4352, 2, 1), (6400, 2, 1),
  (7552, 9, 16), (5376, 3, 16), (7424, 3, 16), (15808, 11, 256), (14720, 9, 256),
  (12544, 3, 256), (14592, 4, 1), (15744, 10, 4096), (13568, 4, 4096), (15616, 5, 16),
  (16320, 16, 1), (15232, 14, 1), (13056, 8, 1), (8704, 3, 256), (12800, 3, 256), (15104, 8, 1),
  (10752, 3, 256), (14848, 5, 256), (16256, 15, 16), (14080, 9, 16), (9728, 4, 4096),
  (1024, 1, 16), (9216, 2, 4096), (13824, 5, 16), (5120, 1, 16), (13312, 3, 16), (16128, 9, 16),
  (11776, 4, 4096), (3072, 1, 16), (2048, 0, 1), (11264, 2, 4096), (10240, 1, 256),
  (15872, 7, 16), (7168, 3, 16), (6144, 2, 1), (4096, 0, 1), (15360, 5, 16), (14336, 4, 1),
  (12288, 2, 1), (8192, 1, 256), (0, 0, 1)]

private def pieces4 : List Entry :=
  [(1, 1, 2), (3, 2, 0), (7, 4, 0), (17, 3, 2), (51, 8, 0), (119, 14, 0), (273, 5, 2),
  (819, 14, 0), (1911, 24, 0), (4369, 7, 2), (13107, 20, 0), (2, 0, 0), (6, 2, 0), (34, 2, 0),
  (102, 8, 0), (546, 4, 0), (1638, 14, 0), (8738, 7, 8), (4, 0, 0), (68, 2, 0), (1092, 4, 0),
  (8, 1, 1), (24, 3, 1), (56, 5, 1), (120, 7, 1), (136, 2, 0), (408, 8, 0), (952, 14, 0),
  (2040, 20, 0), (2184, 4, 0), (6552, 14, 0), (15288, 24, 0), (16, 0, 0), (48, 2, 0),
  (112, 4, 0), (272, 2, 0), (816, 8, 0), (1904, 14, 0), (4368, 4, 0), (13104, 14, 0), (32, 0, 0),
  (96, 2, 0), (544, 2, 0), (1632, 8, 0), (8736, 5, 8), (64, 0, 0), (1088, 2, 0), (128, 0, 0),
  (384, 2, 0), (896, 4, 0), (1920, 7, 4), (2176, 2, 0), (6528, 8, 0), (15232, 14, 0),
  (256, 0, 0), (768, 2, 0), (1792, 5, 4), (4352, 2, 0), (13056, 8, 0), (512, 0, 0), (1536, 3, 4),
  (8704, 3, 8), (1024, 1, 4), (2048, 0, 0), (6144, 2, 0), (14336, 4, 0), (4096, 0, 0),
  (12288, 2, 0), (8192, 1, 8)]

private def root (n : ℕ) : ℕ := if n = 3 then 278 else 1057

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
-- The kernel checks all 235 rows against every possible rectangle at the pivot.
private theorem certificate {n : ℕ} (hn : n = 3 ∨ n = 4) :
    ∃ rows : List Entry, rows.all (check (moves n) rows) = true ∧
      (full n, bound n, root n) ∈ rows := by
  rcases hn with rfl | rfl
  · refine ⟨rows3, ?_, by decide +kernel⟩
    rw [show moves 3 = pieces3 by decide +kernel]
    decide +kernel
  · refine ⟨rows4, ?_, by decide +kernel⟩
    rw [show moves 4 = pieces4 by decide +kernel]
    decide +kernel

private def flags (w a e b : Bool) : Ports := fun v pos =>
  if v then (if pos then b else a) else (if pos then e else w)

private theorem flags_eq (s : Ports) :
    flags (s false false) (s true false) (s false true) (s true true) = s := by
  funext v pos
  cases v <;> cases pos <;> rfl

private theorem root_spec {n : ℕ} (hn : n = 3 ∨ n = 4) (s : Ports) :
    (root n).testBit (pattern s) ↔ allowed n s := by
  have h : ∀ w a e b, (root n).testBit (pattern (flags w a e b)) ↔ allowed n (flags w a e b) := by
    rcases hn with rfl | rfl
    · simp only [allowed, ↓reduceIte]
      decide +kernel
    · simp only [allowed, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
      decide +kernel
  rw [← flags_eq s]
  exact h _ _ _ _

private theorem weight_mono {s t : Ports} (h : ∀ v pos, s v pos → t v pos) :
    weight s ≤ weight t ∧ (weight s = weight t → s = t) := by
  have mono (v pos) : (s v pos).toNat ≤ (t v pos).toNat := by
    have := h v pos
    cases hs : s v pos <;> cases ht : t v pos <;> simp_all
  have := mono true true
  have := mono true false
  have := mono false true
  have := mono false false
  unfold weight
  refine ⟨by omega, fun he => ?_⟩
  funext v pos
  rw [Bool.eq_iff_iff, ← Bool.toNat_eq_one, ← Bool.toNat_eq_one]
  cases v <;> cases pos <;> omega

/-- On a partition of a side-three or side-four core, selecting only available contacts
bounds the score by `bound n`. Equality forces the selection to be exactly the available
contacts and to satisfy the local rule. -/
public theorem score_bound {n : ℕ} (hn : n = 3 ∨ n = 4) {rs : List Rect}
    (h : IsRectPartition (cells n) rs) {s : Ports} (hs : ∀ v pos, s v pos → available n rs v pos) :
    score rs s ≤ bound n ∧ (score rs s = bound n → s = available n rs ∧ allowed n s) := by
  obtain ⟨rows, hv, hr⟩ := certificate hn
  rw [← occupy_full h] at hr
  obtain ⟨le, eq⟩ := table_sound hv h.1 h.2.1 hr
  obtain ⟨hw, he⟩ := weight_mono hs
  unfold score at *
  refine ⟨by omega, fun ht => ?_⟩
  have e := he (by omega)
  exact ⟨e, e.symm ▸ (root_spec hn _).mp (eq (by omega))⟩

private def witnesses (n : ℕ) : List (List Rect) :=
  if n = 3 then
    [[(1, 0, 1, 1), (2, 0, 1, 2), (0, 1, 2, 2)],
     [(1, 0, 2, 1), (0, 1, 2, 2), (2, 1, 1, 1)],
     [(1, 0, 2, 2), (0, 1, 1, 1), (0, 2, 2, 1)],
     [(1, 0, 2, 2), (0, 1, 1, 2), (1, 2, 1, 1)]]
  else
    [[(1, 0, 1, 1), (2, 0, 2, 3), (0, 1, 2, 3), (2, 3, 1, 1)],
     [(1, 0, 3, 3), (0, 1, 1, 3), (1, 3, 2, 1)],
     [(1, 0, 3, 2), (0, 1, 1, 1), (0, 2, 3, 2), (3, 2, 1, 1)]]

set_option synthInstance.maxSize 4096 in
private theorem witness_spec {n : ℕ} (hn : n = 3 ∨ n = 4) {rs : List Rect}
    (hr : rs ∈ witnesses n) : IsRectPartition (cells n) rs ∧
      (∀ r ∈ rs, 0 < r.2.2.1 ∧ 0 < r.2.2.2) ∧ score rs (available n rs) = bound n := by
  have hw : ∀ xs ∈ witnesses n,
      (∀ r ∈ xs, ∀ c ∈ footprint r, c ∈ cells n) ∧
      xs.Pairwise (fun r t => ∀ c ∈ footprint r, c ∉ footprint t) ∧
      (∀ c ∈ cells n, ∃ r ∈ xs, inRect r c) ∧
      (∀ r ∈ xs, 0 < r.2.2.1 ∧ 0 < r.2.2.2) ∧ score xs (available n xs) = bound n := by
    rcases hn with rfl | rfl <;> decide +kernel
  obtain ⟨hi, hd, hc, rest⟩ := hw rs hr
  refine ⟨⟨fun r h c e => hi r h c (mem_footprint.mpr e), hd.imp ?_, hc⟩, rest⟩
  exact fun h c e => h c (mem_footprint.mpr e.1) (mem_footprint.mpr e.2)

private theorem witness_exists {n : ℕ} (hn : n = 3 ∨ n = 4) {s : Ports} (h : allowed n s) :
    ∃ rs ∈ witnesses n, available n rs = s := by
  have hw : ∀ w a e b, (root n).testBit (pattern (flags w a e b)) →
      ∃ rs ∈ witnesses n, ∀ v pos, available n rs v pos = flags w a e b v pos := by
    rcases hn with rfl | rfl <;> decide +kernel
  have ht := (root_spec hn s).mpr h
  rw [← flags_eq s] at ht ⊢
  obtain ⟨rs, hr, he⟩ := hw _ _ _ _ ht
  exact ⟨rs, hr, funext fun v => funext (he v)⟩

/-- Every allowed selection on a side-three or side-four core is realized by a partition
into nonempty rectangles with those available contacts and the full score. -/
public theorem attain {n : ℕ} (hn : n = 3 ∨ n = 4) {s : Ports} (h : allowed n s) :
    ∃ rs, IsRectPartition (cells n) rs ∧ (∀ r ∈ rs, 0 < r.2.2.1 ∧ 0 < r.2.2.2) ∧
      available n rs = s ∧ score rs s = bound n := by
  obtain ⟨rs, hr, rfl⟩ := witness_exists hn h
  obtain ⟨hp, hl, he⟩ := witness_spec hn hr
  exact ⟨rs, hp, hl, rfl, he⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning.Core
