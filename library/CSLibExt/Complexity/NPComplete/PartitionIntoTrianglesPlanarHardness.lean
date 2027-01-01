/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartitionIntoTrianglesPlanarDefs
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.ProdSigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to PARTITION INTO TRIANGLES for planar graphs

Reduce EXACT COVER BY 3-SETS to a rectangular array with one column per element and one row
per occurrence. A wheel passes two independent choices through a crossing: a triangle through
its center consumes one horizontal port and one vertical port. At the column of the occurrence,
the center can consume both vertical ports instead. Each column needs this exactly once.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoTrianglesPlanar

open ExactCoverBy3Sets (ExactCoverBy3SetsInstance ExactCoverBy3SetsFeasible)
open PartitionIntoTriangles (PartitionIntoTrianglesInstance PartitionIntoTrianglesFeasible Graph)
open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

/-! ### Indexing the occurrences, including repeated copies of a set -/

private def target (t : List ℕ) (r : ℕ) : ℕ := t.getD r 0

private def Choice (n : ℕ) (t : List ℕ) : Prop :=
  ∃ pick : ℕ → Prop, ∀ j < n, ∃! r, r < t.length ∧ pick (r / 3) ∧ target t r = j

private variable {q : ℕ} {s : List (List ℕ)}

private theorem rows_length (h : ExactCoverBy3Sets.WellFormed (q, s)) :
    s.flatten.length = 3 * s.length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have ha : a.length = 3 := (h a (by simp)).1
    have hs := ih fun b hb => h b (by simp [hb])
    simp only [List.flatten_cons, List.length_append, ha, hs, List.length_cons]
    omega

private theorem row_eq (h : ExactCoverBy3Sets.WellFormed (q, s)) {i : ℕ} (hi : i < s.length)
    {k : ℕ} (hk : k < 3) :
    target s.flatten (3 * i + k) = s[i][k]'(by
      have : s[i].length = 3 := (h _ (List.getElem_mem hi)).1
      omega) := by
  induction s generalizing i with
  | nil => simp at hi
  | cons a s ih =>
    have ha : a.length = 3 := (h a (by simp)).1
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, target, List.getD_eq_getElem?_getD,
        List.flatten_cons, List.getElem?_append_left (show k < a.length by omega),
        List.getElem?_eq_getElem (show k < a.length by omega), Option.getD_some,
        List.getElem_cons_zero]
    | succ i =>
      have hi' : i < s.length := by simpa using hi
      have e : 3 * (i + 1) + k = a.length + (3 * i + k) := by omega
      refine Eq.trans ?_ (ih (fun b hb => h b (by simp [hb])) hi')
      rw [e]
      simp only [target, List.getD_eq_getElem?_getD, List.flatten_cons,
        List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]

private theorem occurrence (h : ExactCoverBy3Sets.WellFormed (q, s)) {r : ℕ}
    (hr : r < s.flatten.length) : target s.flatten r ∈ s[r / 3]'(by
      rw [rows_length h] at hr; omega) := by
  have hi : r / 3 < s.length := by rw [rows_length h] at hr; omega
  have e := row_eq h hi (show r % 3 < 3 by omega)
  rw [show 3 * (r / 3) + r % 3 = r by omega] at e
  rw [e]
  exact List.getElem_mem _

private theorem row_of_mem (h : ExactCoverBy3Sets.WellFormed (q, s)) {i j : ℕ}
    (hi : i < s.length) (hj : j ∈ s[i]) :
    ∃ r < s.flatten.length, r / 3 = i ∧ target s.flatten r = j := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hj
  have hlen : s[i].length = 3 := (h _ (List.getElem_mem hi)).1
  exact ⟨3 * i + k, by rw [rows_length h]; omega, by omega, row_eq h hi (by omega)⟩

private theorem choice_iff (h : ExactCoverBy3Sets.WellFormed (q, s)) :
    Choice (3 * q) s.flatten ↔ ExactCoverBy3SetsFeasible (q, s) := by
  classical
  have len := rows_length h
  constructor
  · rintro ⟨p, hp⟩
    let l := s.zipIdx.filter fun x => decide (p x.2)
    have sub : (l.map Prod.fst).Sublist s := by
      simpa only [l, List.zipIdx_map_fst] using
        (show l.Sublist s.zipIdx from List.filter_sublist).map Prod.fst
    refine ⟨_, sub, ?_⟩
    intro j hj
    obtain ⟨r, ⟨hr, pr, er⟩, uniq⟩ := hp j hj
    have hi : r / 3 < s.length := by omega
    refine ⟨s[r / 3], ⟨List.mem_map.mpr ⟨(s[r / 3], r / 3), List.mem_filter.mpr
      ⟨?_, decide_eq_true pr⟩, rfl⟩, er ▸ occurrence h hr⟩, ?_⟩
    · have hr' : r / 3 < (s.zipIdx 0).length := by simpa using hi
      have z := List.getElem_mem hr'
      rw [List.getElem_zipIdx hr', Nat.zero_add] at z
      exact z
    · rintro a ⟨ha, hja⟩
      obtain ⟨⟨b, i⟩, hb, rfl⟩ := List.mem_map.mp ha
      obtain ⟨hz, hpi⟩ := List.mem_filter.mp hb
      obtain ⟨_, hi', he⟩ := List.mem_zipIdx hz
      simp only [Nat.zero_add, Nat.sub_zero] at hi' he
      change j ∈ b at hja
      rw [he] at hja
      obtain ⟨u, hu, hui, eu⟩ := row_of_mem h hi' hja
      have hur := uniq u ⟨hu, by rw [hui]; exact of_decide_eq_true hpi, eu⟩
      refine he.trans ?_
      simp only [show i = r / 3 by omega]
  · rintro ⟨l, sub, cover⟩
    change l.Sublist s at sub
    refine ⟨fun i => ∃ a ∈ l, s.idxOf a = i, ?_⟩
    intro j hj
    obtain ⟨a, ⟨ha, hja⟩, uniq⟩ := cover j hj
    have hi := List.idxOf_lt_length_iff.mpr (sub.subset ha)
    obtain ⟨r, hr, hir, er⟩ := row_of_mem h hi (by rwa [List.getElem_idxOf hi])
    refine ⟨r, ⟨hr, ⟨a, ha, hir.symm⟩, er⟩, ?_⟩
    rintro u ⟨hu, ⟨b, hb, hib⟩, eu⟩
    have hjb := occurrence h hu
    simp only [eu, ← hib, List.getElem_idxOf] at hjb
    have ba := uniq b ⟨hb, hjb⟩
    subst b
    have eq (v : ℕ) (hv : v / 3 = s.idxOf a) (ev : target s.flatten v = j) :
        s[s.idxOf a][v % 3]'(by rw [(h _ (List.getElem_mem hi)).1]; omega) = j := by
      rw [← row_eq h hi (show v % 3 < 3 by omega),
        show 3 * s.idxOf a + v % 3 = v by omega, ev]
    have hm := (h _ (List.getElem_mem hi)).2.1.getElem_inj_iff.mp
      ((eq u hib.symm eu).trans (eq r hir er).symm)
    omega

/-! ### The wheel array -/

private inductive Site
  | a (r : ℕ)
  | b (r : ℕ)
  | d (r : ℕ)
  | h (r j : ℕ)
  | v (r j : ℕ)
  | c (r j : ℕ)
  deriving DecidableEq

open Site

private structure Board where
  n : ℕ
  t : List ℕ
  groups : 3 ∣ t.length
  bound : ∀ r < t.length, target t r < n

namespace Board

private abbrev m (g : Board) := g.t.length
private abbrev atRow (g : Board) := target g.t

private def valid (g : Board) : Site → Prop
  | a r | b r | d r => r < g.m
  | h r j | c r j => r < g.m ∧ j < g.n
  | v r j => r ≤ g.m ∧ j < g.n

-- Orient the spokes from the center and the rim edges from horizontal to vertical.
private def arc (g : Board) : Site → Site → Prop
  | a r, a u => r / 3 = u / 3 ∧ r < u
  | b r, d u | b r, a u | d r, a u => r = u
  | b r, h u k | d r, h u k => r = u ∧ k = 0
  | c r j, h u k => r = u ∧ (k = j ∨ k = j + 1 ∧ j < g.atRow r)
  | c r j, v u k => (u = r ∨ u = r + 1) ∧ k = j
  | h r j, v u k => (u = r ∨ u = r + 1) ∧ (j = k ∨ j = k + 1 ∧ k < g.atRow r)
  | v r j, v u k => u = r + 1 ∧ j = k ∧ j = g.atRow r
  | _, _ => False

private def adj (g : Board) (p z : Site) : Prop := g.arc p z ∨ g.arc z p

private theorem symm {g : Board} {p z : Site} (e : g.adj p z) : g.adj z p := e.symm

private theorem ne {g : Board} {p z : Site} (e : g.adj p z) : p ≠ z := by
  rintro rfl
  cases p <;> simp [adj, arc] at e

private def size (g : Board) := (3 * g.m + 1) * g.n + 3 * g.m

private def index (m n : ℕ) : Site → ℕ
  | c r j => r * n + j
  | h r j => (m + r) * n + j
  | v r j => (2 * m + r) * n + j
  | a r => (3 * m + 1) * n + 3 * r
  | b r => (3 * m + 1) * n + 3 * r + 1
  | d r => (3 * m + 1) * n + 3 * r + 2

private abbrev num (g : Board) := index g.m g.n

private theorem block_lt {i j k n : ℕ} (hi : i < k) (hj : j < n) :
    i * n + j < k * n := by
  have h := Nat.mul_le_mul_right n hi
  rw [Nat.succ_mul] at h
  omega

private theorem block_inj {i j k l n : ℕ} (hj : j < n) (hl : l < n)
    (he : i * n + j = k * n + l) : i = k ∧ j = l := by
  have : i = k := by
    rcases lt_trichotomy i k with h | h | h
    · have := block_lt h hj; omega
    · exact h
    · have := block_lt h hl; omega
  subst k
  exact ⟨rfl, by omega⟩

variable {g : Board}

private def border : Site → Bool
  | a _ | b _ | d _ => true
  | _ => false

private theorem num_class {p : Site} (hp : g.valid p) :
    if border p then (3 * g.m + 1) * g.n ≤ g.num p ∧ g.num p < g.size
    else g.num p < (3 * g.m + 1) * g.n := by
  cases p <;> simp only [valid, num, index, size, border, Bool.false_eq_true, ↓reduceIte] at *
  all_goals first | omega | apply block_lt _ hp.2; omega

private theorem num_lt {p : Site} (hp : g.valid p) : g.num p < g.size := by
  have := num_class hp
  unfold size at *
  split at this <;> omega

private theorem inj {p z : Site} (hp : g.valid p) (hz : g.valid z)
    (he : g.num p = g.num z) : p = z := by
  have eq : border p = border z := by
    have h₁ := num_class hp
    have h₂ := num_class hz
    cases h : border p <;> cases h' : border z <;> simp [h, h', he] at h₁ h₂ ⊢ <;> omega
  cases p <;> cases z <;> simp only [valid, num, index, border, reduceCtorEq] at hp hz he eq
  all_goals try have hh := block_inj hp.2 hz.2 he
  all_goals simp; omega

private theorem surj (g : Board) (x : Fin g.size) : ∃ p, g.valid p ∧ g.num p = x.1 := by
  have hx := x.isLt
  unfold size at hx
  by_cases h : x.1 < (3 * g.m + 1) * g.n
  · have hn : 0 < g.n := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt h)
    let i := x.1 / g.n
    let j := x.1 % g.n
    have hi : i < 3 * g.m + 1 := (Nat.div_lt_iff_lt_mul hn).mpr h
    have hj : j < g.n := Nat.mod_lt _ hn
    have he : i * g.n + j = x.1 := by rw [Nat.mul_comm]; exact Nat.div_add_mod ..
    by_cases h₁ : i < g.m
    · exact ⟨c i j, ⟨h₁, hj⟩, he⟩
    by_cases h₂ : i < 2 * g.m
    · refine ⟨Site.h (i - g.m) j, ⟨by omega, hj⟩, ?_⟩
      simpa only [num, index, Nat.add_sub_of_le (by omega : g.m ≤ i)]
    · refine ⟨v (i - 2 * g.m) j, ⟨by omega, hj⟩, ?_⟩
      simpa only [num, index, Nat.add_sub_of_le (by omega : 2 * g.m ≤ i)]
  · let r := (x.1 - (3 * g.m + 1) * g.n) / 3
    have hr : r < g.m := by unfold r; omega
    by_cases ha : g.num (a r) = x.1
    · exact ⟨a r, hr, ha⟩
    by_cases hb : g.num (b r) = x.1
    · exact ⟨b r, hr, hb⟩
    exact ⟨d r, hr, by simp only [num, index, r] at ha hb ⊢; omega⟩

end Board

/-! ### A finite straight-line drawing check

For each ordered pair of distinct local edges, find a linear functional separating the open
first segment from the closed second segment. The directions tested are the two coordinate
axes and the two edge normals. Different rectangles need only the coordinate axes.
-/

private abbrev Point := ℤ × ℤ
private abbrev Edge := Point × Point

private def xy (p : Point) : ℝ × ℝ := (p.1, p.2)

private def dot (u p : Point) : ℤ := u.1 * p.1 + u.2 * p.2

private def splitAt (u : Point) (e f : Edge) : Prop :=
  let k := min (dot u f.1) (dot u f.2)
  dot u e.1 ≤ k ∧ dot u e.2 ≤ k ∧ (dot u e.1 < k ∨ dot u e.2 < k)

private instance instSplitAt (u : Point) (e f : Edge) : Decidable (splitAt u e f) := by
  unfold splitAt; infer_instance

private def separate (e f : Edge) : Prop := ∃ u, splitAt u e f

private theorem linear_pos {p q t k : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hp : p ≤ k) (hq : q ≤ k) (h : p < k ∨ q < k) : p + t * (q - p) < k := by
  rcases h with h | h
  · nlinarith [mul_pos (sub_pos.mpr ht') (sub_pos.mpr h), mul_nonneg ht.le (sub_nonneg.mpr hq)]
  · nlinarith [mul_pos ht (sub_pos.mpr h), mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr hp)]

private theorem linear_le {p q t k : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hp : k ≤ p) (hq : k ≤ q) : k ≤ p + t * (q - p) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hp), mul_nonneg ht (sub_nonneg.mpr hq)]

private theorem endpoint {e f : Edge} (h : separate e f) {p : ℝ × ℝ}
    (he : p ∈ SimpleGraph.Segment (xy e.1) (xy e.2))
    (hf : p ∈ SimpleGraph.Segment (xy f.1) (xy f.2)) : p = xy e.1 ∨ p = xy e.2 := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨t, ht, ht', hx, hy⟩ := he
  obtain ⟨s, hs, hs', hx', hy'⟩ := hf
  rcases ht.eq_or_lt with h | h
  · left; subst t; exact Prod.ext (by simpa using hx) (by simpa using hy)
  rcases ht'.eq_or_lt with h' | h'
  · right; subst t; exact Prod.ext (by simpa using hx) (by simpa using hy)
  let k := min (dot u f.1) (dot u f.2)
  have he' := linear_pos (p := dot u e.1) (q := dot u e.2) (k := k) h h'
    (by exact_mod_cast hu.1) (by exact_mod_cast hu.2.1) (by exact_mod_cast hu.2.2)
  have hf' := linear_le (p := dot u f.1) (q := dot u f.2) (k := k) hs hs'
    (by exact_mod_cast (min_le_left _ _ : k ≤ dot u f.1))
    (by exact_mod_cast (min_le_right _ _ : k ≤ dot u f.2))
  simp only [xy] at hx hy hx' hy'
  unfold dot at he' hf'
  push_cast at he' hf'
  exfalso
  apply (not_lt_of_ge hf')
  convert he' using 1
  linear_combination (u.1 : ℝ) * (hx - hx') + (u.2 : ℝ) * (hy - hy')

private def normal (e : Edge) : Point := (e.1.2 - e.2.2, e.2.1 - e.1.1)

private def safe (e f : Edge) : Bool :=
  e == f || [normal e, normal f, (1, 0), (0, 1)].any fun u =>
    decide (splitAt u e f) || decide (splitAt (-u) e f)

private def inside (w l : ℤ) (e : Edge) : Bool :=
  decide (0 ≤ e.1.1 ∧ e.1.1 ≤ w ∧ 0 ≤ e.1.2 ∧ e.1.2 ≤ l ∧
    0 ≤ e.2.1 ∧ e.2.1 ≤ w ∧ 0 ≤ e.2.2 ∧ e.2.2 ≤ l ∧
    0 < e.1.1 + e.2.1 ∧ e.1.1 + e.2.1 < 2 * w ∧
    0 < e.1.2 + e.2.2 ∧ e.1.2 + e.2.2 < 2 * l)

private def checkBox (w l : ℤ) (es : List Edge) : Bool :=
  es.all fun e => inside w l e && es.all (safe e)

private def wheels (pass : Bool) : List Edge :=
  [((1, 2), (0, 2)), ((1, 2), (2, 0)), ((1, 2), (2, 4)),
   ((0, 2), (2, 0)), ((0, 2), (2, 4))] ++
   if pass then [((1, 2), (4, 2)), ((4, 2), (2, 0)), ((4, 2), (2, 4))]
   else [((2, 0), (2, 4))]

private def selectors : List Edge :=
  [((1, 2), (3, 6)), ((1, 2), (1, 10)), ((3, 6), (1, 10)),
   ((6, 1), (6, 3)), ((6, 1), (1, 2)), ((6, 3), (1, 2)),
   ((6, 1), (9, 2)), ((6, 3), (9, 2)),
   ((6, 5), (6, 7)), ((6, 5), (3, 6)), ((6, 7), (3, 6)),
   ((6, 5), (9, 6)), ((6, 7), (9, 6)),
   ((6, 9), (6, 11)), ((6, 9), (1, 10)), ((6, 11), (1, 10)),
   ((6, 9), (9, 10)), ((6, 11), (9, 10))]

set_option maxHeartbeats 800000 in
-- The kernel checks all ordered pairs of the 18 selector and diamond edges.
private theorem check_selectors : checkBox 9 12 selectors = true := by decide +kernel

private theorem check_wheels (b : Bool) : checkBox 4 4 (wheels b) = true := by
  cases b <;> decide +kernel

private inductive Box
  | start (k : ℕ)
  | cell (r j : ℕ)

namespace Box

private def origin : Box → Point
  | start k => (-1, 12 * k)
  | cell r j => (8 + 4 * j, 4 * r)

private def width : Box → ℤ
  | start _ => 9
  | cell .. => 4

private def height : Box → ℤ
  | start _ => 12
  | cell .. => 4

private def localEdges (g : Board) : Box → List Edge
  | start _ => selectors
  | cell r j => wheels (decide (j < g.atRow r))

private theorem checked (g : Board) (z : Box) :
    checkBox z.width z.height (z.localEdges g) = true := by
  cases z
  · exact check_selectors
  · exact check_wheels _

private def fits (z : Box) (g : Board) (e : Edge) : Prop :=
  (e.1 - z.origin, e.2 - z.origin) ∈ z.localEdges g

private theorem disjoint {z y : Box} (h : z ≠ y) :
    z.origin.1 + z.width ≤ y.origin.1 ∨ y.origin.1 + y.width ≤ z.origin.1 ∨
    z.origin.2 + z.height ≤ y.origin.2 ∨ y.origin.2 + y.height ≤ z.origin.2 := by
  cases z <;> cases y <;> simp [origin, width, height] at * <;> omega

private theorem translate (u p v : Point) : dot u (p - v) = dot u p - dot u v := by
  simp [dot]; ring

private theorem split_shift {u o : Point} {e f : Edge}
    (h : splitAt u (e.1 - o, e.2 - o) (f.1 - o, f.2 - o)) : separate e f := by
  refine ⟨u, ?_⟩
  simp only [splitAt, translate] at h ⊢
  omega

private theorem avoids {z y : Box} {g : Board} {e f : Edge}
    (he : z.fits g e) (hf : y.fits g f) (hne : e ≠ f) : separate e f := by
  have hi := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (checked g z) _ he)
  by_cases h : z = y
  · subst y
    have ok := List.all_eq_true.mp hi.2 _ hf
    simp only [safe, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq, sub_left_inj,
      List.any_eq_true, decide_eq_true_eq] at ok
    rcases ok with ⟨h, k⟩ | ⟨u, _, h | h⟩
    · exact (hne (Prod.ext h k)).elim
    · exact split_shift h
    · exact split_shift h
  have hj := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (checked g y) _ hf)).1
  have hi' := hi.1
  simp only [inside, Prod.fst_sub, Prod.snd_sub, decide_eq_true_eq] at hi' hj
  rcases disjoint h with h | h | h | h
  · refine ⟨(1, 0), ?_⟩; simp [splitAt, dot]; omega
  · refine ⟨(-1, 0), ?_⟩; simp [splitAt, dot]; omega
  · refine ⟨(0, 1), ?_⟩; simp [splitAt, dot]; omega
  · refine ⟨(0, -1), ?_⟩; simp [splitAt, dot]; omega

end Box

private def pos : Site → Point
  | a r => (if r % 3 = 1 then 2 else 0, 4 * r + 2)
  | b r => (5, 4 * r + 1)
  | d r => (5, 4 * r + 3)
  | h r j => (8 + 4 * j, 4 * r + 2)
  | v r j => (10 + 4 * j, 4 * r)
  | c r j => (9 + 4 * j, 4 * r + 2)

private theorem pos_inj : Function.Injective pos := by
  intro x y eq
  cases x <;> cases y <;> simp only [pos, Prod.mk.injEq] at eq <;>
    (try split_ifs at eq) <;> simp <;> omega

private theorem xy_inj : Function.Injective xy := by
  intro x y h
  simpa [xy, Prod.ext_iff] using h

namespace Board

variable {g : Board}

private theorem wheel_fits {r j : ℕ} {p z : Site} {i k l w : ℤ}
    (h₁ : pos p = (8 + 4 * j + i, 4 * r + k)) (h₂ : pos z = (8 + 4 * j + l, 4 * r + w))
    (he : ((i, k), (l, w)) ∈ wheels (decide (j < g.atRow r))) :
    (Box.cell r j).fits g (pos p, pos z) := by
  simpa only [Box.fits, Box.origin, Box.localEdges, h₁, h₂, Prod.mk_sub_mk,
    add_sub_cancel_left] using he

private theorem fits_start {r : ℕ} {p z : Site} {i k l w : ℤ}
    (h₁ : pos p = (i - 1, 12 * (r / 3 : ℕ) + k))
    (h₂ : pos z = (l - 1, 12 * (r / 3 : ℕ) + w))
    (he : ((i, k), (l, w)) ∈ selectors) : (Box.start (r / 3)).fits g (pos p, pos z) := by
  simp only [Box.fits, Box.origin, Box.localEdges, h₁, h₂, Prod.mk_sub_mk,
    sub_neg_eq_add, sub_add_cancel, add_sub_cancel_left]
  exact he

private theorem arc_fits {p z : Site} (he : g.arc p z) :
    ∃ box : Box, box.fits g (pos p, pos z) := by
  cases p <;> cases z <;> simp only [arc] at he
  case h.v r i u j =>
    refine ⟨.cell r j, ?_⟩
    rcases he with ⟨rfl | rfl, rfl | ⟨rfl, lt⟩⟩
    · apply wheel_fits (i := 0) (k := 2) (l := 2) (w := 0) <;> simp [pos, wheels]; omega
    · apply wheel_fits (i := 4) (k := 2) (l := 2) (w := 0) <;> simp [pos, wheels, lt] <;> omega
    · apply wheel_fits (i := 0) (k := 2) (l := 2) (w := 4) <;> simp [pos, wheels]; omega
    · apply wheel_fits (i := 4) (k := 2) (l := 2) (w := 4) <;> simp [pos, wheels, lt] <;> omega
  case v.v r i u j =>
    obtain ⟨rfl, rfl, eq⟩ := he
    refine ⟨.cell r i, ?_⟩
    · apply wheel_fits (i := 2) (k := 0) (l := 2) (w := 4) <;> simp [pos, wheels, eq] <;> omega
  case c.h r j u k =>
    refine ⟨.cell r j, ?_⟩
    rcases he with ⟨rfl, rfl | ⟨rfl, lt⟩⟩
    · apply wheel_fits (i := 1) (k := 2) (l := 0) (w := 2) <;> simp [pos, wheels]; omega
    · apply wheel_fits (i := 1) (k := 2) (l := 4) (w := 2) <;> simp [pos, wheels, lt] <;> omega
  case c.v r j u k =>
    refine ⟨.cell r j, ?_⟩
    rcases he with ⟨rfl | rfl, rfl⟩
    · apply wheel_fits (i := 1) (k := 2) (l := 2) (w := 0) <;> simp [pos, wheels] <;> omega
    · apply wheel_fits (i := 1) (k := 2) (l := 2) (w := 4) <;> simp [pos, wheels] <;> omega
  case a.a r u =>
    refine ⟨.start (r / 3), ?_⟩
    have : r % 3 = 0 ∧ u % 3 = 1 ∨ r % 3 = 0 ∧ u % 3 = 2 ∨
        r % 3 = 1 ∧ u % 3 = 2 := by omega
    rcases this with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩
    · apply fits_start (i := 1) (k := 2) (l := 3) (w := 6) <;>
        first | decide | simp [pos, h, k]; omega
    · apply fits_start (i := 1) (k := 2) (l := 1) (w := 10) <;>
        first | decide | simp [pos, h, k]; omega
    · apply fits_start (i := 3) (k := 6) (l := 1) (w := 10) <;>
        first | decide | simp [pos, h, k]; omega
  all_goals
    obtain ⟨rfl, rfl⟩ := he
    rename_i r
    refine ⟨.start (r / 3), ?_⟩
    have rr : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
    rcases rr with hr | hr | hr
    all_goals
      have eq : (r : ℤ) = 3 * (↑(r / 3 : ℕ) : ℤ) + ↑(r % 3 : ℕ) := by omega
      simp only [Box.fits, Box.origin, Box.localEdges, pos, hr, Prod.mk_sub_mk]
      rw [hr] at eq
      simp only [eq, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      ring_nf
      decide

private theorem reverse_segment {x y p : ℝ × ℝ} (h : p ∈ SimpleGraph.Segment x y) :
    p ∈ SimpleGraph.Segment y x := by
  obtain ⟨t, ht, ht', h₁, h₂⟩ := h
  exact ⟨1 - t, by linarith, by linarith, by rw [h₁]; ring, by rw [h₂]; ring⟩

private theorem meet {x y z w : Site} (h₁ : g.arc x y) (h₂ : g.arc z w)
    (hne : ({x, y} : Set Site) ≠ {z, w}) {p : ℝ × ℝ}
    (h : p ∈ SimpleGraph.Segment (xy (pos x)) (xy (pos y)))
    (k : p ∈ SimpleGraph.Segment (xy (pos z)) (xy (pos w))) :
    p = xy (pos x) ∨ p = xy (pos y) := by
  obtain ⟨a, ha⟩ := arc_fits h₁
  obtain ⟨b, hb⟩ := arc_fits h₂
  refine endpoint (a.avoids ha hb ?_) h k
  intro e
  obtain ⟨rfl, rfl⟩ := And.intro (pos_inj (Prod.mk.inj e).1) (pos_inj (Prod.mk.inj e).2)
  exact hne rfl

private theorem meets {x y z w : Site} (h₁ : g.adj x y) (h₂ : g.adj z w)
    (hne : ({x, y} : Set Site) ≠ {z, w}) {p : ℝ × ℝ}
    (h : p ∈ SimpleGraph.Segment (xy (pos x)) (xy (pos y)))
    (k : p ∈ SimpleGraph.Segment (xy (pos z)) (xy (pos w))) :
    p = xy (pos x) ∨ p = xy (pos y) := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact meet h₁ h₂ hne h k
  · exact meet h₁ h₂ (by rwa [Set.pair_comm w]) h (reverse_segment k)
  · exact (meet h₁ h₂ (by rwa [Set.pair_comm y]) (reverse_segment h) k).symm
  · rw [Set.pair_comm x, Set.pair_comm z] at hne
    exact (meet h₁ h₂ hne (reverse_segment h) (reverse_segment k)).symm

private theorem planar {α : Type} (G : SimpleGraph α) (f : α → Site) (hf : Function.Injective f)
    (ha : ∀ {x y}, G.Adj x y → g.adj (f x) (f y)) : G.IsPlanar := by
  have inj := xy_inj.comp (pos_inj.comp hf)
  refine Or.inr ⟨_, inj, fun _ _ h => inj.ne h.ne, ?_⟩
  intro x y z w h₁ h₂ hn p hp
  have ne : ({f x, f y} : Set Site) ≠ {f z, f w} := by
    intro hh
    apply hn
    exact (Set.image_injective.mpr hf) (by simpa using hh)
  exact ⟨meets (ha h₁) (ha h₂) ne hp.1 hp.2, meets (ha h₂) (ha h₁) ne.symm hp.2 hp.1⟩

/-! ### Reading choices from a triangle factor -/

-- `same` relates sites covered by the same triangle. In particular no two centers can be
-- related, even when they have a common neighbor.
private structure Factor (g : Board) where
  same : Site → Site → Prop
  left : ∀ {x y}, same x y → g.valid x
  sym : ∀ {x y}, same x y → same y x
  trans : ∀ {x y z}, same x y → same y z → same x z
  room : ∀ {x}, g.valid x → ∃ y z, g.adj x y ∧ g.adj x z ∧ g.adj y z ∧
    ∀ p, same x p ↔ p = x ∨ p = y ∨ p = z

namespace Factor

variable (f : Factor g) {r j : ℕ}

private theorem link {x y} (e : f.same x y) (hn : x ≠ y) : g.adj x y := by
  obtain ⟨u, v, hu, hv, _, h⟩ := f.room (f.left e)
  rcases (h _).mp e with h | rfl | rfl
  · exact (hn h.symm).elim
  · exact hu
  · exact hv

private theorem centers {u k : ℕ} (e : f.same (c r j) (c u k)) : r = u ∧ j = k := by
  by_contra hn
  have := f.link e (by simpa using hn)
  simp [adj, arc] at this

private theorem diamond (hr : r < g.m) :
    f.same (b r) (d r) ∧ (f.same (b r) (h r 0) ↔ ¬ f.same (b r) (a r)) := by
  obtain ⟨x, y, hx, hy, hz, e⟩ := f.room (x := b r) hr
  cases x <;> cases y <;> simp [adj, arc] at hx hy hz <;> simp [e] <;> omega

private theorem selected (hr : r < g.m) :
    ¬ f.same (b r) (a r) → ∀ u, u / 3 = r / 3 → f.same (a r) (a u) := by
  intro hn u hu
  have hd : ¬ f.same (a r) (d r) := fun e => hn (f.trans (f.diamond hr).1 (f.sym e))
  have hb : ¬ f.same (a r) (b r) := fun e => hn (f.sym e)
  obtain ⟨x, y, hx, hy, hz, e⟩ := f.room (x := a r) hr
  rw [e] at hd hb ⊢
  cases x <;> cases y <;> simp [adj, arc] at hx hy hz <;> simp at hd hb ⊢ <;> omega

private def pick (k : ℕ) := ¬ f.same (b (3 * k)) (a (3 * k))

private theorem start (hr : r < g.m) : f.same (b r) (h r 0) ↔ f.pick (r / 3) := by
  rw [(f.diamond hr).2, pick]
  have aux (i k : ℕ) (hi : i < g.m) (hk : k / 3 = i / 3)
      (h : ¬ f.same (b i) (a i)) : ¬ f.same (b k) (a k) := by
    intro e
    have ha := f.trans e (f.sym (f.selected hi h k hk))
    have he := f.link ha (by simp)
    have : k = i := by simpa [adj, arc] using he
    exact h (this ▸ e)
  exact ⟨aux _ _ hr (by omega), aux _ _ (by omega) (by omega)⟩

private def both (r j : ℕ) := f.same (c r j) (v r j) ∧ f.same (c r j) (v (r+1) j)

private theorem cell (hr : r < g.m) (hj : j < g.n) :
    (f.same (c r j) (v r j) ∨ f.same (c r j) (v (r+1) j)) ∧
    (f.both r j → j = g.atRow r) ∧
    (f.same (c r j) (h r (j+1)) → j < g.atRow r) ∧
    (¬ f.same (c r j) (h r j) ↔ f.both r j ∨ f.same (c r j) (h r (j+1))) := by
  obtain ⟨x, y, hx, hy, hz, e⟩ := f.room (x := c r j) ⟨hr, hj⟩
  cases x <;> cases y <;> simp only [adj, arc, false_or, or_false] at hx hy hz
  all_goals
    simp only [both, e, reduceCtorEq, Site.h.injEq, Site.v.injEq, false_or, or_false]
    first | omega | grind

-- A target cell also has an outer triangle. It cannot be used: the enclosed center
-- must consume at least one of its two vertical ports.
private theorem vv {u k : ℕ} (h : f.same (v r j) (v u k)) (hne : v r j ≠ v u k) :
    ∃ i, f.same (v r j) (c i j) := by
  have hr := f.left h
  have hu := f.left (f.sym h)
  simp only [valid] at hr hu
  have he := f.link h hne
  simp only [adj, arc] at he
  rcases he with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
  · refine ⟨r, ?_⟩
    rcases (f.cell (by omega : r < g.m) hr.2).1 with e | e
    · exact f.sym e
    · exact f.trans h (f.sym e)
  · refine ⟨u, ?_⟩
    rcases (f.cell (by omega : u < g.m) hu.2).1 with e | e
    · exact f.trans h (f.sym e)
    · exact f.sym e

private theorem vert (hr : r ≤ g.m) (hj : j < g.n) :
    ∃ i, f.same (c i j) (v r j) ∧ (r = i ∨ r = i + 1) ∧ i < g.m := by
  have aux : ∃ i k, f.same (v r j) (c i k) := by
    obtain ⟨x, y, hx, hy, hz, e⟩ := f.room (x := v r j) ⟨hr, hj⟩
    have ex := (e x).mpr (Or.inr (Or.inl rfl))
    have ey := (e y).mpr (Or.inr (Or.inr rfl))
    have xn := ne hx
    have yn := ne hy
    cases x <;> cases y <;> simp [adj, arc] at hx hy hz
    all_goals first
      | exact ⟨_, _, ex⟩
      | exact ⟨_, _, ey⟩
      | exact ⟨_, _, (f.vv ex xn).choose_spec⟩
      | exact ⟨_, _, (f.vv ey yn).choose_spec⟩
  obtain ⟨i, k, h⟩ := aux
  have hi : i < g.m ∧ k < g.n := f.left (f.sym h)
  have e := f.link (f.sym h) (by simp)
  simp only [adj, arc, or_false] at e
  obtain ⟨hu, rfl⟩ := e
  exact ⟨i, f.sym h, hu, hi.1⟩

private theorem horiz (hr : r < g.m) (hj : j < g.n) :
    ¬ f.same (c r j) (h r j) ↔
      (j = 0 ∧ f.pick (r / 3)) ∨ (0 < j ∧ f.same (c r (j-1)) (h r j)) := by
  have aux : f.same (h r j) (b r) ∨ ∃ i, f.same (h r j) (c r i) := by
    have center {i k} (e : f.same (h r j) (c i k)) : ∃ u, f.same (h r j) (c r u) := by
      have z := f.link (f.sym e) (by simp)
      simp only [adj, arc, or_false] at z
      exact ⟨k, z.1 ▸ e⟩
    have vertical {i k} (e : f.same (h r j) (v i k)) : ∃ u, f.same (h r j) (c r u) := by
      have hv : i ≤ g.m ∧ k < g.n := f.left (f.sym e)
      obtain ⟨u, hu, _⟩ := f.vert hv.1 hv.2
      exact center (f.trans e (f.sym hu))
    obtain ⟨x, y, hx, hy, hz, e⟩ := f.room (x := h r j) ⟨hr, hj⟩
    have ex := (e x).mpr (Or.inr (Or.inl rfl))
    cases x <;> simp only [adj, arc, false_or, or_false] at hx
    · exact Or.inl (hx.1 ▸ ex)
    · exact Or.inl (f.trans (hx.1 ▸ ex) (f.sym (f.diamond hr).1))
    · exact Or.inr (vertical ex)
    · exact Or.inr (center ex)
  constructor
  · intro hn
    rcases aux with h | ⟨i, hi⟩
    · have z := f.link h (by simp)
      simp only [adj, arc, false_or, true_and] at z
      subst j
      exact Or.inl ⟨rfl, (f.start hr).mp (f.sym h)⟩
    · have z := f.link hi (by simp)
      simp only [adj, arc, false_or, true_and] at z
      rcases z with rfl | ⟨rfl, _⟩
      · exact (hn (f.sym hi)).elim
      · exact Or.inr ⟨by omega, f.sym hi⟩
  · rintro (⟨rfl, hp⟩ | ⟨hj', he⟩) h
    · have := f.link (f.trans h (f.sym ((f.start hr).mpr hp))) (by simp)
      simp [adj, arc] at this
    · have := f.centers (f.trans h (f.sym he))
      omega

private theorem enters (hr : r < g.m) (hj : j ≤ g.atRow r) :
    ¬ f.same (c r j) (h r j) ↔ f.pick (r / 3) := by
  have ht := g.bound r hr
  change g.atRow r < g.n at ht
  induction j with
  | zero => simp [f.horiz hr (by omega : 0 < g.n)]
  | succ j ih =>
    have h := f.cell hr (by omega : j < g.n)
    have hn : ¬ f.both r j := fun e => (by have := h.2.1 e; omega)
    rw [f.horiz hr (by omega : j + 1 < g.n)]
    have e : (¬ f.same (c r j) (Site.h r j)) ↔ f.pick (r / 3) := ih (by omega)
    simpa [hn] using (h.2.2.2.symm.trans e)

private theorem double_iff (hr : r < g.m) (hj : j < g.n) :
    f.both r j ↔ f.pick (r / 3) ∧ g.atRow r = j := by
  have h := f.cell hr hj
  constructor
  · intro hb
    have e := h.2.1 hb
    exact ⟨(f.enters hr e.le).mp (h.2.2.2.mpr (Or.inl hb)), e.symm⟩
  · rintro ⟨hp, eq⟩
    exact (h.2.2.2.mp ((f.enters hr eq.ge).mpr hp)).resolve_right fun e => by
      have := h.2.2.1 e
      omega

private theorem column (hj : j < g.n) : ∃! r, r < g.m ∧ f.both r j := by
  classical
  let P (i : ℕ) := i < g.m ∧ f.same (c i j) (v (i+1) j)
  have hex : ∃ i, P i := by
    obtain ⟨i, h, eq, hi⟩ := f.vert (le_refl g.m) hj
    exact ⟨i, hi, by rwa [show i + 1 = g.m by omega]⟩
  let k := Nat.find hex
  have hk : P k := Nat.find_spec hex
  have htop : f.same (c k j) (v k j) := by
    obtain ⟨i, h, e | e, hi⟩ := f.vert hk.1.le hj
    · subst i; exact h
    · have hli : P i := ⟨hi, by rwa [← e]⟩
      have : k ≤ i := Nat.find_min' hex hli
      omega
  have chain (i : ℕ) (hli : k ≤ i) (hi : i < g.m) : P i := by
    induction i, hli using Nat.le_induction with
    | base => exact hk
    | succ i _ ih =>
      have prev := (ih (by omega)).2
      refine ⟨hi, ((f.cell hi hj).1.resolve_left fun e => ?_)⟩
      have := f.centers (f.trans e (f.sym prev))
      omega
  refine ⟨k, ⟨hk.1, htop, hk.2⟩, ?_⟩
  rintro i ⟨hi, hu, hd⟩
  have hki : k ≤ i := Nat.find_min' hex (show P i from ⟨hi, hd⟩)
  by_contra ne
  have prev := (chain (i-1) (by omega) (by omega)).2
  rw [show i - 1 + 1 = i by omega] at prev
  have := f.centers (f.trans hu (f.sym prev))
  omega

include f in
private theorem choice : Choice g.n g.t := by
  refine ⟨f.pick, fun j hj => ?_⟩
  obtain ⟨r, ⟨hr, hd⟩, hu⟩ := f.column hj
  exact ⟨r, ⟨hr, (f.double_iff hr hj).mp hd⟩, fun i hi =>
    hu i ⟨hi.1, (f.double_iff hi.1 hj).mpr hi.2⟩⟩

end Factor

/-! ### Building a factor from a choice of rows -/

private structure Routing (g : Board) where
  pick : ℕ → Prop
  turn : ℕ → ℕ
  lt : ∀ j < g.n, turn j < g.m
  spec : ∀ r < g.m, ∀ j < g.n, r = turn j ↔ pick (r / 3) ∧ g.atRow r = j

private theorem route (h : Choice g.n g.t) : Nonempty (Routing g) := by
  classical
  obtain ⟨p, hp⟩ := h
  let k := fun j => if e : j < g.n then (hp j e).choose else 0
  refine ⟨p, k, fun j hj => ?_, fun r hr j hj => ?_⟩
  · simpa [k, hj] using (hp j hj).choose_spec.1.1
  · rw [show k j = (hp j hj).choose by simp [k, hj]]
    exact ⟨fun e => e.symm ▸ (hp j hj).choose_spec.1.2,
      fun e => (hp j hj).choose_spec.2 r ⟨hr, e⟩⟩

namespace Routing

variable (s : Routing g)

open Classical in
private noncomputable def block : Site → List Site
  | a r => if r % 3 = 0 ∧ s.pick (r / 3) then [a r, a (r+1), a (r+2)] else []
  | b r => [b r, d r, if s.pick (r / 3) then h r 0 else a r]
  | c r j => [c r j, if r = s.turn j then v (r+1) j else
      if s.pick (r / 3) ∧ j < g.atRow r then h r (j+1) else h r j,
      if r ≤ s.turn j then v r j else v (r+1) j]
  | _ => []

open Classical in
private noncomputable def owner : Site → Site
  | a r => if s.pick (r / 3) then a (3 * (r / 3)) else b r
  | b r | d r => b r
  | c r j => c r j
  | h r j => if s.pick (r / 3) ∧ j ≤ g.atRow r then
      if j = 0 then b r else c r (j-1) else c r j
  | v r j => if r ≤ s.turn j then c r j else c (r-1) j

private theorem owner_valid {x} (hx : g.valid x) : g.valid (s.owner x) := by
  cases x <;> simp only [valid] at hx <;> simp only [owner]
  case v r j => have := s.lt _ hx.2; split_ifs <;> simp only [valid] <;> omega
  all_goals (try split_ifs) <;> simp only [valid] <;> omega

set_option maxHeartbeats 600000 in
-- Check all combinations of the horizontal choice and the vertical turn position.
private theorem block_spec {o} (ho : g.valid o) :
    s.block o = [] ∨ ∃ x y z, s.block o = [x, y, z] ∧ g.valid x ∧ g.valid y ∧ g.valid z ∧
      g.adj x y ∧ g.adj x z ∧ g.adj y z := by
  cases o <;> simp only [valid] at ho <;> simp only [block]
  case a r =>
    have hh : 3 ∣ g.m := g.groups
    split
    · right; refine ⟨_, _, _, rfl, ?_⟩; simp [valid, adj, arc]; omega
    · exact Or.inl rfl
  case b r =>
    have ht := g.bound r ho
    right; refine ⟨_, _, _, rfl, ?_⟩; split_ifs <;> simp [valid, adj, arc] <;> omega
  case c r j =>
    have ht : g.atRow r < g.n := g.bound r ho.1
    have h := s.spec r ho.1 j ho.2
    right; refine ⟨_, _, _, rfl, ?_⟩
    split_ifs <;> simp [valid, adj, arc] <;> grind
  all_goals exact Or.inl trivial

private theorem owns_cell {r j : ℕ} (hr : r < g.m) (hj : j < g.n) (x : Site) :
    x ∈ s.block (c r j) ↔ s.owner x = c r j := by
  have eq := s.spec r hr j hj
  cases x <;> simp only [block, owner, List.mem_cons, List.not_mem_nil, or_false]
  all_goals grind

private theorem owns {o x} (ho : g.valid o) : x ∈ s.block o ↔ s.owner x = o := by
  cases o
  case c => exact s.owns_cell ho.1 ho.2 x
  all_goals cases x <;> simp [block, owner] <;> grind

end Routing

/-! ### Transfer between sites and the list of triples in the decision problem -/

private structure Label (g : Board) (i : PartitionIntoTrianglesInstance) where
  name : Fin i.1 → Site
  injective : Function.Injective name
  valid : ∀ x, g.valid (name x)
  covers : ∀ p, g.valid p → ∃ x, name x = p
  edge : ∀ x y, (Graph i).Adj x y ↔ g.adj (name x) (name y)

namespace Label

variable {i : PartitionIntoTrianglesInstance} (l : Label g i)

private theorem unique {ts : List (List Site)} (nd : ts.flatten.Nodup) {u w x}
    (hu : u ∈ ts) (hw : w ∈ ts) (hxu : x ∈ u) (hxw : x ∈ w) : u = w := by
  have d := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp nd).2
  obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hw
  rcases lt_trichotomy r s with h | rfl | h
  · exact (List.disjoint_left.mp (d r s hr hs h) hxu hxw).elim
  · rfl
  · exact (List.disjoint_left.mp (d s r hs hr h) hxw hxu).elim

include l in
private theorem read (h : PartitionIntoTrianglesFeasible i) : Choice g.n g.t := by
  obtain ⟨ts, perm, shape, clique⟩ := h
  let bs := ts.map (List.map l.name)
  have flat : bs.flatten.Perm ((List.finRange i.1).map l.name) := by
    simpa only [bs, List.map_flatten] using perm.map l.name
  have nd := flat.nodup_iff.mpr ((List.nodup_finRange _).map l.injective)
  have mem (x : Site) : x ∈ bs.flatten ↔ g.valid x := by
    rw [flat.mem_iff, List.mem_map]
    exact ⟨by rintro ⟨a, _, rfl⟩; exact l.valid a, fun hx => by
      obtain ⟨a, rfl⟩ := l.covers x hx
      exact ⟨a, List.mem_finRange _, rfl⟩⟩
  let same (x y : Site) := ∃ t ∈ bs, x ∈ t ∧ y ∈ t
  suffices Nonempty (Factor g) from this.elim fun f => f.choice
  refine ⟨same, ?_, ?_, ?_, ?_⟩
  · rintro x y ⟨t, ht, hx, _⟩
    exact (mem x).mp (List.mem_flatten.mpr ⟨t, ht, hx⟩)
  · rintro x y ⟨t, ht, hx, hy⟩
    exact ⟨t, ht, hy, hx⟩
  · rintro x y z ⟨t, ht, hx, hy⟩ ⟨w, hw, hy', hz⟩
    obtain rfl := unique nd ht hw hy hy'
    exact ⟨t, ht, hx, hz⟩
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := List.mem_flatten.mp ((mem x).mpr hx)
    have eq (y) : same x y ↔ y ∈ t := by
      constructor
      · rintro ⟨w, hw, hxw, hyw⟩
        rwa [unique nd ht hw hxt hxw]
      · exact fun hy => ⟨t, ht, hxt, hy⟩
    have hn := (List.nodup_flatten.mp nd).1 _ ht
    have ha : ∀ p ∈ t, ∀ q ∈ t, p ≠ q → g.adj p q := by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      intro p hp q hq hne
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
      exact (l.edge a b).mp (clique u hu a ha b hb (fun e => hne (congrArg _ e)))
    have hl : t.length = 3 := by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      rw [List.length_map]; exact (shape u hu).1
    have tri : ∃ y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ∀ p, p ∈ t ↔ p = x ∨ p = y ∨ p = z := by
      rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨w, t⟩⟩⟩⟩ <;> simp at hl
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true] at hn hxt
      rcases hxt with rfl | rfl | rfl
      · exact ⟨b, d, hn.1.1, hn.1.2, hn.2, by simp⟩
      · exact ⟨a, d, Ne.symm hn.1.1, hn.2, hn.1.2, by simp [or_comm, or_left_comm]⟩
      · exact ⟨a, b, Ne.symm hn.1.2, Ne.symm hn.2, hn.1.1, by simp [or_comm, or_left_comm]⟩
    obtain ⟨y, z, xy, xz, yz, he⟩ := tri
    have hy := (he y).mpr (Or.inr (Or.inl rfl))
    have hz := (he z).mpr (Or.inr (Or.inr rfl))
    exact ⟨y, z, ha _ hxt _ hy xy, ha _ hxt _ hz xz, ha _ hy _ hz yz,
      fun p => (eq p).trans (he p)⟩

include l in
private theorem write (h : Choice g.n g.t) : PartitionIntoTrianglesFeasible i := by
  classical
  obtain ⟨s⟩ := route h
  by_cases h₀ : Nonempty (Fin i.1)
  · let idOf := Function.invFun l.name
    have inv : Function.LeftInverse idOf l.name := Function.leftInverse_invFun l.injective
    have back {x} (hx : g.valid x) : l.name (idOf x) = x := by
      obtain ⟨a, rfl⟩ := l.covers x hx
      rw [inv a]
    let os := ((List.finRange i.1).map l.name).filter fun o => decide (s.block o ≠ [])
    have mem (o) : o ∈ os ↔ g.valid o ∧ s.block o ≠ [] := by
      simp only [os, List.mem_filter, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
      exact and_congr ⟨by rintro ⟨a, rfl⟩; exact l.valid a, l.covers o⟩ Iff.rfl
    let bs := os.map fun o => (s.block o).map idOf
    have spec (o) (ho : o ∈ os) :=
      (s.block_spec ((mem o).mp ho).1).resolve_left ((mem o).mp ho).2
    have of_mem {o x} (ho : o ∈ os) (hx : x ∈ (s.block o).map idOf) : s.owner (l.name x) = o := by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have hv : g.valid y := by
        obtain ⟨a, b, c, e, ha, hb, hc, _⟩ := spec o ho
        rw [e] at hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      rw [back hv]
      exact (s.owns ((mem o).mp ho).1).mp hy
    have tri (t) (ht : t ∈ bs) : (t.length = 3 ∧ t.Nodup) ∧
        ∀ x ∈ t, ∀ y ∈ t, x ≠ y → (Graph i).Adj x y := by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ht
      obtain ⟨x, y, z, e, hx, hy, hz, xy, xz, yz⟩ := spec o ho
      have adj {p q} (hp : g.valid p) (hq : g.valid q) (ha : g.adj p q) :
          (Graph i).Adj (idOf p) (idOf q) := (l.edge _ _).mpr (by rwa [back hp, back hq])
      have a := adj hx hy xy
      have b := adj hx hz xz
      have c := adj hy hz yz
      rw [e]
      constructor
      · simp [a.ne, b.ne, c.ne]
      · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) hn <;>
          first | contradiction | assumption | exact a.symm | exact b.symm | exact c.symm
    refine ⟨bs, ?_, fun t ht => (tri t ht).1, fun t ht => (tri t ht).2⟩
    have nd : bs.flatten.Nodup := by
      refine List.nodup_flatten.mpr ⟨fun t ht => (tri t ht).1.2, List.pairwise_map.mpr ?_⟩
      have hnod : os.Nodup := ((List.nodup_finRange _).map l.injective).filter _
      apply hnod.pairwise_of_forall_ne
      intro o ho u hu hne
      exact List.disjoint_left.mpr fun _ hx hy => hne ((of_mem ho hx).symm.trans (of_mem hu hy))
    apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange _)).mpr
    intro x
    have ho := s.owner_valid (l.valid x)
    have he := (s.owns ho).mpr (show s.owner (l.name x) = s.owner (l.name x) from rfl)
    have hmem := (mem _).mpr ⟨ho, fun e => by rw [e] at he; simp at he⟩
    exact iff_of_true (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hmem,
      List.mem_map.mpr ⟨_, he, inv x⟩⟩) (List.mem_finRange x)
  · have hn : i.1 = 0 := by
      by_contra hne
      exact h₀ ⟨⟨0, Nat.pos_of_ne_zero hne⟩⟩
    have e : List.finRange i.1 = [] := List.eq_nil_of_length_eq_zero (by simp [hn])
    exact ⟨[], by rw [e]; simp, by simp, by simp⟩

end Label

end Board

/-! ### Emitting a simple edge list -/

private abbrev Edges := List (ℕ × ℕ)

private def cellSites (r j t : ℕ) : List (Site × Site) :=
  [(c r j, h r j), (c r j, v r j), (c r j, v (r+1) j),
    (h r j, v r j), (h r j, v (r+1) j)] ++
    if j < t then [(c r j, h r (j+1)), (h r (j+1), v r j), (h r (j+1), v (r+1) j)]
    else if j = t then [(v r j, v (r+1) j)] else []

private def startSites (r : ℕ) : List (Site × Site) :=
  [(b r, a r), (d r, a r), (b r, d r), (b r, h r 0), (d r, h r 0)] ++
    if r / 3 * 3 = r then [(a r, a (r+1)), (a r, a (r+2)), (a (r+1), a (r+2))] else []

private def sites (n : ℕ) (t : List ℕ) :=
  t.zipIdx.flatMap fun x => startSites x.2 ++
    (List.range n).flatMap (fun j => cellSites x.2 j x.1)

namespace Board

variable {g : Board}

private theorem mem_sites {p z : Site} : (p, z) ∈ sites g.n g.t ↔
    ∃ r < g.m, (p, z) ∈ startSites r ∨ ∃ j < g.n, (p, z) ∈ cellSites r j (g.atRow r) := by
  simp only [sites, List.mem_flatMap, List.mem_append, List.mem_range]
  constructor
  · rintro ⟨⟨t, r⟩, he, hz⟩
    obtain ⟨_, hr, e⟩ := List.mem_zipIdx he
    simp only [Nat.zero_add, Nat.sub_zero] at hr e
    refine ⟨r, hr, ?_⟩
    simpa only [atRow, target, List.getD_eq_getElem _ _ hr, e] using hz
  · rintro ⟨r, hr, hz⟩
    have hr' : r < (g.t.zipIdx 0).length := by simpa [m] using hr
    refine ⟨_, List.getElem_mem hr', ?_⟩
    rw [List.getElem_zipIdx hr', Nat.zero_add]
    simpa only [atRow, target, List.getD_eq_getElem _ _ hr] using hz

private theorem sites_valid {p z : Site} (he : (p, z) ∈ sites g.n g.t) :
    g.valid p ∧ g.valid z ∧ g.arc p z := by
  obtain ⟨r, hr, h | ⟨j, hj, h⟩⟩ := mem_sites.mp he
  · have ht := g.bound r hr
    have hm : 3 ∣ g.m := g.groups
    unfold startSites at h
    split_ifs at h <;> simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at h <;> (repeat' apply Or.elim h <;> clear h <;> intro h) <;>
      obtain ⟨rfl, rfl⟩ := h <;> simp [valid, arc] <;> omega
  · have ht : g.atRow r < g.n := g.bound r hr
    unfold cellSites at h
    split_ifs at h <;> simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at h <;> (repeat' apply Or.elim h <;> clear h <;> intro h) <;>
      obtain ⟨rfl, rfl⟩ := h <;> simp [valid, arc] <;> omega

private theorem arc_sites {p z : Site} (hp : g.valid p) (hz : g.valid z) (e : g.arc p z) :
    (p, z) ∈ sites g.n g.t := by
  apply mem_sites.mpr
  cases p <;> cases z <;> simp only [valid, arc] at hp e
  case a.a r u =>
    refine ⟨r / 3 * 3, by omega, Or.inl ?_⟩
    simp [startSites]
    omega
  case h.v r j u k =>
    refine ⟨r, hp.1, Or.inr ⟨k, by omega, ?_⟩⟩
    unfold cellSites; split_ifs <;> simp <;> omega
  case v.v r j u k =>
    have hu : r < g.m := by simp only [valid] at hz; omega
    refine ⟨r, hu, Or.inr ⟨j, hp.2, ?_⟩⟩
    rcases e with ⟨rfl, rfl, e⟩
    simp [cellSites, e]
  case c.h r j u k =>
    refine ⟨r, hp.1, Or.inr ⟨j, hp.2, ?_⟩⟩
    unfold cellSites; split_ifs <;> simp <;> omega
  case c.v r j u k =>
    refine ⟨r, hp.1, Or.inr ⟨j, hp.2, ?_⟩⟩
    simp [cellSites]; omega
  all_goals exact ⟨_, hp, Or.inl (by simp [startSites]; omega)⟩

end Board

private def numbered (m n : ℕ) (es : List (Site × Site)) : Edges :=
  es.map fun e => (Board.index m n e.1, Board.index m n e.2)

private def raw (n : ℕ) (t : List ℕ) := numbered t.length n (sites n t)

private def clean (N : ℕ) (es : Edges) : Edges :=
  (List.range N ×ˢ List.range N).filter fun p =>
    decide (p.1 < p.2) && es.any (fun q =>
      (decide (q.1 = p.1) && decide (q.2 = p.2)) || (decide (q.1 = p.2) && decide (q.2 = p.1)))

private theorem clean_mem {N x y : ℕ} {es : Edges} : (x, y) ∈ clean N es ↔
    x < N ∧ y < N ∧ x < y ∧ ((x, y) ∈ es ∨ (y, x) ∈ es) := by
  simp only [clean, List.mem_filter, List.mem_product, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true]
  constructor
  · rintro ⟨⟨hx, hy⟩, hxy, ⟨a, b⟩, he, h⟩
    refine ⟨hx, hy, hxy, ?_⟩
    dsimp at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  · rintro ⟨hx, hy, hxy, he | he⟩
    · exact ⟨⟨hx, hy⟩, hxy, _, he, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨⟨hx, hy⟩, hxy, _, he, Or.inr ⟨rfl, rfl⟩⟩

private def order (m n : ℕ) := (3 * m + 1) * n + 3 * m

private def emit (n : ℕ) (t : List ℕ) : PartitionIntoTrianglesInstance :=
  (order t.length n, clean (order t.length n) (raw n t))

namespace Board

variable {g : Board}

private theorem raw_iff {p z : Site} (hp : g.valid p) (hz : g.valid z) :
    (g.num p, g.num z) ∈ raw g.n g.t ↔ g.arc p z := by
  constructor
  · intro he
    obtain ⟨⟨x, y⟩, hm, h⟩ := List.mem_map.mp he
    obtain ⟨hx, hy, ha⟩ := sites_valid hm
    obtain rfl := inj hx hp (Prod.mk.inj h).1
    obtain rfl := inj hy hz (Prod.mk.inj h).2
    exact ha
  · exact fun h => List.mem_map.mpr ⟨(p, z), arc_sites hp hz h, rfl⟩

private theorem label (g : Board) : Nonempty (Label g (emit g.n g.t)) := by
  choose f valid eq using g.surj
  have hf : Function.Injective f := fun x y e => Fin.ext (by rw [← eq x, ← eq y, e])
  refine ⟨f, hf, valid, ?_, ?_⟩
  · intro p hp
    exact ⟨⟨_, num_lt hp⟩, inj (valid _) hp (eq _)⟩
  · intro x y
    change Fin g.size at x y
    change (SimpleGraph.fromRel (fun a b : Fin g.size =>
      (a.1, b.1) ∈ clean g.size (raw g.n g.t))).Adj x y ↔ g.adj (f x) (f y)
    rw [SimpleGraph.fromRel_adj]
    simp only [clean_mem, x.isLt, y.isLt, true_and]
    have e (u w : Fin g.size) : (u.1, w.1) ∈ raw g.n g.t ↔ g.arc (f u) (f w) := by
      simpa only [eq] using raw_iff (valid u) (valid w)
    rw [e, e]
    constructor
    · rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
      · exact h
      · exact h.symm
    · intro h
      have hn : x ≠ y := fun e => ne h (congrArg f e)
      rcases lt_or_gt_of_ne (show x.val ≠ y.val from mt Fin.ext hn) with lt | gt
      · exact ⟨hn, Or.inl ⟨lt, h⟩⟩
      · exact ⟨hn, Or.inr ⟨gt, symm h⟩⟩

private theorem correct (g : Board) (hn : 3 ∣ g.n) :
    WellFormed (emit g.n g.t) ∧
      (PartitionIntoTrianglesFeasible (emit g.n g.t) ↔ Choice g.n g.t) := by
  obtain ⟨l⟩ := g.label
  refine ⟨⟨⟨(List.nodup_range.product List.nodup_range).filter _, ?_⟩,
    planar _ l.name l.injective (fun h => (l.edge _ _).mp h), ?_⟩, l.read, l.write⟩
  · rintro ⟨x, y⟩ he
    obtain ⟨hx, hy, hxy, _⟩ := clean_mem.mp he
    exact ⟨hx, hy, hxy.ne, fun h => (clean_mem.mp h).2.2.1.not_ge hxy.le⟩
  · exact dvd_add (dvd_mul_of_dvd_right hn _) (dvd_mul_right 3 _)

end Board

/-! ### Validation and the bound on the binary dimension -/

private def goodSet (n : ℕ) (l : List ℕ) : Bool :=
  decide (l.length = 3) && l.all (fun a => decide (a < n)) &&
    l.zipIdx.all (fun p => l.zipIdx.all fun q => decide (p.2 = q.2) || !decide (p.1 = q.1))

private theorem goodSet_iff {n : ℕ} {l : List ℕ} : goodSet n l = true ↔
    l.length = 3 ∧ l.Nodup ∧ ∀ x ∈ l, x < n := by
  have nz (i : ℕ) (hi : i < l.length) : (l[i], i) ∈ l.zipIdx := by
    have hz : i < (l.zipIdx 0).length := by simpa using hi
    have h := List.getElem_mem hz
    rw [List.getElem_zipIdx hz, Nat.zero_add] at h
    exact h
  simp only [goodSet, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨h, he⟩, hd⟩
    refine ⟨h, List.nodup_iff_injective_get.mpr ?_, he⟩
    intro i j eq
    exact Fin.ext ((hd _ (nz _ i.isLt) _ (nz _ j.isLt)).resolve_right (not_not.mpr eq))
  · rintro ⟨hl, hd, he⟩
    refine ⟨⟨hl, he⟩, ?_⟩
    rintro ⟨x, i⟩ hx ⟨y, j⟩ hy
    obtain ⟨_, hi, xi⟩ := List.mem_zipIdx hx
    obtain ⟨_, hj, yj⟩ := List.mem_zipIdx hy
    simp only [Nat.zero_add, Nat.sub_zero] at hi hj xi yj
    exact or_iff_not_imp_right.mpr fun h => hd.getElem_inj_iff.mp
      (xi.symm.trans ((not_not.mp h).trans yj))

private def checkInput (i : ExactCoverBy3SetsInstance) :=
  i.2.all (goodSet (3 * i.1)) && !decide (i.2.flatten.length < 3 * i.1)

private theorem check_iff (i : ExactCoverBy3SetsInstance) : checkInput i = true ↔
    ExactCoverBy3Sets.WellFormed i ∧ 3 * i.1 ≤ i.2.flatten.length := by
  simp [checkInput, ExactCoverBy3Sets.WellFormed, goodSet_iff]

private def noGraph : PartitionIntoTrianglesInstance := (1, [])

private def convertInput (i : ExactCoverBy3SetsInstance) :=
  if checkInput i then emit (3 * i.1) i.2.flatten else noGraph

private theorem correct_input (i : ExactCoverBy3SetsInstance) :
    (ExactCoverBy3Sets.WellFormed i ∧ ExactCoverBy3SetsFeasible i) ↔
    WellFormed (convertInput i) ∧ PartitionIntoTrianglesFeasible (convertInput i) := by
  rcases i with ⟨q, s⟩
  unfold convertInput
  split
  next h =>
    obtain ⟨hw, _⟩ := (check_iff _).mp h
    let g : Board := ⟨3 * q, s.flatten, by rw [rows_length hw]; exact dvd_mul_right ..,
      fun r hr => (hw _ (List.getElem_mem (by rw [rows_length hw] at hr; omega :
        r / 3 < s.length))).2.2 _ (occurrence hw hr)⟩
    have he := g.correct (dvd_mul_right 3 q)
    exact (and_iff_right hw).trans ((choice_iff hw).symm.trans
      (he.2.symm.trans (and_iff_right he.1).symm))
  next h =>
    refine iff_of_false ?_ (fun e => (by decide : ¬ 3 ∣ 1) e.1.2.2)
    rintro ⟨hw, l, sub, cover⟩
    apply h
    refine (check_iff _).mpr ⟨hw, ?_⟩
    have hs : List.range (3 * q) ⊆ s.flatten := by
      intro j hj
      obtain ⟨a, ⟨ha, hj⟩, _⟩ := cover j (List.mem_range.mp hj)
      exact List.mem_flatten.mpr ⟨a, sub.subset ha, hj⟩
    simpa using List.nodup_range.length_le_of_subset hs

/-! ### Polynomial time on the bitstring encoding -/

section Raw

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem pNot {p : α → Bool} (hp : PolyRaw p) : PolyRaw (fun x => !p x) := by
  refine (hp.ite (PolyRaw.const false) (PolyRaw.const true)).congr ?_
  intro x; cases p x <;> rfl

private theorem pEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => decide (f x = g x)) := (hf.pair hg).comp PolyRaw.natEq

private theorem pLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => decide (f x < g x)) := (hf.pair hg).comp PolyRaw.natLt

private theorem pFilter {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun x : α × β => p x.1 x.2) :
    PolyRaw fun x => (l x).filter (p x) := by
  have h : PolyRaw (fun x => (l x).flatMap fun y => if p x y then [y] else []) :=
    hl.listFlatMap (hp.ite PolyRaw.snd.singleton PolyRaw.nil)
  refine h.congr fun x => ?_
  induction l x with
  | nil => rfl
  | cons a as ih => cases he : p x a <;> simp [he, ih]

private theorem pAny {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun x : α × β => p x.1 x.2) : PolyRaw fun x => (l x).any (p x) := by
  refine (pNot (pEq ((pFilter (p := p) hl hp).comp PolyRaw.length) (PolyRaw.const 0))).congr ?_
  intro x
  rw [Bool.eq_iff_iff]
  simp [List.filter_eq_nil_iff]

private theorem pAll {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun x : α × β => p x.1 x.2) : PolyRaw fun x => (l x).all (p x) := by
  refine (pNot (pAny (p := fun x y => !p x y) hl (pNot hp))).congr ?_
  intro x
  rw [Bool.eq_iff_iff]
  simp

private theorem pClean {n : α → ℕ} {es : α → Edges}
    (hr : PolyRaw fun x => List.range (n x)) (he : PolyRaw es) :
    PolyRaw fun x => clean (n x) (es x) := by
  have prod : PolyRaw fun x => List.range (n x) ×ˢ List.range (n x) := by
    change PolyRaw fun x => (List.range (n x)).flatMap fun i =>
      (List.range (n x)).map fun j => (i, j)
    refine hr.listFlatMap ?_
    exact (PolyRaw.fst.comp hr).listMap ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd)
  unfold clean
  refine pFilter prod (PolyRaw.boolOp Bool.and (pLt PolyRaw.snd_fst PolyRaw.snd_snd) ?_)
  refine pAny (PolyRaw.fst.comp he) ?_
  have x : PolyRaw (fun a : (α × (ℕ × ℕ)) × (ℕ × ℕ) => a.1.2.1) :=
    PolyRaw.fst.comp PolyRaw.snd_fst
  have y : PolyRaw (fun a : (α × (ℕ × ℕ)) × (ℕ × ℕ) => a.1.2.2) :=
    PolyRaw.fst.comp PolyRaw.snd_snd
  exact PolyRaw.boolOp Bool.or
    (PolyRaw.boolOp Bool.and (pEq PolyRaw.snd_fst x) (pEq PolyRaw.snd_snd y))
    (PolyRaw.boolOp Bool.and (pEq PolyRaw.snd_fst y) (pEq PolyRaw.snd_snd x))

private theorem pGoodSet : PolyRaw fun p : ℕ × List ℕ => goodSet p.1 p.2 := by
  unfold goodSet
  refine PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and
    (pEq (PolyRaw.snd.comp PolyRaw.length) (PolyRaw.const 3)) ?_) ?_
  · exact pAll PolyRaw.snd (pLt PolyRaw.snd (PolyRaw.fst.comp PolyRaw.fst))
  · have z : PolyRaw (fun p : ℕ × List ℕ => p.2.zipIdx) := PolyRaw.snd.comp PolyRaw.zipIdx
    refine pAll z (pAll (PolyRaw.fst.comp z) ?_)
    exact PolyRaw.boolOp Bool.or (pEq (PolyRaw.fst.comp PolyRaw.snd_snd) PolyRaw.snd_snd)
      (pNot (pEq (PolyRaw.fst.comp PolyRaw.snd_fst) PolyRaw.snd_fst))

private theorem pCheck : PolyRaw checkInput := by
  have n : PolyRaw (fun i : ExactCoverBy3SetsInstance => 3 * i.1) :=
    (PolyRaw.const 3).natMul PolyRaw.fst
  exact PolyRaw.boolOp Bool.and
    (pAll (p := fun i => goodSet (3 * i.1)) PolyRaw.snd
      (((PolyRaw.fst.comp n).pair PolyRaw.snd).comp pGoodSet))
    (pNot (pLt ((PolyRaw.snd.comp PolyRaw.flatten).comp PolyRaw.length) n))

private theorem pStart {m n r : α → ℕ} (hm : PolyRaw m) (hn : PolyRaw n) (hr : PolyRaw r) :
    PolyRaw fun x => numbered (m x) (n x) (startSites (r x)) := by
  have base := (((PolyRaw.const 3).natMul hm).natAdd (PolyRaw.const 1)).natMul hn
  have tag {k : α → ℕ} (hk : PolyRaw k) := base.natAdd ((PolyRaw.const 3).natMul hk)
  have a := tag hr
  have b := a.natAdd (PolyRaw.const 1)
  have d := a.natAdd (PolyRaw.const 2)
  have h := ((hm.natAdd hr).natMul hn).natAdd (PolyRaw.const 0)
  have a' := tag (hr.natAdd (PolyRaw.const 1))
  have a'' := tag (hr.natAdd (PolyRaw.const 2))
  have hd := pEq ((hr.natDiv (PolyRaw.const 3)).natMul (PolyRaw.const 3)) hr
  have pre := (b.pair a).cons ((d.pair a).cons ((b.pair d).cons
    ((b.pair h).cons (d.pair h).singleton)))
  have extra := (a.pair a').cons ((a.pair a'').cons (a'.pair a'').singleton)
  refine (pre.append (hd.ite extra PolyRaw.nil)).congr fun x => ?_
  simp only [numbered, startSites, List.map_append, decide_eq_true_eq]
  split <;> rfl

private theorem pCell {m n r j t : α → ℕ} (hm : PolyRaw m) (hn : PolyRaw n) (hr : PolyRaw r)
    (hj : PolyRaw j) (ht : PolyRaw t) :
    PolyRaw fun x => numbered (m x) (n x) (cellSites (r x) (j x) (t x)) := by
  have c := (hr.natMul hn).natAdd hj
  have h := (hm.natAdd hr).natMul hn
  have l := h.natAdd hj
  have z := h.natAdd (hj.natAdd (PolyRaw.const 1))
  have v {k : α → ℕ} (hk : PolyRaw k) :=
    ((((PolyRaw.const 2).natMul hm).natAdd hk).natMul hn).natAdd hj
  have u := v hr
  have w := v (hr.natAdd (PolyRaw.const 1))
  have pre := (c.pair l).cons ((c.pair u).cons ((c.pair w).cons
    ((l.pair u).cons (l.pair w).singleton)))
  have extra := (c.pair z).cons ((z.pair u).cons (z.pair w).singleton)
  refine (pre.append ((pLt hj ht).ite extra
    ((pEq hj ht).ite (u.pair w).singleton PolyRaw.nil))).congr fun x => ?_
  simp only [numbered, cellSites, List.map_append, decide_eq_true_eq]
  split_ifs <;> rfl

private theorem pRaw {n : α → ℕ} {t : α → List ℕ} (hn : PolyRaw n) (ht : PolyRaw t)
    (hr : PolyRaw fun x => List.range (n x)) : PolyRaw fun x => raw (n x) (t x) := by
  have hm := ht.comp PolyRaw.length
  have rows : PolyRaw fun x => (t x).zipIdx.flatMap fun a =>
      numbered (t x).length (n x) (startSites a.2) ++
        (List.range (n x)).flatMap fun j =>
          numbered (t x).length (n x) (cellSites a.2 j a.1) := by
    refine ht.listFlatMapIdx (PolyRaw.append
      (pStart (PolyRaw.fst.comp hm) (PolyRaw.fst.comp hn) PolyRaw.snd_snd) ?_)
    refine (PolyRaw.fst.comp hr).listFlatMap ?_
    exact pCell (PolyRaw.fst.comp (PolyRaw.fst.comp hm)) (PolyRaw.fst.comp (PolyRaw.fst.comp hn))
      (PolyRaw.fst.comp PolyRaw.snd_snd) PolyRaw.snd (PolyRaw.fst.comp PolyRaw.snd_fst)
  refine rows.congr fun x => ?_
  simp only [raw, numbered, sites, List.map_flatMap, List.map_append]

end Raw

-- Both ranges are bounded before they are used, even off the valid-input branch.
private abbrev Data := ℕ × List ℕ

private def capped (x : Data) := if x.2.length < x.1 then 0 else x.1

private theorem pEmit : PolyRaw fun x : Data => emit (capped x) x.2 := by
  have m : PolyRaw (fun x : Data => x.2.length) := PolyRaw.snd.comp PolyRaw.length
  have n : PolyRaw capped := by
    refine ((pLt m PolyRaw.fst).ite (PolyRaw.const 0) PolyRaw.fst).congr fun x => ?_
    simp only [capped, decide_eq_true_eq]
  have size : PolyRaw (fun x : Data => order x.2.length (capped x)) :=
    ((((PolyRaw.const 3).natMul m).natAdd (PolyRaw.const 1)).natMul n).natAdd
      ((PolyRaw.const 3).natMul m)
  have bound (x : Data) : capped x ≤ x.2.length ∧ x.2.length ≤ (bitEncode x).length := by
    constructor
    · unfold capped; split <;> omega
    · rw [PolyRaw.encode_prod, List.length_append]
      exact (PolyRaw.length_le_encode_list _).trans (Nat.le_add_left ..)
  have cols := n.range Polynomial.X fun x => by simpa using (bound x).1.trans (bound x).2
  have verts := size.range ((3 * Polynomial.X + 1) * Polynomial.X + 3 * Polynomial.X) fun x => by
    simp only [order, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_one]
    obtain ⟨h, k⟩ := bound x
    exact Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 3 k) _)
      (h.trans k)) (Nat.mul_le_mul_left 3 k)
  exact size.pair (pClean verts (pRaw n PolyRaw.snd cols))

private theorem pConvert : PolyRaw convertInput := by
  have ht : PolyRaw (fun i : ExactCoverBy3SetsInstance => (3 * i.1, i.2.flatten)) :=
    ((PolyRaw.const 3).natMul PolyRaw.fst).pair (PolyRaw.snd.comp PolyRaw.flatten)
  refine (pCheck.ite (ht.comp pEmit) (PolyRaw.const noGraph)).congr fun i => ?_
  unfold convertInput
  split
  next h =>
    have he := (check_iff i).mp h
    simp only [capped, Nat.not_lt.mpr he.2, ↓reduceIte]
  · rfl

open Cslib.Complexity.PolynomialEncoding.FrameLoop in
private theorem reduce : Cslib.Complexity.PolyManyOneRed
    ExactCoverBy3Sets.exactCoverBy3SetsDec partitionIntoTrianglesPlanarDec := by
  classical
  have h := PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_list polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
    pConvert noGraph
  refine ⟨_, IsPolyTime.comp h MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode,
    fun w => ?_⟩
  rw [Bool.eq_iff_iff]
  simp only [Function.comp_apply, ExactCoverBy3Sets.exactCoverBy3SetsDec,
    partitionIntoTrianglesPlanarDec, bitDecode_bitEncode]
  cases bitDecode (α := ExactCoverBy3SetsInstance) w with
  | none =>
    simp only [Option.elim_none, Bool.false_eq_true, false_iff]
    exact fun e => (by decide : ¬ 3 ∣ 1) (of_decide_eq_true e).1.2.2
  | some i =>
    simp only [Option.elim_some, decide_eq_true_eq]
    exact ⟨fun h => decide_eq_true ((correct_input i).mp h),
      fun h => (correct_input i).mpr (of_decide_eq_true h)⟩

/-- **SAT reduces to PARTITION INTO TRIANGLES for planar graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT11]; Johnson, NP-completeness
column (1984); Berman, Johnson, Leighton, Shor and Snyder (1990); Dyer and Frieze (1986). -/
public theorem satDec_polyManyOneRed_partitionIntoTrianglesPlanar :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionIntoTrianglesPlanarDec :=
  ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets.trans reduce

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoTrianglesPlanar
