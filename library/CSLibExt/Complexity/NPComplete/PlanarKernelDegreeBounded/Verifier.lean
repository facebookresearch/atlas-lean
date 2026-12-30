/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.Active
public import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionLineGraphsMemNP
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Certificates for planar kernels with degree bounds

A certificate lists a label, two natural coordinates and one kernel bit
for each active vertex. The geometric tests use comparisons of sums
of products of natural numbers. The verifier also checks the input
format, degrees, coverage and local NOR equations.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PlanarKernelDegreeBounded

open Kernel
open _root_.SimpleGraph SimpleGraph.PlanarGrid
open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung renaming ori' → turn

/-- One certificate row, in the order label, horizontal coordinate,
vertical coordinate, membership bit. -/
abbrev Row := ℕ × ℕ × ℕ × Bool

/-- A list of vertex records. -/
abbrev Certificate := List Row

/-- Read a row's coordinates in the real plane. -/
def point (a : Row) : Point := (a.2.1, a.2.2.1)

/-- A strict positive orientation test using only natural arithmetic. -/
def LeftTurn (a b c : Row) : Prop :=
  c.2.1 * b.2.2.1 + a.2.1 * c.2.2.1 + b.2.1 * a.2.2.1 <
    b.2.1 * c.2.2.1 + c.2.1 * a.2.2.1 + a.2.1 * b.2.2.1

/-- A positive orientation in natural arithmetic agrees with strict
positivity of the signed double area of the real points. -/
theorem left_iff (a b c : Row) : LeftTurn a b c ↔ 0 < turn (point a) (point b) (point c) := by
  let f (a b c : Row) := b.2.1 * c.2.2.1 + c.2.1 * a.2.2.1 + a.2.1 * b.2.2.1
  have e : turn (point a) (point b) (point c) = (f a b c : ℝ) - (f a c b : ℝ) := by
    simp [point, turn, f]
    ring
  rw [e, sub_pos, Nat.cast_lt]
  unfold LeftTurn f
  rw [show c.2.1 * b.2.2.1 + a.2.1 * c.2.2.1 + b.2.1 * a.2.2.1 =
    c.2.1 * b.2.2.1 + b.2.1 * a.2.2.1 + a.2.1 * c.2.2.1 by ring]

/-- Both of the last two points are strictly on the same side of
the line from the first to the second. -/
def SameSide (a b c d : Row) : Prop :=
  (LeftTurn a b c ∧ LeftTurn a b d) ∨ (LeftTurn b a c ∧ LeftTurn b a d)

private theorem same_iff (a b c d : Row) : SameSide a b c d ↔
    0 < turn (point a) (point b) (point c) * turn (point a) (point b) (point d) := by
  simp only [SameSide, left_iff, mul_pos_iff]
  rw [turn_rot (point b) (point a) (point c), turn_swap (point a) (point c) (point b),
    turn_rot (point b) (point a) (point d), turn_swap (point a) (point d) (point b),
    neg_pos, neg_pos]

/-- The two labels are joined by an arc in either direction. -/
abbrev Linked := IntervalGraphCompletionLineGraphs.listed

/-- Each active label occurs exactly once, and no other label occurs. -/
def Covers (l : List Arc) (w : Certificate) : Prop :=
  (w.map Prod.fst).Nodup ∧ (∀ a ∈ w, a.1 ∈ labels l) ∧
    ∀ x ∈ labels l, ∃ a ∈ w, a.1 = x

/-- On each row the membership bit is true exactly when all rows
reached by an outgoing arc have false membership bits. -/
def Equations (l : List Arc) (w : Certificate) : Prop :=
  ∀ a ∈ w, a.2.2.2 = true ↔ ¬ ∃ b ∈ w, (a.1, b.1) ∈ l ∧ b.2.2.2 = true

/-- Distinct labels have distinct coordinates, and triples of distinct
labels are noncollinear. -/
def Position (w : Certificate) : Prop :=
  (∀ a ∈ w, ∀ b ∈ w, a.1 ≠ b.1 → a.2.1 ≠ b.2.1 ∨ a.2.2.1 ≠ b.2.2.1) ∧
    ∀ a ∈ w, ∀ b ∈ w, ∀ c ∈ w, a.1 ≠ b.1 → a.1 ≠ c.1 → b.1 ≠ c.1 →
      LeftTurn a b c ∨ LeftTurn a c b

/-- For two edges represented by four rows with distinct labels,
both endpoints of one edge lie strictly on the same side of the
supporting line of the other. -/
def Apart (l : List Arc) (w : Certificate) : Prop :=
  ∀ a ∈ w, ∀ b ∈ w, ∀ c ∈ w, ∀ d ∈ w, a.1 ≠ b.1 → c.1 ≠ d.1 →
    Linked l a.1 b.1 → Linked l c.1 d.1 →
    a.1 ≠ c.1 → a.1 ≠ d.1 → b.1 ≠ c.1 → b.1 ≠ d.1 →
    SameSide a b c d ∨ SameSide c d a b

/-- All tests on a typed instance and a list of vertex records. -/
def Accepts (i : KernelInstance) (w : Certificate) : Prop :=
  Kernel.WellFormed i ∧ (∀ x ∈ labels i.2, Caps i.2 x) ∧ Covers i.2 w ∧
    Equations i.2 w ∧ Position w ∧ Apart i.2 w

variable {l : List Arc} {w : Certificate} {i : KernelInstance}

private structure Records (l : List Arc) (w : Certificate) (r : Active l → Row) : Prop where
  key : ∀ v, (r v).1 = v.val
  rows : ∀ v, r v ∈ w
  onto : ∀ a ∈ w, ∃ v, r v = a

private theorem records_of_covers (h : Covers l w) : ∃ r, Records l w r := by
  choose r hr hk using fun v : Active l => h.2.2 v.val (List.mem_toFinset.mp v.property)
  refine ⟨r, hk, hr, fun a ha => ?_⟩
  let v : Active l := ⟨a.1, List.mem_toFinset.mpr (h.2.1 a ha)⟩
  exact ⟨v, List.inj_on_of_nodup_map h.1 (hr v) ha (hk v)⟩

namespace Records

variable {r : Active l → Row}

private theorem diff (h : Records l w r) {a b : Active l} :
    (r a).1 ≠ (r b).1 ↔ a ≠ b := by
  rw [h.key, h.key, Ne, Subtype.val_inj]

private theorem adj (h : Records l w r) {a b : Active l} :
    (activeGraph l).Adj a b ↔ (r a).1 ≠ (r b).1 ∧ Linked l (r a).1 (r b).1 := by
  rw [activeGraph, fromRel_adj, h.diff, h.key, h.key]
  rfl

private theorem pos_iff (h : Records l w r) :
    Position w ↔ General (point ∘ r) := by
  have pair (a b : Row) :
      a.2.1 ≠ b.2.1 ∨ a.2.2.1 ≠ b.2.2.1 ↔ point a ≠ point b := by
    simp [point, Ne]; tauto
  have triple (a b c : Row) : LeftTurn a b c ∨ LeftTurn a c b ↔
      turn (point a) (point b) (point c) ≠ 0 := by
    rw [left_iff, left_iff, turn_swap (point a) (point c), neg_pos, ne_comm, ne_iff_lt_or_gt]
  constructor
  · rintro ⟨hp, ht⟩
    refine ⟨fun a b e => by_contra fun n =>
      (pair _ _).mp (hp _ (h.rows a) _ (h.rows b) (h.diff.mpr n)) e, ?_⟩
    exact fun a b c ab ac bc => (triple _ _ _).mp
      (ht _ (h.rows a) _ (h.rows b) _ (h.rows c) (h.diff.mpr ab) (h.diff.mpr ac) (h.diff.mpr bc))
  intro hg
  constructor
  · intro a ha b hb
    obtain ⟨a, rfl⟩ := h.onto _ ha
    obtain ⟨b, rfl⟩ := h.onto _ hb
    exact fun e => (pair _ _).mpr (hg.inj.ne (h.diff.mp e))
  intro a ha b hb c hc
  obtain ⟨a, rfl⟩ := h.onto _ ha
  obtain ⟨b, rfl⟩ := h.onto _ hb
  obtain ⟨c, rfl⟩ := h.onto _ hc
  exact fun ab ac bc => (triple _ _ _).mpr (hg.pos (h.diff.mp ab) (h.diff.mp ac) (h.diff.mp bc))

private theorem apart_iff (h : Records l w r) (hg : General (point ∘ r)) :
    Apart l w ↔ Separate (point ∘ r) (activeGraph l) := by
  have key (a b c d : Active l) (ab : a ≠ b) (cd : c ≠ d) (ac : a ≠ c)
      (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
      (SameSide (r a) (r b) (r c) (r d) ∨ SameSide (r c) (r d) (r a) (r b)) ↔
        ∀ ⦃z⦄, z ∈ Segment (point (r a)) (point (r b)) →
          z ∉ Segment (point (r c)) (point (r d)) := by
    rw [same_iff, same_iff]
    exact (disjoint_iff (hg.pos ab ac bc) (hg.pos ab ad bd)
      (hg.pos cd ac.symm ad.symm) (hg.pos cd bc.symm bd.symm)).symm
  constructor
  · intro ht a b c d ab cd ac ad bc bd
    obtain ⟨ba, ha⟩ := h.adj.mp ab
    obtain ⟨dc, hc⟩ := h.adj.mp cd
    exact (key _ _ _ _ ab.ne cd.ne ac ad bc bd).mp
      (ht _ (h.rows a) _ (h.rows b) _ (h.rows c) _ (h.rows d) ba dc ha hc
        (h.diff.mpr ac) (h.diff.mpr ad) (h.diff.mpr bc) (h.diff.mpr bd))
  intro hs a ha b hb c hc d hd
  obtain ⟨a, rfl⟩ := h.onto _ ha
  obtain ⟨b, rfl⟩ := h.onto _ hb
  obtain ⟨c, rfl⟩ := h.onto _ hc
  obtain ⟨d, rfl⟩ := h.onto _ hd
  simp only [h.diff]
  intro ab cd i j ac ad bc bd
  exact (key _ _ _ _ ab cd ac ad bc bd).mpr
    (hs (h.adj.mpr ⟨h.diff.mpr ab, i⟩) (h.adj.mpr ⟨h.diff.mpr cd, j⟩) ac ad bc bd)

private theorem eqns_iff (h : Records l w r) (s : ℕ → Bool)
    (hs : ∀ v, (r v).2.2.2 = s v.val)
    (off : ∀ a, a ∉ labels l → s a = true) : Equations l w ↔ Solves l s := by
  have aux (v : Active l) : (∃ b ∈ w, ((r v).1, b.1) ∈ l ∧ b.2.2.2 = true) ↔
      ∃ y, (v.val, y) ∈ l ∧ s y = true := by
    rw [h.key]
    constructor
    · rintro ⟨b, hb, e, t⟩
      obtain ⟨x, rfl⟩ := h.onto _ hb
      rw [h.key] at e
      rw [hs] at t
      exact ⟨_, e, t⟩
    rintro ⟨y, hy, t⟩
    let x : Active l := ⟨y, List.mem_toFinset.mpr (head_mem hy)⟩
    exact ⟨_, h.rows x, by rw [h.key]; exact hy, by rw [hs]; exact t⟩
  constructor
  · intro e a
    by_cases ha : a ∈ labels l
    · let v : Active l := ⟨a, List.mem_toFinset.mpr ha⟩
      have he := e _ (h.rows v)
      rw [hs, aux] at he
      exact he
    exact iff_of_true (off _ ha) fun ⟨_, he, _⟩ => ha (tail_mem he)
  intro e a ha
  obtain ⟨v, rfl⟩ := h.onto a ha
  rw [hs, aux, e v.val]

end Records

/-- A list covering the active labels in general position with separated independent edges
certifies planarity of the underlying graph of a well-formed arc list, without degree bounds. -/
theorem Covers.planar (hv : Covers i.2 w) (hi : Kernel.WellFormed i) (hp : Position w)
    (hs : Apart i.2 w) : (fromRel (Graph i).Adj).IsPlanar := by
  obtain ⟨r, h⟩ := records_of_covers hv
  have hg := h.pos_iff.mp hp
  exact extend_planar hi (point ∘ r) hg.inj ((h.apart_iff hg).mp hs |>.clear hg)
    (fun v => Nat.cast_nonneg _)

/-- An accepting certificate gives a well-formed degree-bounded planar
instance and a kernel on the full vertex set. -/
theorem Accepts.sound (ha : Accepts i w) : WellFormed i ∧ KernelFeasible i := by
  obtain ⟨hi, hc, hv, he, hp, hs⟩ := ha
  refine ⟨⟨hi, hv.planar hi hp hs, (caps_iff hi).mpr hc⟩, (kernel_iff hi).mpr ?_⟩
  obtain ⟨r, h⟩ := records_of_covers hv
  let s (x : ℕ) := if hx : x ∈ (labels i.2).toFinset then (r ⟨x, hx⟩).2.2.2 else true
  refine ⟨s, (h.eqns_iff s ?_ ?_).mp he⟩
  · intro v
    simp [s, List.mem_toFinset.mp v.property]
  intro a h
  simp [s, h]

private theorem certificate_with_bits (h : Kernel.WellFormed i)
    (hp : (fromRel (Graph i).Adj).IsPlanar) (s : ℕ → Bool) :
    ∃ w, (Covers i.2 w ∧ Position w ∧ Apart i.2 w) ∧ (Solves i.2 s → Equations i.2 w) ∧
      w.length ≤ 2 * i.2.length ∧
      ∀ a ∈ w, a.1 < i.1 ∧ a.2.1.size ≤ bitBound (Fintype.card (Active i.2)) ∧
        a.2.2.1.size ≤ bitBound (Fintype.card (Active i.2)) := by
  classical
  obtain ⟨x, y, hb, hg, hj⟩ := small_drawing (active_planar h hp)
  let r (v : Active i.2) : Row := (v.val, x v, y v, s v.val)
  let w := (Finset.univ : Finset (Active i.2)).toList.map r
  have hr : Records i.2 w r := by
    refine ⟨fun _ => rfl, fun v => List.mem_map.mpr ⟨v, by simp, rfl⟩, ?_⟩
    intro a ha
    obtain ⟨v, _, e⟩ := List.mem_map.mp ha
    exact ⟨v, e⟩
  have cover : Covers i.2 w := by
    refine ⟨?_, ?_, ?_⟩
    · unfold w
      rw [List.map_map]
      exact List.Nodup.map (fun _ _ he => Subtype.ext he) (Finset.nodup_toList _)
    · intro a ha
      obtain ⟨v, rfl⟩ := hr.onto a ha
      exact List.mem_toFinset.mp v.property
    intro a ha
    exact ⟨_, hr.rows ⟨a, List.mem_toFinset.mpr ha⟩, rfl⟩
  refine ⟨w, ⟨cover, hr.pos_iff.mpr hg, (hr.apart_iff hg).mpr (hj.separate hg.inj)⟩,
    fun hsol => (hr.eqns_iff s (fun _ => rfl) ?_).mpr hsol, ?_, ?_⟩
  · exact fun a ha => (hsol a).mpr fun ⟨_, e, _⟩ => ha (tail_mem e)
  · simpa [w] using card_active i.2
  intro a ha
  obtain ⟨v, rfl⟩ := hr.onto a ha
  exact ⟨label_lt h (List.mem_toFinset.mp v.property), hb v⟩

/-- A well-formed arc list with planar underlying graph has a drawing certificate covering
exactly the active labels, in general position with separated independent edges. It has at most
two rows per arc, labels in range, and coordinate lengths bounded by `bitBound` at the number
of distinct active labels. -/
theorem certificate_of_planar (h : Kernel.WellFormed i) (hp : (fromRel (Graph i).Adj).IsPlanar) :
    ∃ w, (Covers i.2 w ∧ Position w ∧ Apart i.2 w) ∧ w.length ≤ 2 * i.2.length ∧
      ∀ a ∈ w, a.1 < i.1 ∧ a.2.1.size ≤ bitBound (Fintype.card (Active i.2)) ∧
        a.2.2.1.size ≤ bitBound (Fintype.card (Active i.2)) := by
  obtain ⟨w, hw, -, hb⟩ := certificate_with_bits h hp (fun _ => false)
  exact ⟨w, hw, hb⟩

/-- A well-formed planar instance with the degree bounds and a kernel
has an accepting certificate of at most twice as many rows as arcs, with
labels in range and both coordinate lengths bounded by `bitBound` at the
number of distinct active labels. -/
theorem certificate_of_kernel (hi : WellFormed i) (hs : KernelFeasible i) :
    ∃ w, Accepts i w ∧ w.length ≤ 2 * i.2.length ∧
      ∀ a ∈ w, a.1 < i.1 ∧ a.2.1.size ≤ bitBound (Fintype.card (Active i.2)) ∧
        a.2.2.1.size ≤ bitBound (Fintype.card (Active i.2)) := by
  obtain ⟨h, hp, hc⟩ := hi
  obtain ⟨s, hsol⟩ := (kernel_iff h).mp hs
  obtain ⟨w, ⟨hv, hg, hj⟩, he, hb⟩ := certificate_with_bits h hp s
  exact ⟨w, ⟨h, (caps_iff h).mp hc, hv, he hsol, hg, hj⟩, hb⟩

end MetaMathlibExt.Complexity.NPComplete.PlanarKernelDegreeBounded
