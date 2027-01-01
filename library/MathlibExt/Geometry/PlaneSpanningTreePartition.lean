/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

/-!
# Complete geometric graphs not partitionable into plane spanning trees

We give integer coordinates for a wheel with three groups of five consecutive rim vertices
and one hub. Only a few families of segment intersections are needed. We verify their
orientation signs over the integers; the non-existence of the colouring is a counting argument,
not a search over colourings.

The statement retains the namespace of the wanted problem. Problem statement adapted from the
UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record UM-00003084, `OPG-37086`), CC BY 4.0
(not read; unverified). The coordinates and the weighted counting argument are derived here.

The counterexample uses the bumpy wheel idea ($BW_{3,5}$). The credits below are for the
conjecture and its refutation, not for the particular proof. No classification of bumpy wheels
is needed. In fact, the proof only uses that a colour class is triangle-free and plane.

## References

* [Open Problem Garden, *Partition of Complete Geometric Graph into Plane Trees* (node 37086,
  posted by D. R. Wood) (not read; unverified)][woodOPG37086]
* [O. Aichholzer et al., *Edge partitions of complete geometric graphs* (SoCG 2022, paper 6)
  (not read; unverified)][aichholzer2022edgePartitions]
* [J. Obenaus and J. Orthaber, arXiv:2108.05159 (abstract and Theorem 3)
  (not read; unverified)][obenausOrthaber210805159]
-/

@[expose] public section

namespace MathlibExt.Geometry.PlaneSpanningTreePartitionOpenGardenProblem37086Wanted

/-- The points `p i` are in general position: pairwise distinct, and no three distinct ones are
collinear. -/
def InGeneralPosition {m : ℕ} (p : Fin m → ℝ × ℝ) : Prop :=
  Function.Injective p ∧
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear ℝ ({p i, p j, p k} : Set (ℝ × ℝ))

/-- The colouring `c` of the edges `ij` (`i ≠ j`) of the complete geometric graph on the points
`p i` partitions its edge set into `n` plane spanning trees: `c` is symmetric, every colour class
is a spanning tree on all the points, and no two edges of the same colour with four distinct ends
cross (their straight-line segments are disjoint). -/
def IsPlaneSpanningTreePartition {m : ℕ} (p : Fin m → ℝ × ℝ) {n : ℕ}
    (c : Fin m → Fin m → Fin n) : Prop :=
  (∀ i j, c i j = c j i) ∧
    ∀ k : Fin n,
      (SimpleGraph.fromRel fun i j => c i j = k).IsTree ∧
      ∀ i j i' j', i ≠ j → i' ≠ j' → i ≠ i' → i ≠ j' → j ≠ i' → j ≠ j' →
        c i j = k → c i' j' = k → Disjoint (segment ℝ (p i) (p j)) (segment ℝ (p i') (p j'))

/-- The conjecture of Bose, Hurtado, Rivera-Campo and Wood: for every `n ≥ 1`, the edge set of the
complete geometric graph on any `2n` points in general position can be partitioned into `n` plane
spanning trees. -/
def planeSpanningTreePartition : Prop :=
  ∀ n : ℕ, 0 < n → ∀ p : Fin (2 * n) → ℝ × ℝ, InGeneralPosition p →
    ∃ c : Fin (2 * n) → Fin (2 * n) → Fin n, IsPlaneSpanningTreePartition p c

namespace Wheel

private def coords : Fin 16 → ℕ × ℕ :=
  ![(27, 10), (32, 14), (35, 18), (36, 22), (35, 26),
    (26, 35), (22, 36), (18, 35), (14, 32), (10, 27),
    (1, 9), (0, 4), (1, 1), (4, 0), (9, 1), (18, 18)]

private def point (i : Fin 16) : ℝ × ℝ := ((coords i).1, (coords i).2)

private def turn (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

-- Splitting the determinant into its positive and negative terms keeps the checks in ℕ.
private def cyclic (a b c : Fin 16) : ℕ :=
  (coords a).1 * (coords b).2 + (coords b).1 * (coords c).2 + (coords c).1 * (coords a).2

private lemma turn_point (i j k : Fin 16) :
    turn (point i) (point j) (point k) = (cyclic i j k : ℝ) - cyclic i k j := by
  simp [turn, point, cyclic]
  ring

private lemma nonzero : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → cyclic a b c ≠ cyclic a c b := by
  decide +kernel

private lemma generalPosition : InGeneralPosition point := by
  constructor
  · have hi : ∀ i j, coords i = coords j → i = j := by decide +kernel
    intro i j h
    apply hi
    simpa [point, Prod.mk.injEq, Prod.ext_iff] using h
  · intro i j k hij hjk hik h
    apply nonzero i j k hij hjk hik
    suffices turn (point i) (point j) (point k) = 0 by
      rwa [turn_point, sub_eq_zero, Nat.cast_inj] at this
    obtain ⟨o, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h
    obtain ⟨x, hx⟩ := hv (point i) (by simp)
    obtain ⟨y, hy⟩ := hv (point j) (by simp)
    obtain ⟨z, hz⟩ := hv (point k) (by simp)
    rw [hx, hy, hz]
    simp [turn, vadd_eq_add]
    ring

-- The signed double areas give the barycentric coordinates of the intersection on each line.
private lemma meet {a b c d : ℝ × ℝ} (hc : turn a b c < 0) (hd : 0 < turn a b d)
    (ha : 0 < turn c d a) (hb : turn c d b < 0) :
    ¬ Disjoint (segment ℝ a b) (segment ℝ c d) := by
  have he : -turn a b c + turn a b d = -turn c d b + turn c d a := by unfold turn; ring
  refine Set.not_disjoint_iff.mpr ⟨_, mem_segment_iff_div.mpr
    ⟨_, _, (neg_pos.mpr hb).le, ha.le, add_pos (neg_pos.mpr hb) ha, rfl⟩,
    mem_segment_iff_div.mpr ⟨_, _, hd.le, (neg_pos.mpr hc).le,
      add_pos hd (neg_pos.mpr hc), ?_⟩⟩
  rw [add_comm (turn a b d), he]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    div_mul_eq_mul_div, ← add_div] <;> congr 1 <;> unfold turn <;> ring

private abbrev Alternates (a b c d : Fin 16) : Prop :=
  a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
  cyclic a b c < cyclic a c b ∧ cyclic a d b < cyclic a b d ∧
  cyclic c a d < cyclic c d a ∧ cyclic c d b < cyclic c b d

private instance decidableAlternates (a b c d : Fin 16) : Decidable (Alternates a b c d) := by
  unfold Alternates
  infer_instance

private abbrev Colouring := Fin 16 → Fin 16 → Fin 8

variable {f : Fin 16 → Fin 16 → Fin 8}

private lemma different (hf : IsPlaneSpanningTreePartition point f) {a b c d : Fin 16}
    (h : Alternates a b c d) : f a b ≠ f c d := by
  obtain ⟨hab, hcd, hac, had, hbc, hbd, hc, hd, ha, hb⟩ := h
  intro he
  refine meet ?_ ?_ ?_ ?_ ((hf.2 (f c d)).2 a b c d hab hcd hac had hbc hbd he rfl)
  all_goals simp only [turn_point, sub_neg, sub_pos, Nat.cast_lt]; assumption

private def rim (g : Fin 3) (i : Fin 5) : Fin 16 := ⟨5 * g.val + i.val, by omega⟩

private def chord (c : Colouring) (g : Fin 3) (i j : Fin 5) : Fin 8 :=
  c (rim g i) (rim (g + 1) j)

private def spoke (c : Colouring) (g : Fin 3) (i : Fin 5) : Fin 8 := c (rim g i) 15

private lemma increasing (hf : IsPlaneSpanningTreePartition point f) (g : Fin 3)
    {i j k l : Fin 5} (hi : i < k) (hj : j < l) : chord f g i j ≠ chord f g k l := by
  have h : ∀ (s : Fin 3) (a b c d : Fin 5), a < c → b < d →
      Alternates (rim s a) (rim (s + 1) b) (rim s c) (rim (s + 1) d) := by decide +kernel
  exact different hf (h g i j k l hi hj)

private lemma consecutive (hf : IsPlaneSpanningTreePartition point f) (g : Fin 3)
    {i j k l : Fin 5} (h : chord f g i j = chord f (g + 1) k l) : j ≤ k := by
  have ht : ∀ (s : Fin 3) (a b c d : Fin 5), c < b →
      Alternates (rim s a) (rim (s + 1) b) (rim (s + 1) c) (rim (s + 1 + 1) d) := by
    decide +kernel
  exact le_of_not_gt fun hlt => different hf (ht g i j k l hlt) h

private lemma innerSpokes (hf : IsPlaneSpanningTreePartition point f) (g : Fin 3) (i j : Fin 5) :
    (∀ t, i < t → spoke f g t ≠ chord f g i j) ∧
    (∀ t, t < j → spoke f (g + 1) t ≠ chord f g i j) := by
  have ht : ∀ (s : Fin 3) (a b t : Fin 5),
      (a < t → Alternates (rim s a) (rim (s + 1) b) (rim s t) 15) ∧
      (t < b → Alternates (rim s a) (rim (s + 1) b) (rim (s + 1) t) 15) := by decide +kernel
  exact ⟨fun t h => (different hf ((ht g i j t).1 h)).symm,
    fun t h => (different hf ((ht g i j t).2 h)).symm⟩

private lemma endpoints (hf : IsPlaneSpanningTreePartition point f) (g : Fin 3) (i j : Fin 5)
    (k : Fin 8) (h : chord f g i j = k) : spoke f g i ≠ k ∨ spoke f (g + 1) j ≠ k := by
  have hne : ∀ s a b, rim s a ≠ rim (s + 1) b ∧ rim s a ≠ 15 ∧ rim (s + 1) b ≠ 15 := by
    decide +kernel
  obtain ⟨hab, hac, hbc⟩ := hne g i j
  by_contra! hs
  apply (hf.2 k).1.isAcyclic.cliqueFree_three {rim g i, rim (g + 1) j, 15}
  exact SimpleGraph.is3Clique_triple_iff.mpr
    ⟨⟨hab, Or.inl h⟩, ⟨hac, Or.inl hs.1⟩, ⟨hbc, Or.inl hs.2⟩⟩

/- For each interface between consecutive groups, count only chords `i → j` with `i ≤ j`.
The five diagonals `i → i` have distinct colours. The ten remaining chords are called strict;
in one colour their positive gaps `j - i` are distinct, so the largest gap bounds their count. -/

open Finset

private def diagonals (c : Colouring) (g : Fin 3) : Finset (Fin 8) :=
  univ.image fun i => chord c g i i

private def bonus (c : Colouring) (g : Fin 3) (k : Fin 8) : ℕ :=
  if k ∈ diagonals c g then 1 else 0

private def strict : Finset (Fin 5 × Fin 5) := univ.filter fun p => p.1 < p.2

private def extra (c : Colouring) (g : Fin 3) (k : Fin 8) : ℕ :=
  (strict.filter fun p => chord c g p.1 p.2 = k).card

private lemma totalBonus (hf : IsPlaneSpanningTreePartition point f) (g : Fin 3) :
    ∑ k, bonus f g k = 5 := by
  have hinj : Function.Injective (fun i => chord f g i i) := by
    intro i j h
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact (increasing hf g hlt hlt h).elim
    · exact he
    · exact (increasing hf g hgt hgt h.symm).elim
  simp [bonus, diagonals, card_image_of_injective _ hinj]

private lemma totalExtra (c : Colouring) (g : Fin 3) : ∑ k, extra c g k = 10 := by
  unfold extra
  rw [sum_card_fiberwise_eq_card_filter]
  simp only [mem_univ, filter_true]
  decide

-- The pair `(4, 0)` is a sentinel for an interface with no counted chord of this colour.
private lemma longest (hf : IsPlaneSpanningTreePartition point f) (g : Fin 3) (k : Fin 8) :
    ∃ i j : Fin 5, (chord f g i j = k ∧ i.val + extra f g k ≤ j.val) ∨
      (i = 4 ∧ j = 0 ∧ extra f g k = 0 ∧ bonus f g k = 0) := by
  let s := strict.filter fun p => chord f g p.1 p.2 = k
  have spec : ∀ p ∈ s, p.1 < p.2 ∧ chord f g p.1 p.2 = k := by simp [s, strict]
  by_cases hs : s.Nonempty
  · let gap := fun p : Fin 5 × Fin 5 => p.2.val - p.1.val
    obtain ⟨⟨i, j⟩, hm, hmax⟩ := s.exists_max_image gap hs
    have hij := spec _ hm
    refine ⟨i, j, Or.inl ⟨hij.2, ?_⟩⟩
    have bound : s.card ≤ (range (gap (i, j))).card := by
      refine card_le_card_of_injOn (fun p => gap p - 1) ?_ ?_
      · intro p hp
        have h := (spec p hp).1
        have hle := hmax p hp
        change gap p - 1 ∈ range (gap (i, j))
        rw [mem_range]
        unfold gap at hle ⊢
        omega
      · intro p hp q hq he
        obtain ⟨hp', hpk⟩ := spec p hp
        obtain ⟨hq', hqk⟩ := spec q hq
        change gap p - 1 = gap q - 1 at he
        unfold gap at he
        rcases lt_trichotomy p.1 q.1 with h | h | h
        · exact (increasing hf g h (show p.2 < q.2 by omega) (hpk.trans hqk.symm)).elim
        · exact Prod.ext h (by omega)
        · exact (increasing hf g h (show q.2 < p.2 by omega) (hqk.trans hpk.symm)).elim
    rw [card_range] at bound
    change i.val + s.card ≤ j.val
    change s.card ≤ j.val - i.val at bound
    have : i < j := hij.1
    omega
  · have hz : extra f g k = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hs)
    by_cases hd : k ∈ diagonals f g
    · obtain ⟨i, _, hi⟩ := mem_image.mp hd
      exact ⟨i, i, Or.inl ⟨hi, by simp [hz]⟩⟩
    · exact ⟨4, 0, Or.inr ⟨rfl, rfl, hz, by simp [bonus, hd]⟩⟩

/- Label the groups `A, B, C` starting at `g`. Give weight one to each strict chord and
weight three, four, four to the diagonals of `AB, BC, CA` respectively. Also count the first
four spokes in `A` and last four in `B`, each with weight one.

Fix a colour. Its longest `CA` and `BC` chords leave only a suffix of `A` (from `a`)
and a prefix of `B` (through `b`) available for spokes and `AB` chords. The cost of these
two outer interfaces is covered by the excluded spokes, plus four just once if either
has a diagonal. Indeed, if both interfaces occur, the gap between the two endpoints in
`C` is nonnegative, so at least four spokes *in addition to* the two chord gaps are lost. -/

private def outer (c : Colouring) (g : Fin 3) := diagonals c (g + 1) ∪ diagonals c (g + 1 + 1)

private lemma cuts (hf : IsPlaneSpanningTreePartition point f) (g : Fin 3) (k : Fin 8) :
    ∃ a b : Fin 5, (∀ t, spoke f g t = k → a ≤ t) ∧
      (∀ t, spoke f (g + 1) t = k → t ≤ b) ∧
      (∀ i j, chord f g i j = k → a ≤ i ∧ j ≤ b) ∧
      extra f (g + 1) k + 4 * bonus f (g + 1) k + extra f (g + 1 + 1) k +
        4 * bonus f (g + 1 + 1) k + b.val ≤ a.val + 4 + 4 * (if k ∈ outer f g then 1 else 0) := by
  have rot : g + 1 + 1 + 1 = g := (by decide : ∀ s : Fin 3, s + 1 + 1 + 1 = s) g
  obtain ⟨b, x, hx⟩ := longest hf (g + 1) k
  obtain ⟨y, a, hy⟩ := longest hf (g + 1 + 1) k
  refine ⟨a, b, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases hy with ⟨h, _⟩ | ⟨_, ha, _⟩
    · have hne := (innerSpokes hf (g + 1 + 1) y a).2 t
      rw [rot, h] at hne
      exact le_of_not_gt fun hlt => hne hlt ht
    · omega
  · intro t ht
    rcases hx with ⟨h, _⟩ | ⟨hb, _⟩
    · exact le_of_not_gt fun hlt => (innerSpokes hf (g + 1) b x).1 t hlt (ht.trans h.symm)
    · omega
  · intro i j hij
    constructor
    · rcases hy with ⟨h, _⟩ | ⟨_, ha, _⟩
      · apply consecutive hf (g + 1 + 1) (i := y) (l := j)
        rw [rot, h, hij]
      · omega
    · rcases hx with ⟨h, _⟩ | ⟨hb, _⟩
      · exact consecutive hf g (hij.trans h.symm)
      · omega
  · have hxy : x ≤ y := by
      rcases hx with ⟨h, _⟩ | ⟨_, hx, _⟩
      · rcases hy with ⟨h', _⟩ | ⟨hy, _⟩
        · exact consecutive hf (g + 1) (h.trans h'.symm)
        · omega
      · omega
    by_cases hd : k ∈ diagonals f (g + 1) <;>
      by_cases hd' : k ∈ diagonals f (g + 1 + 1) <;>
      simp [bonus, outer, hd, hd'] at hx hy ⊢ <;> omega

private def left (c : Colouring) (g : Fin 3) (k : Fin 8) :=
  (Ico 0 4).filter fun t => spoke c g t = k

private def right (c : Colouring) (g : Fin 3) (k : Fin 8) :=
  (Ioc 0 4).filter fun t => spoke c (g + 1) t = k

-- A chord `i → j` of `AB` excludes the spokes strictly between its ends, and at least
-- one of the two endpoint spokes (otherwise there is a monochromatic triangle).
private lemma middle (hf : IsPlaneSpanningTreePartition point f) (g : Fin 3) (k : Fin 8)
    (a b : Fin 5) (ha : ∀ t, spoke f g t = k → a ≤ t)
    (hb : ∀ t, spoke f (g + 1) t = k → t ≤ b)
    (hab : ∀ i j, chord f g i j = k → a ≤ i ∧ j ≤ b) :
    (left f g k).card + (right f g k).card + extra f g k + 3 * bonus f g k + a.val ≤
      4 + b.val := by
  have hleft : ∀ t ∈ left f g k, a ≤ t ∧ spoke f g t = k := by
    intro t ht
    have h := (mem_filter.mp ht).2
    exact ⟨ha t h, h⟩
  have hright : ∀ t ∈ right f g k, t ≤ b ∧ spoke f (g + 1) t = k := by
    intro t ht
    have h := (mem_filter.mp ht).2
    exact ⟨hb t h, h⟩
  obtain ⟨i, j, ⟨hij, hgap⟩ | ⟨_, _, he, hd⟩⟩ := longest hf g k
  · obtain ⟨hai, hjb⟩ := hab i j hij
    obtain ⟨hl, hr⟩ := innerSpokes hf g i j
    rw [hij] at hl hr
    have hlim : left f g k ⊆ Icc a i := fun t ht =>
      mem_Icc.mpr ⟨(hleft t ht).1, le_of_not_gt fun h => hl t h (hleft t ht).2⟩
    have hrim : right f g k ⊆ Icc j b := fun t ht =>
      mem_Icc.mpr ⟨le_of_not_gt fun h => hr t h (hright t ht).2, (hright t ht).1⟩
    have hw : bonus f g k ≤ 1 := by unfold bonus; split <;> decide
    rcases endpoints hf g i j k hij with hi | hj
    · have hlt : left f g k ⊆ Ico a i := by
        intro t ht
        obtain ⟨hat, hti⟩ := mem_Icc.mp (hlim ht)
        exact mem_Ico.mpr ⟨hat, hti.lt_of_ne (by rintro rfl; exact hi (hleft t ht).2)⟩
      have l := card_le_card hlt
      have r := card_le_card hrim
      rw [Fin.card_Ico] at l
      rw [Fin.card_Icc] at r
      omega
    · have hgt : right f g k ⊆ Ioc j b := by
        intro t ht
        obtain ⟨hjt, htb⟩ := mem_Icc.mp (hrim ht)
        exact mem_Ioc.mpr ⟨hjt.lt_of_ne (by rintro rfl; exact hj (hright _ ht).2), htb⟩
      have l := card_le_card hlim
      have r := card_le_card hgt
      rw [Fin.card_Icc] at l
      rw [Fin.card_Ioc] at r
      omega
  · have l : left f g k ⊆ Ico a 4 := fun t ht =>
      mem_Ico.mpr ⟨(hleft t ht).1, (mem_Ico.mp (mem_filter.mp ht).1).2⟩
    have r : right f g k ⊆ Ioc 0 b := fun t ht =>
      mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp ht).1).1, (hright t ht).1⟩
    have hl := card_le_card l
    have hr := card_le_card r
    rw [Fin.card_Ico] at hl
    rw [Fin.card_Ioc] at hr
    omega

-- There are fifteen diagonal occurrences in eight colours, so some colour occurs at most
-- once. Rotate the labels to make both outer interfaces miss that colour.
private lemma missing (hf : IsPlaneSpanningTreePartition point f) :
    ∃ g, (outer f g).card < 8 := by
  have he : ∃ k, bonus f 0 k + bonus f 1 k + bonus f 2 k < 2 := by
    by_contra! h
    have hsum := sum_le_sum (s := univ) (fun k _ => h k)
    simp only [sum_add_distrib, totalBonus hf, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul] at hsum
    omega
  obtain ⟨k, hk⟩ := he
  have hm : ∃ g, k ∉ outer f g := by
    by_cases h₀ : k ∈ diagonals f 0
    · refine ⟨0, ?_⟩
      change k ∉ diagonals f 1 ∪ diagonals f 2
      simp only [mem_union]
      simp only [bonus, h₀, ite_true] at hk
      split_ifs at hk <;> simp_all
    by_cases h₁ : k ∈ diagonals f 1
    · refine ⟨1, ?_⟩
      change k ∉ diagonals f 2 ∪ diagonals f 0
      simp [bonus, h₀, h₁] at hk
      simp [h₀, hk]
    · refine ⟨2, ?_⟩
      change k ∉ diagonals f 0 ∪ diagonals f 1
      simp [h₀, h₁]
  obtain ⟨g, hg⟩ := hm
  exact ⟨g, card_lt_univ_of_notMem hg⟩

-- The total weight is 30 + 5(3 + 4 + 4) + 8 = 93. The cuts and middle bounds allow
-- at most 8 per colour, with a surcharge of 4 for at most seven colours: at most 92.
private lemma impossible (hf : IsPlaneSpanningTreePartition point f) : False := by
  obtain ⟨g, hg⟩ := missing hf
  have weight (k : Fin 8) :
      extra f g k + 3 * bonus f g k + extra f (g + 1) k + 4 * bonus f (g + 1) k +
        extra f (g + 1 + 1) k + 4 * bonus f (g + 1 + 1) k +
        (left f g k).card + (right f g k).card ≤ 8 + 4 * (if k ∈ outer f g then 1 else 0) := by
    obtain ⟨a, b, ha, hb, hab, h⟩ := cuts hf g k
    have hm := middle hf g k a b ha hb hab
    omega
  have hl : ∑ k, (left f g k).card = 4 := by
    unfold left
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  have hr : ∑ k, (right f g k).card = 4 := by
    unfold right
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  have hsum := sum_le_sum (s := univ) (fun k _ => weight k)
  simp only [sum_add_distrib, ← mul_sum, totalExtra, totalBonus hf, hl, hr, sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul, sum_boole, filter_mem_eq_inter, univ_inter,
    Nat.cast_id] at hsum
  omega

end Wheel

/-- **Complete geometric graphs not partitionable into plane spanning trees.**
The conjecture of Bose, Hurtado, Rivera-Campo and Wood is false. For some $n ≥ 1$ there are
$2n$ pairwise distinct points in the real plane, no three collinear, such that the edges of the
complete straight-line graph on them cannot be partitioned into $n$ plane spanning trees.
A partition assigns one colour to each unordered pair of distinct points. Each colour must give a
tree on all the points, and segments of that colour with four distinct ends must be disjoint.

Source: Conjecture: [Open Problem Garden, *Partition of Complete Geometric Graph into Plane Trees*
(node 37086, posted by D. R. Wood) (not read; unverified)][woodOPG37086].

Source: Refutation: [O. Aichholzer, J. Obenaus, J. Orthaber, R. Paul, P. Schnider, R. Steiner,
T. Taubner and B. Vogtenhuber, *Edge partitions of complete geometric graphs*, SoCG 2022,
LIPIcs 224 (paper 6) (not read; unverified)][aichholzer2022edgePartitions].

Source: Bumpy wheels: [J. Obenaus and J. Orthaber, arXiv:2108.05159 (abstract and Theorem 3)
(not read; unverified)][obenausOrthaber210805159]. -/
public theorem planeSpanningTreePartition_refuted : ¬ planeSpanningTreePartition := by
  intro h
  obtain ⟨_, hf⟩ := h 8 (by decide) Wheel.point Wheel.generalPosition
  exact Wheel.impossible hf

end MathlibExt.Geometry.PlaneSpanningTreePartitionOpenGardenProblem37086Wanted
