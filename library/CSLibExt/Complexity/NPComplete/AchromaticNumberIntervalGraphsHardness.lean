/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AchromaticNumberIntervalGraphsDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.Reduction
import CSLibExt.Complexity.NPComplete.NumericalMatchingWithTargetSums
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# SAT reduces to ACHROMATIC NUMBER OF INTERVAL GRAPHS

The bounded numerical matching reduction gives three lists of polynomially bounded sizes.
Tag the lists and add zero padding to turn matching into exact four-item packing.
Two disjoint cliques supply the colors for the slots of a bin and for the bins themselves.
Each item gives a star. A packing colors its center by the bin and its leaves by the slots.
Conversely, each color missing from the large clique must see almost all its colors on
leaves. The small clique and the `4p` centers can supply at most `5p` other colors, so
scaling by `5p + 1` removes the slack. Modulo `4p + 1` the unscaled sum counts items.
-/

namespace MetaMathlibExt.Complexity.NPComplete.AchromaticNumberIntervalGraphs

open AchromaticNumber (AchromaticNumberInstance AchromaticNumberFeasible)
open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal
open Cslib.Complexity.Karp (edgeGraph)
open Finset

private def width (p a : ℕ) := (5 * p + 1) * ((4 * p + 1) * a + 1)
private def capacity (p B : ℕ) := (5 * p + 1) * ((4 * p + 1) * B + 4)
private def stride (p B : ℕ) := p * capacity p B + 1
private def center (p B i : ℕ) := capacity p B + p + stride p B * i

-- A row joins its first vertex to the next `d` vertices.
private def row (u d : ℕ) : List (ℕ × ℕ) := (List.range d).map fun j => (u, u + (j + 1))

private def clique (a n : ℕ) := (List.range n).flatMap fun i => row (a + i) (n - (i + 1))

private def stars (p B : ℕ) (as : List ℕ) :=
  as.zipIdx.flatMap fun t => row (center p B t.2) (width p t.1)

private def edges (p B : ℕ) (as : List ℕ) :=
  clique 0 (capacity p B) ++ clique (capacity p B) p ++ stars p B as

private def gadget (p B : ℕ) (as : List ℕ) : AchromaticNumberInstance :=
  (center p B as.length, edges p B as, capacity p B + p)

variable {p B u v : ℕ} {as : List ℕ}

private theorem mem_row {c d : ℕ} : (u, v) ∈ row c d ↔ u = c ∧ c < v ∧ v ≤ c + d := by
  simp only [row, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩
    omega
  · intro h
    exact ⟨v - c - 1, by omega, by omega, by omega⟩

private theorem mem_clique {a n : ℕ} :
    (u, v) ∈ clique a n ↔ a ≤ u ∧ u < v ∧ v < a + n := by
  simp only [clique, List.mem_flatMap, List.mem_range, mem_row]
  constructor
  · rintro ⟨i, hi, h⟩
    omega
  · intro h
    exact ⟨u - a, by omega, by omega⟩

private theorem mem_stars : (u, v) ∈ stars p B as ↔
    ∃ i : Fin as.length, u = center p B i ∧ u < v ∧ v ≤ u + width p (as.get i) := by
  simp only [stars, List.mem_flatMap, List.mem_zipIdx_iff_getElem?, mem_row]
  constructor
  · rintro ⟨⟨a, i⟩, h, rfl, h₁, h₂⟩
    change as[i]? = some a at h
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨⟨i, hi⟩, rfl, h₁, h₂⟩
  · rintro ⟨i, rfl, h⟩
    exact ⟨(as.get i, i.val), List.getElem?_eq_some_iff.mpr ⟨i.isLt, rfl⟩, rfl, h⟩

private theorem mem_edges : (u, v) ∈ edges p B as ↔
    (u < v ∧ v < capacity p B) ∨ (capacity p B ≤ u ∧ u < v ∧ v < capacity p B + p) ∨
    ∃ i : Fin as.length, u = center p B i ∧ u < v ∧ v ≤ u + width p (as.get i) := by
  simp [edges, mem_clique, mem_stars]

private theorem nodup_rows {α : Type} {l : List α} {f : α → ℕ} (d : α → ℕ)
    (h : (l.map f).Nodup) : (l.flatMap fun i => row (f i) (d i)).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => List.nodup_range.map ?_, ?_⟩
  · intro j k hjk
    simpa using hjk
  · exact (List.pairwise_map.mp h).imp fun {i j} hij ⟨x, y⟩ h₁ h₂ =>
      hij ((mem_row.mp h₁).1.symm.trans (mem_row.mp h₂).1)

private theorem low_center (p B i : ℕ) : capacity p B + p ≤ center p B i :=
  Nat.le_add_right _ _

private theorem center_step {i j : ℕ} (h : i < j) :
    center p B i + stride p B ≤ center p B j := by
  simpa [center, Nat.mul_succ, add_assoc] using
    Nat.add_le_add_left (Nat.mul_le_mul_left (stride p B) h) (capacity p B + p)

private theorem nodup_edges (p B : ℕ) (as : List ℕ) : (edges p B as).Nodup := by
  have hc (a n : ℕ) : (clique a n).Nodup :=
    nodup_rows (f := fun i => a + i) _ (List.nodup_range.map fun _ _ => Nat.add_left_cancel)
  have hs : (stars p B as).Nodup := by
    apply nodup_rows (f := fun t : ℕ × ℕ => center p B t.2)
    have h : (as.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd, ← List.range_eq_range']
      exact List.nodup_range
    rw [← Function.comp_def (center p B) Prod.snd, ← List.map_map]
    exact h.map (fun i j he => Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _)
      (Nat.add_left_cancel he))
  refine List.nodup_append'.mpr ⟨List.nodup_append'.mpr ⟨hc _ _, hc _ _, ?_⟩, hs, ?_⟩
  · rintro ⟨x, y⟩ h₁ h₂
    rw [mem_clique] at h₁ h₂
    omega
  · rintro ⟨x, y⟩ h₁ h₂
    obtain ⟨i, rfl, -⟩ := mem_stars.mp h₂
    simp only [List.mem_append, mem_clique] at h₁
    have := low_center p B i
    omega

private theorem width_sum (p : ℕ) (as : List ℕ) (s : Finset (Fin as.length)) :
    ∑ i ∈ s, width p (as.get i) =
      (5 * p + 1) * ((4 * p + 1) * (∑ i ∈ s, as.get i) + s.card) := by
  simp only [width, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    mul_one]

private theorem total_width (hl : as.length = 4 * p) (hs : as.sum = p * B) :
    ∑ i, width p (as.get i) = p * capacity p B := by
  rw [width_sum, card_univ, Fintype.card_fin, ← List.sum_ofFn, List.ofFn_get, hl, hs]
  unfold capacity
  ring

private theorem width_lt (hl : as.length = 4 * p) (hs : as.sum = p * B) (i : Fin as.length) :
    width p (as.get i) < stride p B := by
  rw [stride, ← total_width hl hs]
  exact Nat.lt_succ_of_le (Finset.single_le_sum (f := fun j => width p (as.get j))
    (fun _ _ => Nat.zero_le _) (mem_univ i))

private theorem edge_bounds (hl : as.length = 4 * p) (hs : as.sum = p * B)
    (h : (u, v) ∈ edges p B as) : u < v ∧ v < center p B as.length := by
  have := low_center p B as.length
  rcases mem_edges.mp h with h | h | ⟨i, rfl, h₁, h₂⟩
  · omega
  · omega
  · have := center_step (p := p) (B := B) i.isLt
    have := width_lt hl hs i
    omega

-- Each row is an initial segment of the vertices to its right. End the interval at
-- its last neighbor, or at its own left endpoint when the row is empty.
private theorem interval (p B : ℕ) (as : List ℕ) :
    IntervalGraphCompletion.IsIntervalGraph (edgeGraph (center p B as.length) (edges p B as)) := by
  let n := center p B as.length
  let P (i j : ℕ) := j = i ∨ (i, j) ∈ edges p B as
  let r (i : ℕ) := Nat.findGreatest (P i) n
  have hr (i : Fin n) : i.val ≤ r i := Nat.le_findGreatest i.isLt.le (Or.inl rfl)
  have hrow (i j : Fin n) (h : i < j) : (i.val, j.val) ∈ edges p B as ↔ j.val ≤ r i := by
    refine ⟨fun he => Nat.le_findGreatest j.isLt.le (Or.inr he), fun hj => ?_⟩
    have hf : P i (r i) := Nat.findGreatest_spec i.isLt.le (Or.inl rfl)
    change i.val < j.val at h
    rcases hf with he | he
    · omega
    rcases mem_edges.mp he with he | he | ⟨k, hk, _, hv⟩
    · exact mem_edges.mpr (.inl (by omega))
    · exact mem_edges.mpr (.inr (.inl (by omega)))
    · exact mem_edges.mpr (.inr (.inr ⟨k, hk, h, hj.trans hv⟩))
  let I (i : Fin n) := Set.Icc (i.val : ℝ) (r i : ℝ)
  have aux (i j : Fin n) (h : i < j) :
      (edgeGraph n (edges p B as)).Adj i j ↔ (I i ∩ I j).Nonempty := by
    rw [edgeGraph, SimpleGraph.fromRel_adj]
    change i.val < j.val at h
    constructor
    · rintro ⟨-, he | he⟩
      · exact ⟨j, ⟨Nat.cast_le.mpr h.le, Nat.cast_le.mpr ((hrow i j h).mp he)⟩,
          le_rfl, Nat.cast_le.mpr (hr j)⟩
      · rcases mem_edges.mp he with he | he | ⟨_, _, he, _⟩ <;> omega
    · rintro ⟨x, hx, hy⟩
      exact ⟨ne_of_lt (show i < j from h), Or.inl ((hrow i j h).mpr
        (Nat.cast_le.mp (hy.1.trans hx.2)))⟩
  refine ⟨fun i => i.val, fun i => r i, fun i => Nat.cast_le.mpr (hr i), fun i j h => ?_⟩
  rcases lt_or_gt_of_ne h with hij | hij
  · exact aux i j hij
  · rw [SimpleGraph.adj_comm, Set.inter_comm]
    exact aux j i hij

private theorem wellFormed (hl : as.length = 4 * p) (hs : as.sum = p * B) :
    WellFormed (gadget p B as) := by
  have hA : 0 < capacity p B := Nat.mul_pos (by omega) (by omega)
  refine ⟨⟨nodup_edges _ _ _, ?_⟩, interval _ _ _, Nat.add_pos_left hA _⟩
  rintro ⟨x, y⟩ h
  have ⟨hlt, hy⟩ := edge_bounds hl hs h
  exact ⟨hlt.trans hy, hy, hlt.ne, fun he => hlt.asymm (edge_bounds hl hs he).1⟩

-- Label all leaf positions of a bin by the colors of the large clique.
private def slots (as : List ℕ) (bin : Fin as.length → Fin p) (k : Fin p) :=
  (univ.filter fun i => bin i = k).sigma (α := fun _ => ℕ) fun i => range (width p (as.get i))

private theorem card_slots (bin : Fin as.length → Fin p) (k : Fin p) :
    (slots as bin k).card = ∑ i with bin i = k, width p (as.get i) := by
  simp only [slots, card_sigma, card_range]

private theorem label_slots (h : ExactFourBin p B as) :
    ∃ (bin : Fin as.length → Fin p) (f : Fin as.length → ℕ → Fin (capacity p B)),
      ∀ (k : Fin p) (a : Fin (capacity p B)),
        ∃ i, bin i = k ∧ ∃ j < width p (as.get i), f i j = a := by
  classical
  obtain ⟨bin, hc, hs⟩ := h
  have hcard (k : Fin p) : (slots as bin k).card = capacity p B := by
    rw [card_slots, width_sum, hc, hs, capacity]
  let e (k : Fin p) := equivFinOfCardEq (hcard k)
  let f (i : Fin as.length) (j : ℕ) : Fin (capacity p B) :=
    if hj : j < width p (as.get i) then
      e (bin i) ⟨⟨i, j⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl⟩, mem_range.mpr hj⟩⟩
    else ⟨0, Nat.mul_pos (by omega) (by omega)⟩
  refine ⟨bin, f, fun k a => ?_⟩
  obtain ⟨⟨⟨i, j⟩, hm⟩, ha⟩ := (e k).surjective a
  obtain ⟨hi, hj⟩ := mem_sigma.mp hm
  have hk : bin i = k := (mem_filter.mp hi).2
  have hj' : j < width p (as.get i) := mem_range.mp hj
  subst k
  exact ⟨i, rfl, j, hj', by simpa only [f, dite_eq_left hj'] using ha⟩

private theorem of_packing (hl : as.length = 4 * p) (hs : as.sum = p * B)
    (h : ExactFourBin p B as) : AchromaticNumberFeasible (gadget p B as) := by
  obtain ⟨bin, f, hf⟩ := label_slots h
  let A := capacity p B
  let K := A + p
  let n := center p B as.length
  let idx (v : ℕ) := (v - K) / stride p B
  let c (v : ℕ) := if v < K then v else
    if hi : idx v < as.length then
      if v = center p B (idx v) then A + (bin ⟨idx v, hi⟩).val
      else (f ⟨idx v, hi⟩ (v - center p B (idx v) - 1)).val
    else 0
  have hc (v : ℕ) : c v < K := by
    have hA : 0 < A := Nat.mul_pos (by omega) (by omega)
    unfold c
    split_ifs <;> unfold K <;> omega
  let l := List.ofFn fun v : Fin n => c v
  have hlc (v : ℕ) (hv : v < n) : l.getD v 0 = c v := by
    rw [List.getD_eq_getElem _ _ (by simpa [l]), List.getElem_ofFn]
  have fixed (v : ℕ) (hv : v < K) : l.getD v 0 = v := by
    rw [hlc v (hv.trans_le (low_center _ _ _)), show c v = v from ite_eq_left hv]
  have hstar (i : Fin as.length) (j : ℕ) (hj : j ≤ width p (as.get i)) :
      l.getD (center p B i + j) 0 =
        if j = 0 then A + (bin i).val else (f i (j - 1)).val := by
    have hj' := hj.trans_lt (width_lt hl hs i)
    have hn : center p B i + j < n :=
      (Nat.add_lt_add_left hj' _).trans_le (center_step i.isLt)
    have hi : idx (center p B i + j) = i.val := by
      change (K + stride p B * i.val + j - K) / stride p B = i.val
      rw [add_assoc, Nat.add_sub_cancel_left, Nat.mul_add_div (by unfold stride; omega),
        Nat.div_eq_of_lt hj', add_zero]
    have hK : K ≤ center p B i + j := (low_center _ _ _).trans (Nat.le_add_right _ _)
    rw [hlc _ hn]
    simp only [c, ite_eq_right (not_lt.mpr hK), hi, dite_eq_left i.isLt, Fin.eta,
      Nat.add_sub_cancel_left, Nat.add_eq_left]
  have hcenter (i : Fin as.length) : l.getD (center p B i) 0 = A + (bin i).val :=
    (hstar i 0 (Nat.zero_le _)).trans (ite_eq_left rfl)
  have hleaf (i : Fin as.length) (v : ℕ) (h₁ : center p B i < v)
      (h₂ : v ≤ center p B i + width p (as.get i)) : l.getD v 0 < A := by
    have he := hstar i (v - center p B i) (by omega)
    rw [Nat.add_sub_of_le h₁.le, ite_eq_right (by omega)] at he
    exact he ▸ (f i (v - center p B i - 1)).isLt
  have pair (a b : ℕ) (hab : a < b) (hb : b < K) :
      ∃ e ∈ edges p B as, (l.getD e.1 0 = a ∧ l.getD e.2 0 = b) ∨
        (l.getD e.1 0 = b ∧ l.getD e.2 0 = a) := by
    by_cases h₁ : b < A
    · exact ⟨(a, b), mem_edges.mpr (.inl ⟨hab, h₁⟩), .inl ⟨fixed a (hab.trans hb), fixed b hb⟩⟩
    by_cases h₂ : A ≤ a
    · exact ⟨(a, b), mem_edges.mpr (.inr (.inl ⟨h₂, hab, hb⟩)),
        .inl ⟨fixed a (hab.trans hb), fixed b hb⟩⟩
    obtain ⟨i, hi, j, hj, he⟩ := hf ⟨b - A, by unfold K at hb; omega⟩ ⟨a, by omega⟩
    refine ⟨(center p B i, center p B i + (j + 1)),
      mem_edges.mpr (.inr (.inr ⟨i, rfl, by omega, by omega⟩)), .inr ⟨?_, ?_⟩⟩
    · rw [hcenter, hi]
      exact Nat.add_sub_of_le (by omega)
    · rw [hstar i (j + 1) hj, ite_eq_right (by omega), Nat.add_sub_cancel, he]
  refine ⟨K, le_rfl, l, List.length_ofFn, fun v hv => (hlc v hv).symm ▸ hc v,
    fun a ha => ⟨a, ha.trans_le (low_center _ _ _), fixed a ha⟩, ?_, ?_⟩
  · rintro ⟨u, v⟩ huv
    change l.getD u 0 ≠ l.getD v 0
    rcases mem_edges.mp huv with h | h | ⟨i, rfl, h₁, h₂⟩
    · rw [fixed u (by unfold K A; omega), fixed v (by unfold K A; omega)]
      exact h.1.ne
    · rw [fixed u (h.2.1.trans h.2.2), fixed v h.2.2]
      exact h.2.1.ne
    · rw [hcenter]
      exact ((hleaf i v h₁ h₂).trans_le (Nat.le_add_right _ _)).ne'
  · intro a ha b hb hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact pair a b hlt hb
    obtain ⟨e, he, ho⟩ := pair b a hlt ha
    exact ⟨e, he, ho.symm⟩

-- A missing color can meet large-clique colors on the small clique, at star centers,
-- or on leaves of stars whose center has this color. Only the last set can be large.
private theorem slot_bound (bin : Fin as.length → Fin p) (k : Fin p) (c : ℕ → ℕ) (b : ℕ)
    (hb : b ∉ (range (capacity p B)).image c)
    (hc : ∀ i : Fin as.length, c (center p B i) = b → bin i = k)
    (hpairs : ∀ a ∈ (range (capacity p B)).image c, ∃ e ∈ edges p B as,
      (c e.1 = b ∧ c e.2 = a) ∨ (c e.1 = a ∧ c e.2 = b)) :
    ((range (capacity p B)).image c).card ≤ p + as.length + (slots as bin k).card := by
  let A := capacity p B
  let small := (range p).image fun i => c (A + i)
  let mid := univ.image fun i : Fin as.length => c (center p B i)
  let leaves := (slots as bin k).image fun t => c (center p B t.1 + (t.2 + 1))
  have hsub : (range A).image c ⊆ small ∪ mid ∪ leaves := by
    intro a ha
    obtain ⟨⟨u, v⟩, he, ho⟩ := hpairs a ha
    change c u = b ∧ c v = a ∨ c u = a ∧ c v = b at ho
    have hx (x : ℕ) (h : x < A) : c x ≠ b := fun h' =>
      hb (mem_image.mpr ⟨x, mem_range.mpr h, h'⟩)
    have hy (x : ℕ) (h : A ≤ x) (h' : x < A + p) (heq : c x = a) : a ∈ small :=
      mem_image.mpr ⟨x - A, mem_range.mpr (by omega), by rwa [Nat.add_sub_of_le h]⟩
    rw [mem_union, mem_union]
    rcases mem_edges.mp he with ⟨hu, hv⟩ | ⟨hu, huv, hv⟩ | ⟨i, rfl, h₁, h₂⟩
    · exact False.elim (ho.elim (fun h => hx u (hu.trans hv) h.1) (fun h => hx v hv h.2))
    · exact .inl (.inl (ho.elim (fun h => hy v (hu.trans huv.le) hv h.2)
        (fun h => hy u hu (huv.trans hv) h.1)))
    · rcases ho with ⟨heq, rfl⟩ | ⟨heq, -⟩
      · right
        refine mem_image.mpr ⟨⟨i, v - center p B i - 1⟩, mem_sigma.mpr
          ⟨mem_filter.mpr ⟨mem_univ _, hc i heq⟩, mem_range.mpr ?_⟩, ?_⟩
        · change v - center p B i - 1 < width p (as.get i)
          omega
        · congr 1; dsimp; omega
      · exact .inl (.inr (mem_image.mpr ⟨i, mem_univ _, heq⟩))
  apply (card_le_card hsub).trans
  apply (card_union_le _ _).trans
  refine Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) card_image_le
  · exact card_image_le.trans (card_range _).le
  · exact card_image_le.trans (by simp)

private theorem packing_of_slots (hp : 0 < p) (hl : as.length = 4 * p) (hs : as.sum = p * B)
    (bin : Fin as.length → Fin p)
    (h : ∀ k, capacity p B ≤ p + as.length + (slots as bin k).card) : ExactFourBin p B as := by
  have hle (k : Fin p) (_ : k ∈ univ) : capacity p B ≤ (slots as bin k).card := by
    have hk := h k
    rw [card_slots, width_sum, capacity] at hk ⊢
    by_contra! hlt
    have hstep := Nat.mul_le_mul_left (5 * p + 1)
      (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left hlt))
    rw [Nat.mul_succ] at hstep
    omega
  have heq (k : Fin p) : capacity p B = (slots as bin k).card := by
    apply (sum_eq_sum_iff_of_le hle).mp _ k (mem_univ _)
    simp only [card_slots, sum_fiberwise, total_width hl hs, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul]
  have splitSize (k : Fin p) : (univ.filter fun i => bin i = k).card = 4 ∧
      (∑ i with bin i = k, as.get i) = B := by
    have hk := heq k
    rw [capacity, card_slots, width_sum] at hk
    have hval := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 5 * p + 1) hk
    have hcard : (univ.filter fun i => bin i = k).card < 4 * p + 1 := by
      have := card_le_univ (univ.filter fun i => bin i = k)
      rw [Fintype.card_fin] at this
      omega
    have hmod := congrArg (· % (4 * p + 1)) hval
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 4 < 4 * p + 1),
      Nat.add_comm (_ * _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcard] at hmod
    rw [← hmod] at hval
    exact ⟨hmod.symm, (Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4 * p + 1)
      (Nat.add_right_cancel hval)).symm⟩
  exact ⟨bin, fun k => (splitSize k).1, fun k => (splitSize k).2⟩

private theorem to_packing (hp : 0 < p) (hl : as.length = 4 * p) (hs : as.sum = p * B)
    (h : AchromaticNumberFeasible (gadget p B as)) : ExactFourBin p B as := by
  obtain ⟨q, hq, l, -, hlt, -, hprop, hall⟩ := h
  let c (i : ℕ) := l.getD i 0
  let A := capacity p B
  change A + p ≤ q at hq
  have hdiff (u v : ℕ) (h₁ : u < v) (h₂ : v < A) : c u ≠ c v :=
    hprop (u, v) (mem_edges.mpr (.inl ⟨h₁, h₂⟩))
  have hcard : ((range A).image c).card = A := by
    rw [card_image_of_injOn, card_range]
    intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact (hdiff i j h (mem_range.mp hj) he).elim
    · exact h
    · exact (hdiff j i h (mem_range.mp hi) he.symm).elim
  have hsub : (range A).image c ⊆ range q := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    have := mem_range.mp hi
    have hk : A + p ≤ center p B as.length := low_center _ _ _
    exact mem_range.mpr (hlt i (by change i < center p B as.length; omega))
  have hsize : p ≤ (range q \ (range A).image c).card := by
    rw [card_sdiff_of_subset hsub, hcard, card_range]
    omega
  obtain ⟨t, ht, htc⟩ := exists_subset_card_eq hsize
  let e := equivFinOfCardEq htc
  let bin (i : Fin as.length) : Fin p :=
    if hi : c (center p B i) ∈ t then e ⟨_, hi⟩ else ⟨0, hp⟩
  apply packing_of_slots hp hl hs bin
  intro k
  let b := e.symm k
  obtain ⟨hb, hn⟩ := mem_sdiff.mp (ht b.property)
  apply hcard.ge.trans
  refine slot_bound bin k c b.val hn ?_ ?_
  · intro i hi
    simp only [bin, hi, dite_eq_left b.property, Subtype.coe_eta, b, Equiv.apply_symm_apply]
  · intro a ha
    exact hall b.val (mem_range.mp hb) a (mem_range.mp (hsub ha)) (fun he => hn (he ▸ ha))

/-! ### From bounded matching to exact four-item packing -/

open NumericalMatchingWithTargetSums (NumericalMatchingWithTargetSumsInstance
  NumericalMatchingWithTargetSumsFeasible satToBoundedMatching)

private abbrev Match := NumericalMatchingWithTargetSumsInstance
private def limit (n : ℕ) := 128 * (n + 1) ^ 2
private def base (n : ℕ) := 4 * limit n + 1
private def target (n : ℕ) := base n * 31 + limit n

-- Four items in a bin cannot carry out of the low digit. The high digit, in base five,
-- forces one X, one Y, one complementary target, and one zero padding item.
private def items (a : Match) :=
  let n := a.1.length
  (a.1.map fun x => base n * 1 + x) ++ (a.2.1.map fun y => base n * 5 + y) ++
    (a.2.2.map fun z => base n * 25 + (limit n - z)) ++ a.1.map (fun _ => 0)

private def tag (t : Fin 4) : ℕ := if t = 0 then 1 else if t = 1 then 5 else if t = 2 then 25 else 0

private def digit (a : Match) (t : Fin 4) (i : Fin a.1.length) :=
  if t = 0 then a.1.getD i 0 else if t = 1 then a.2.1.getD i 0
  else if t = 2 then limit a.1.length - a.2.2.getD i 0 else 0

private theorem four_tags (n : Fin 4 → ℕ) (hn : ∑ t, n t = 4)
    (ht : ∑ t, n t * tag t = 31) (t : Fin 4) : n t = 1 := by
  simp [Fin.sum_univ_four, tag] at hn ht
  fin_cases t <;> simp <;> omega

private theorem pack_iff (a : Match) (hy : a.2.1.length = a.1.length)
    (hz : a.2.2.length = a.1.length)
    (hv : ∀ v ∈ a.1 ++ a.2.1 ++ a.2.2, v ≤ limit a.1.length) :
    NumericalMatchingWithTargetSumsFeasible a ↔
      ExactFourBin a.1.length (target a.1.length) (items a) := by
  let n := a.1.length
  have len : (items a).length = 4 * n := by simp [items, hy, hz, n]; omega
  let e : Fin 4 × Fin n ≃ Fin (items a).length := finProdFinEquiv.trans (finCongr len.symm)
  have atIndex (t : Fin 4) (i : Fin n) :
      (items a).get (e (t, i)) = base n * tag t + digit a t i := by
    have hi : i.val < a.1.length := i.isLt
    have hi' : i.val < a.2.1.length := by omega
    have hi'' : i.val < a.2.2.length := by omega
    change (items a)[i.val + n * t.val]'((e (t, i)).isLt) = _
    fin_cases t <;> simp only [items, n, List.getElem_append, List.length_append, List.length_map,
      tag, digit, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi',
      List.getD_eq_getElem _ _ hi'', List.getElem_map] <;>
      norm_num <;> split_ifs <;> first | omega | (congr 3; omega)
  have bound (i : Fin n) : a.2.2.getD i 0 ≤ limit n := by
    apply hv
    rw [List.getD_eq_getElem _ _ (by rw [hz]; exact i.isLt)]
    exact List.mem_append_right _ (List.getElem_mem _)
  have low (t : Fin 4) (i : Fin n) : digit a t i ≤ limit n := by
    unfold digit
    split
    · apply hv
      rw [List.getD_eq_getElem _ _ i.isLt]
      exact List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem _))
    split
    · apply hv
      rw [List.getD_eq_getElem _ _ (by rw [hy]; exact i.isLt)]
      exact List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem _))
    split
    · exact Nat.sub_le _ _
    · exact Nat.zero_le _
  let fiber (b : Fin (items a).length → Fin n) (k : Fin n) (t : Fin 4) :=
    univ.filter fun i : Fin n => b (e (t, i)) = k
  have reindex (b : Fin (items a).length → Fin n) (k : Fin n) (f : Fin (items a).length → ℕ) :
      (∑ i with b i = k, f i) = ∑ t, ∑ i ∈ fiber b k t, f (e (t, i)) := by
    rw [sum_filter, ← e.sum_comp, Fintype.sum_prod_type]
    simp only [fiber, sum_filter]
  have count (b : Fin (items a).length → Fin n) (k : Fin n) :
      (univ.filter fun i => b i = k).card = ∑ t, (fiber b k t).card := by
    simpa using reindex b k (fun _ => 1)
  have weight (b : Fin (items a).length → Fin n) (k : Fin n) :
      (∑ i with b i = k, (items a).get i) =
        base n * (∑ t, (fiber b k t).card * tag t) +
        ∑ t, ∑ i ∈ fiber b k t, digit a t i := by
    rw [reindex b k]
    simp only [atIndex, sum_add_distrib, sum_const, smul_eq_mul, mul_left_comm _ (base n),
      ← Finset.mul_sum]
  have digitSum (s : Fin 4 → Fin n) : (∑ t, digit a t (s t)) = limit n ↔
      a.1.getD (s 0) 0 + a.2.1.getD (s 1) 0 = a.2.2.getD (s 2) 0 := by
    have hb := bound (s 2)
    rw [Fin.sum_univ_four]
    change a.1.getD (s 0) 0 + a.2.1.getD (s 1) 0 + (limit n - a.2.2.getD (s 2) 0) +
      0 = limit n ↔ _
    omega
  constructor
  · rintro ⟨σ, τ, h⟩
    let π (t : Fin 4) : Equiv.Perm (Fin n) :=
      if t = 0 then σ else if t = 1 then τ else Equiv.refl _
    let b (i : Fin (items a).length) := (π (e.symm i).1).symm (e.symm i).2
    have hf (k : Fin n) (t : Fin 4) : fiber b k t = {π t k} := by
      ext i
      simp [fiber, b, Equiv.symm_apply_eq]
    refine ⟨b, fun k => by simp [count b k, hf], fun k => ?_⟩
    have hd := (digitSum (fun t => π t k)).mpr (h k)
    rw [weight]
    simp only [hf, card_singleton, one_mul, sum_singleton, hd]
    simp [target, Fin.sum_univ_four, tag, n]
  · rintro ⟨b, hc, hw⟩
    have data (k : Fin n) : (∀ t, (fiber b k t).card = 1) ∧
        (∑ t, ∑ i ∈ fiber b k t, digit a t i) = limit n := by
      have hn := (count b k).symm.trans (hc k)
      have he := (weight b k).symm.trans (hw k)
      have hlt : (∑ t, ∑ i ∈ fiber b k t, digit a t i) < base n := by
        apply lt_of_le_of_lt (Finset.sum_le_sum (fun t _ =>
          sum_le_card_nsmul (fiber b k t) _ (limit n) fun i _ => low t i))
        simp only [smul_eq_mul, ← sum_mul, hn, base, Nat.lt_succ_self]
      change _ = base n * 31 + limit n at he
      have hd := congrArg (· / base n) he
      have hp : 0 < base n := Nat.succ_pos _
      rw [Nat.mul_add_div hp, Nat.mul_add_div hp, Nat.div_eq_of_lt hlt,
        Nat.div_eq_of_lt (by unfold base; omega : limit n < base n), add_zero, add_zero] at hd
      rw [hd] at he
      exact ⟨four_tags _ hn hd, Nat.add_left_cancel he⟩
    have surj (t : Fin 4) : Function.Surjective (fun i : Fin n => b (e (t, i))) := by
      intro k
      obtain ⟨i, hi⟩ := card_eq_one.mp ((data k).1 t)
      exact ⟨i, (mem_filter.mp (show i ∈ fiber b k t by rw [hi]; simp)).2⟩
    let π (t : Fin 4) : Equiv.Perm (Fin n) :=
      Equiv.ofBijective _ ⟨Finite.injective_iff_surjective.mpr (surj t), surj t⟩
    have hf (k : Fin n) (t : Fin 4) : fiber b k t = {(π t).symm k} := by
      ext i
      rw [mem_singleton, Equiv.eq_symm_apply, mem_filter, and_iff_right (mem_univ _)]
      rfl
    refine ⟨(π 2).trans (π 0).symm, (π 2).trans (π 1).symm, fun i => ?_⟩
    have hd := (data (π 2 i)).2
    simp only [hf, sum_singleton] at hd
    have h := (digitSum (fun t => (π t).symm (π 2 i))).mp hd
    rw [Equiv.symm_apply_apply] at h
    exact h

/-! ### Polynomial time on the unary packing output -/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Polynomial (C X)

private abbrev Input := List ℕ × List ℕ × List (List ℕ)

private theorem polyRow {α : Type} [BitstringEncoding α] {u d : α → ℕ}
    (hu : PolyRaw u) (hd : PolyRaw fun x => List.range (d x)) :
    PolyRaw fun x => row (u x) (d x) := by
  have h : PolyRaw (fun t : α × ℕ => u t.1) := PolyRaw.fst.comp hu
  exact PolyRaw.listMap hd (h.pair (h.natAdd (PolyRaw.snd.comp PolyRaw.succ)))

private theorem polyClique {α : Type} [BitstringEncoding α] {a n : α → ℕ}
    (ha : PolyRaw a) (hn : PolyRaw fun x => List.range (n x)) :
    PolyRaw fun x => clique (a x) (n x) := by
  let T := ℕ × List ℕ
  have h : PolyRaw (fun x : T => clique x.1 x.2.length) := by
    have hi : PolyRaw (fun y : T × ℕ => y.1.1 + y.2) :=
      (PolyRaw.fst.comp PolyRaw.fst).natAdd PolyRaw.snd
    have hd : PolyRaw (fun y : T × ℕ => y.1.2.length - (y.2 + 1)) :=
      ((PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.length).natSub (PolyRaw.snd.comp PolyRaw.succ)
    refine PolyRaw.listFlatMap (PolyRaw.snd.comp PolyRaw.rangeLength)
      (polyRow hi (PolyRaw.range hd X ?_))
    intro y
    unfold T at y
    have := PolyRaw.length_le_encode_list y.1.2
    simp only [Polynomial.eval_X, PolyRaw.encode_prod, List.length_append, length_delimit]
    omega
  exact ((ha.pair hn).comp h).congr fun x => by simp

private def emit (d : Input) := gadget d.1.length d.2.1.length (d.2.2.map List.length)

private theorem polyEmit : PolyRaw emit := by
  have hp : PolyRaw (fun d : Input => d.1.length) := PolyRaw.fst.comp PolyRaw.length
  have hb : PolyRaw (fun d : Input => d.2.1.length) := PolyRaw.snd_fst.comp PolyRaw.length
  have scale := ((PolyRaw.const 5).natMul hp).comp PolyRaw.succ
  have radix := ((PolyRaw.const 4).natMul hp).comp PolyRaw.succ
  have hA : PolyRaw (fun d : Input => capacity d.1.length d.2.1.length) :=
    scale.natMul ((radix.natMul hb).natAdd (PolyRaw.const 4))
  have hK := hA.natAdd hp
  have hD := (hp.natMul hA).comp PolyRaw.succ
  let bound : Polynomial ℕ := (C 5 * X + 1) * ((C 4 * X + 1) * X + C 4)
  have hr := PolyRaw.range hA bound fun d => by
    have h₁ := PolyRaw.length_le_encode_list d.1
    have h₂ := PolyRaw.length_le_encode_list d.2.1
    simp only [bound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, capacity, PolyRaw.encode_prod, List.length_append,
      length_delimit]
    gcongr <;> omega
  have hw : PolyRaw (fun y : Input × List ℕ × ℕ => width y.1.1.length y.2.1.length) :=
    (PolyRaw.fst.comp scale).natMul
      (((PolyRaw.fst.comp radix).natMul (PolyRaw.snd_fst.comp PolyRaw.length)).comp PolyRaw.succ)
  have hwRange := PolyRaw.range hw bound fun y => by
    have h₁ := PolyRaw.length_le_encode_list y.1.1
    have h₂ := PolyRaw.length_le_encode_list y.2.1
    simp only [bound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, width, PolyRaw.encode_prod, List.length_append,
      length_delimit]
    gcongr <;> omega
  have hc : PolyRaw (fun y : Input × List ℕ × ℕ => center y.1.1.length y.1.2.1.length y.2.2) :=
    (PolyRaw.fst.comp hK).natAdd ((PolyRaw.fst.comp hD).natMul PolyRaw.snd_snd)
  have he : PolyRaw (fun d : Input => stars d.1.length d.2.1.length (d.2.2.map List.length)) := by
    simp only [stars, List.zipIdx_map, List.flatMap_map, Prod.map_fst, Prod.map_snd, id_eq]
    exact PolyRaw.listFlatMapIdx PolyRaw.snd_snd (polyRow hc hwRange)
  have hn := hK.natAdd (hD.natMul (PolyRaw.snd_snd.comp PolyRaw.length))
  have he₁ := polyClique (PolyRaw.const 0) hr
  have he₂ := polyClique hA (PolyRaw.fst.comp PolyRaw.rangeLength)
  exact (hn.pair (((he₁.append he₂).append he).pair hK)).congr fun d => by
    simp only [emit, gadget, edges, center, stride, List.length_map]

private def expand (a : Match) : Input :=
  let B := target a.1.length
  (a.1, List.range B, (items a).map fun v => List.range (v - (v - B)))

-- Cap the unary conversion even outside the image of the matching reduction.
private theorem polyExpand : PolyRaw expand := by
  have hn : PolyRaw (fun a : Match => a.1.length) := PolyRaw.fst.comp PolyRaw.length
  have hlim : PolyRaw (fun a : Match => limit a.1.length) := by
    refine (PolyRaw.polyEval (C 128 * (X + 1) ^ 2) hn).congr fun a => ?_
    simp [limit]
  have hb := ((PolyRaw.const 4).natMul hlim).comp PolyRaw.succ
  have ht : PolyRaw (fun a : Match => target a.1.length) :=
    (hb.natMul (PolyRaw.const 31)).natAdd hlim
  have hbase : PolyRaw (fun t : Match × ℕ => base t.1.1.length) := PolyRaw.fst.comp hb
  have hi : PolyRaw items := by
    have htag (j : ℕ) := hbase.natMul (PolyRaw.const j)
    exact (((PolyRaw.listMap PolyRaw.fst ((htag 1).natAdd PolyRaw.snd)).append
      (PolyRaw.listMap PolyRaw.snd_fst ((htag 5).natAdd PolyRaw.snd))).append
        (PolyRaw.listMap PolyRaw.snd_snd
          ((htag 25).natAdd ((PolyRaw.fst.comp hlim).natSub PolyRaw.snd)))).append
          (PolyRaw.listMap PolyRaw.fst (PolyRaw.const 0))
  let L : Polynomial ℕ := C 128 * (X + 1) ^ 2
  let Q : Polynomial ℕ := (C 4 * L + 1) * C 31 + L
  have he (m n : ℕ) (hm : m ≤ n) : target m ≤ Q.eval n := by
    simp only [Q, L, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, target, base, limit]
    gcongr
  have hr := PolyRaw.range ht Q fun a => by
    apply he
    have := PolyRaw.length_le_encode_list a.1
    rw [PolyRaw.encode_prod, List.length_append, length_delimit]
    omega
  have hv : PolyRaw (fun t : Match × ℕ => t.2 - (t.2 - target t.1.1.length)) :=
    PolyRaw.snd.natSub (PolyRaw.snd.natSub (PolyRaw.fst.comp ht))
  refine PolyRaw.fst.pair (hr.pair (PolyRaw.listMap hi (PolyRaw.range hv Q ?_)))
  intro t
  have := PolyRaw.length_le_encode_list t.1.1
  apply le_trans (show _ ≤ target t.1.1.length by omega)
  apply he
  simp only [PolyRaw.encode_prod, List.length_append, length_delimit]
  omega

private def checked (d : Input) : AchromaticNumberInstance :=
  if decide (d.2.2.flatten.length = d.1.length * d.2.1.length) then emit d else (0, [], 0)

private theorem polyChecked : PolyRaw checked := by
  have hl : PolyRaw (fun d : Input => d.2.2.flatten.length) :=
    (PolyRaw.snd_snd.comp PolyRaw.flatten).comp PolyRaw.length
  have hr : PolyRaw (fun d : Input => d.1.length * d.2.1.length) :=
    (PolyRaw.fst.comp PolyRaw.length).natMul (PolyRaw.snd_fst.comp PolyRaw.length)
  exact PolyRaw.ite ((hl.pair hr).comp PolyRaw.natEq) polyEmit (PolyRaw.const (0, [], 0))

private theorem checked_iff (a : Match) (hy : a.2.1.length = a.1.length)
    (hz : a.2.2.length = a.1.length)
    (hv : ∀ v ∈ a.1 ++ a.2.1 ++ a.2.2, v ≤ limit a.1.length) :
    NumericalMatchingWithTargetSumsFeasible a ↔
      achromaticNumberIntervalGraphsDec (bitEncode (checked (expand a))) = true := by
  let p := a.1.length
  let B := target p
  have hi : ∀ v ∈ items a, v ≤ B := by
    simp only [items, List.forall_mem_append, List.forall_mem_map]
    simp only [List.forall_mem_append] at hv
    unfold B target p
    refine ⟨⟨⟨fun v h => ?_, fun v h => ?_⟩, fun v _ => ?_⟩, fun _ _ => Nat.zero_le _⟩
    · have := hv.1.1 v h; omega
    · have := hv.1.2 v h; omega
    · omega
  have hmap : (expand a).2.2.map List.length = items a := by
    simp only [expand, List.map_map, Function.comp_def, List.length_range]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro v h
    have := hi v h
    change v - (v - B) = v
    omega
  have hl : (items a).length = 4 * p := by simp [items, hy, hz, p]; omega
  have hf : (expand a).2.1.length = B := List.length_range
  rw [pack_iff a hy hz hv, checked, List.length_flatten, hmap, hf]
  change ExactFourBin p B (items a) ↔ achromaticNumberIntervalGraphsDec
    (bitEncode (if decide ((items a).sum = p * B) then emit (expand a) else (0, [], 0))) = true
  by_cases hs : (items a).sum = p * B
  · rw [ite_eq_left (decide_eq_true hs), emit, hf, hmap]
    simp only [achromaticNumberIntervalGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨fun h => ⟨wellFormed hl hs, of_packing hl hs h⟩, fun h => ?_⟩
    rcases Nat.eq_zero_or_pos p with h₀ | hp
    · have hn : (items a).length = 0 := by omega
      have empty (i : Fin p) : False := by have := i.isLt; omega
      exact ⟨fun i => False.elim (by have := i.isLt; omega),
        fun k => (empty k).elim, fun k => (empty k).elim⟩
    exact to_packing hp hl hs h.2
  · rw [ite_eq_right (by simp [hs])]
    simp only [achromaticNumberIntervalGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨fun h => False.elim (hs ?_), fun h => False.elim (Nat.lt_irrefl _ h.1.2.2)⟩
    obtain ⟨b, -, hb⟩ := h
    have he := sum_fiberwise univ b (items a).get
    simp only [hb, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      ← List.sum_ofFn, List.ofFn_get] at he
    exact he.symm

/-- **SAT reduces to ACHROMATIC NUMBER OF INTERVAL GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT5]; Bodlaender (1989). -/
public theorem satDec_polyManyOneRed_achromaticNumberIntervalGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec achromaticNumberIntervalGraphsDec := by
  obtain ⟨f, hf, h⟩ := satToBoundedMatching
  refine ⟨_, (hf.comp (polyExpand.comp polyChecked).isPolyTime).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  obtain ⟨hy, hz, hv, he⟩ := h x
  exact Bool.eq_iff_iff.mpr (he.trans (checked_iff (f x) hy hz hv))

end MetaMathlibExt.Complexity.NPComplete.AchromaticNumberIntervalGraphs
