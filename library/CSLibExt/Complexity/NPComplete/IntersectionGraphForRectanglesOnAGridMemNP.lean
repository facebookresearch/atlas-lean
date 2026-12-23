/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IntersectionGraphForRectanglesOnAGridDefs
import CSLibExt.Complexity.NPComplete.IntersectionGraphForSegmentsOnAGridDefs
import CSLibExt.Complexity.NPComplete.MinimumKConnectedSubgraphFixedKMemNP
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Nat

/-!
# INTERSECTION GRAPH FOR RECTANGLES ON A GRID belongs to NP

The certificate lists labelled rectangles for the edge endpoints and pairwise disjoint
rectangular cells reserved for isolated vertices. It includes the number of labelled rows
and the number of grid points in each reserved cell. All numbers are binary.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntersectionGraphForRectanglesOnAGrid

open IntersectionGraphForSegmentsOnAGrid
  (IntersectionGraphForSegmentsOnAGridInstance Graph WellFormed)
open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MaximumWeightConnectedSubgraph (size_decodeNat_le length_encode_list_le)

private abbrev Inst := IntersectionGraphForSegmentsOnAGridInstance
private abbrev Pt := ℕ × ℕ
private abbrev Rect := Pt × Pt
private abbrev Row := ℕ × Rect
private abbrev Cert := List Row × List Rect × List ℕ × ℕ

private def Hit (r s : Rect) : Prop :=
  r.1.1 ≤ s.2.1 ∧ s.1.1 ≤ r.2.1 ∧ r.1.2 ≤ s.2.2 ∧ s.1.2 ≤ r.2.2

private def points (r : Rect) : Finset Pt :=
  Finset.Icc r.1.1 r.2.1 ×ˢ Finset.Icc r.1.2 r.2.2

private def area (r : Rect) := (r.2.1 + 1 - r.1.1) * (r.2.2 + 1 - r.1.2)

private def pool (C : List Rect) := C.toFinset.biUnion points

private def Adj (E : List Pt) (u v : ℕ) := (u, v) ∈ E ∨ (v, u) ∈ E

private def Table (i : Inst) (R : List Row) : Prop :=
  (R.map Prod.fst).Nodup ∧
  (∀ r ∈ R, r.1 < i.1 ∧ RectOnGrid i.2.2.1 i.2.2.2 r.2) ∧
  (∀ e ∈ i.2.1, e.1 ∈ R.map Prod.fst ∧ e.2 ∈ R.map Prod.fst) ∧
  ∀ r ∈ R, ∀ s ∈ R, r.1 ≠ s.1 → r.2 ≠ s.2 ∧ (Adj i.2.1 r.1 s.1 ↔ Hit r.2 s.2)

private def Clear (i : Inst) (R : List Row) (c : Rect) : Prop :=
  RectOnGrid i.2.2.1 i.2.2.2 c ∧ ∀ r ∈ R, ¬ Hit c r.2

private def Accept (i : Inst) (w : Cert) : Prop :=
  WellFormed i ∧ Table i w.1 ∧ (∀ c ∈ w.2.1, Clear i w.1 c) ∧
  w.2.1.Pairwise (fun c d => ¬ Hit c d) ∧ w.2.2.1 = w.2.1.map area ∧
  w.1.length = w.2.2.2 ∧ i.1 ≤ w.2.2.2 + w.2.2.1.sum

private theorem hit_symm {r s : Rect} (h : Hit r s) : Hit s r :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

private theorem hit_self {r : Rect} {m n : ℕ} (h : RectOnGrid m n r) : Hit r r :=
  ⟨h.2.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.1⟩

private theorem hit_iff {r s : Rect} {m n : ℕ} (hr : RectOnGrid m n r) (hs : RectOnGrid m n s) :
    Hit r s ↔ (rectPoints r ∩ rectPoints s).Nonempty := by
  obtain ⟨-, a, -, -, b, -⟩ := hr
  obtain ⟨-, c, -, -, d, -⟩ := hs
  constructor
  · rintro ⟨e, f, g, h⟩
    refine ⟨((max r.1.1 s.1.1 : ℕ), (max r.1.2 s.1.2 : ℕ)), ?_⟩
    simp only [Set.mem_inter_iff, rectPoints, Set.mem_Icc, Prod.mk_le_mk]
    norm_cast
    omega
  · rintro ⟨p, ⟨l, u⟩, ⟨l', u'⟩⟩
    exact ⟨Nat.cast_le.mp (l.1.trans u'.1), Nat.cast_le.mp (l'.1.trans u.1),
      Nat.cast_le.mp (l.2.trans u'.2), Nat.cast_le.mp (l'.2.trans u.2)⟩

private theorem mem_points {p : Pt} {c : Rect} : p ∈ points c ↔ Hit (p, p) c := by
  simp only [points, Finset.mem_product, Finset.mem_Icc, Hit]
  tauto

private theorem common {p : Pt} {c d : Rect} (h : p ∈ points c) (k : p ∈ points d) : Hit c d := by
  simp only [points, Finset.mem_product, Finset.mem_Icc] at h k
  unfold Hit
  omega

private theorem card_pool {C : List Rect} (hd : C.Pairwise (fun c d => ¬ Hit c d)) :
    (pool C).card = (C.map area).sum := by
  induction C with
  | nil => simp [pool]
  | cons c cs ih =>
    obtain ⟨h, hd⟩ := List.pairwise_cons.mp hd
    have disj : Disjoint (points c) (pool cs) := by
      apply Finset.disjoint_left.mpr
      intro p hp hk
      obtain ⟨d, hd', hp'⟩ := Finset.mem_biUnion.mp hk
      exact h d (List.mem_toFinset.mp hd') (common hp hp')
    have e : pool (c :: cs) = points c ∪ pool cs := by simp [pool]
    rw [e, Finset.card_union_of_disjoint disj, ih hd]
    simp [points, Nat.card_Icc, area]

/-! ### Coordinate compression -/

-- A cut starts a new interval. The extra endpoint terminates the last one.
private def lastCoord (S : Finset ℕ) (M a : ℕ) : ℕ :=
  (insert (M + 1) (S.filter (a < ·))).min' (Finset.insert_nonempty ..) - 1

private theorem last_lt {S : Finset ℕ} {M a t : ℕ} (ht : t ∈ S) (h : a < t) :
    lastCoord S M a < t := by
  have hm := Finset.min'_le (insert (M + 1) (S.filter (a < ·))) t
    (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ht, h⟩))
  unfold lastCoord
  omega

private theorem interval {S : Finset ℕ} {M x : ℕ} (hs : 1 ∈ S) (hl : 1 ≤ x) (hu : x ≤ M) :
    ∃ a ∈ S, 1 ≤ a ∧ a ≤ x ∧ x ≤ lastCoord S M a ∧ lastCoord S M a ≤ M := by
  let A := S.filter (· ≤ x)
  have h1 : 1 ∈ A := Finset.mem_filter.mpr ⟨hs, hl⟩
  let a := A.max' ⟨1, h1⟩
  obtain ⟨ha, hax⟩ := Finset.mem_filter.mp (A.max'_mem ⟨1, h1⟩)
  refine ⟨a, ha, A.le_max' 1 h1, hax, ?_⟩
  let B := insert (M + 1) (S.filter (a < ·))
  have hb : M + 1 ∈ B := Finset.mem_insert_self ..
  let b := B.min' ⟨_, hb⟩
  have hm : b ≤ M + 1 := B.min'_le _ hb
  have hx : x < b := by
    rcases Finset.mem_insert.mp (B.min'_mem ⟨_, hb⟩) with h | h
    · change b = M + 1 at h
      omega
    · obtain ⟨hs', hlt⟩ := Finset.mem_filter.mp h
      exact lt_of_not_ge fun h => hlt.not_ge (A.le_max' b (Finset.mem_filter.mpr ⟨hs', h⟩))
  change x ≤ b - 1 ∧ b - 1 ≤ M
  omega

private def cuts (R : List Row) (f : Pt → ℕ) : Finset ℕ :=
  insert 1 ((R.map (fun r => f r.2.1) ++ R.map (fun r => f r.2.2 + 1)).toFinset)

private theorem cuts_card (R : List Row) (f : Pt → ℕ) : (cuts R f).card ≤ 2 * R.length + 1 := by
  unfold cuts
  refine (Finset.card_insert_le ..).trans (Nat.add_le_add_right ?_ 1)
  apply (List.toFinset_card_le _).trans
  simp [two_mul]

private theorem inside {R : List Row} {f : Pt → ℕ} {a x M : ℕ} {r : Row} (hr : r ∈ R)
    (hl : a ≤ x) (hu : x ≤ lastCoord (cuts R f) M a)
    (h : a ≤ f r.2.2) (k : f r.2.1 ≤ lastCoord (cuts R f) M a) :
    x ≤ f r.2.2 ∧ f r.2.1 ≤ x := by
  have h₁ : f r.2.1 ∈ cuts R f := Finset.mem_insert_of_mem (List.mem_toFinset.mpr
    (List.mem_append_left _ (List.mem_map_of_mem hr)))
  have h₂ : f r.2.2 + 1 ∈ cuts R f := Finset.mem_insert_of_mem (List.mem_toFinset.mpr
    (List.mem_append_right _ (List.mem_map_of_mem hr)))
  have := last_lt (M := M) (a := a) h₂ (by omega)
  have := le_of_not_gt fun e => (last_lt (M := M) h₁ e).not_ge k
  omega

private theorem compress (i : Inst) (R : List Row) :
    ∃ C : List Rect, C.length ≤ (2 * R.length + 1) ^ 2 ∧ (∀ c ∈ C, Clear i R c) ∧
      C.Pairwise (fun c d => ¬ Hit c d) ∧ ∀ p : Pt, Clear i R (p, p) → p ∈ pool C := by
  classical
  let X := cuts R Prod.fst
  let Y := cuts R Prod.snd
  let cell (p : Pt) : Rect := (p, lastCoord X i.2.2.1 p.1, lastCoord Y i.2.2.2 p.2)
  let S := ((X ×ˢ Y).image cell).filter (Clear i R)
  refine ⟨S.toList, ?_, fun c hc => (Finset.mem_filter.mp (Finset.mem_toList.mp hc)).2, ?_, ?_⟩
  · rw [Finset.length_toList, sq]
    refine (Finset.card_filter_le ..).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_product]
    exact Nat.mul_le_mul (cuts_card ..) (cuts_card ..)
  · refine S.nodup_toList.imp_of_mem fun {c d} hc hd hne h => ?_
    obtain ⟨hc, -⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hc)
    obtain ⟨hd, -⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hd)
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hq
    apply hne
    apply congrArg cell
    exact Prod.ext (le_antisymm (le_of_not_gt fun e => (last_lt hp₁ e).not_ge h.1)
      (le_of_not_gt fun e => (last_lt hq₁ e).not_ge h.2.1))
      (le_antisymm (le_of_not_gt fun e => (last_lt hp₂ e).not_ge h.2.2.1)
        (le_of_not_gt fun e => (last_lt hq₂ e).not_ge h.2.2.2))
  · rintro p ⟨⟨hx, -, hM, hy, -, hN⟩, hfree⟩
    obtain ⟨a, ha, ha', al, au, am⟩ := interval (S := X) (Finset.mem_insert_self ..) hx hM
    obtain ⟨b, hb, hb', bl, bu, bm⟩ := interval (S := Y) (Finset.mem_insert_self ..) hy hN
    refine Finset.mem_biUnion.mpr ⟨cell (a, b), ?_, mem_points.mpr ⟨au, al, bu, bl⟩⟩
    rw [Finset.toList_toFinset]
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩,
      ⟨ha', al.trans au, am, hb', bl.trans bu, bm⟩, fun r hr h => hfree r hr ?_⟩
    have e := inside hr al au h.1 h.2.1
    have d := inside hr bl bu h.2.2.1 h.2.2.2
    exact ⟨e.1, e.2, d⟩

/-! ### Extending a table and extracting a certificate -/

private theorem sound {i : Inst} {w : Cert} (hw : Accept i w) :
    WellFormed i ∧ IntersectionGraphForRectanglesOnAGridFeasible i := by
  classical
  obtain ⟨wf, ⟨nd, legal, cover, pairs⟩, clear, disj, areas, count, bound⟩ := hw
  let S := (w.1.map Prod.fst).toFinset
  let U := Finset.range i.1 \ S
  have card : U.card ≤ (pool w.2.1).card := by
    have sub : S ⊆ Finset.range i.1 := by
      intro v hv
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      exact Finset.mem_range.mpr (legal r hr).1
    rw [card_pool disj, Finset.card_sdiff_of_subset sub, Finset.card_range,
      List.toFinset_card_of_nodup nd, List.length_map]
    rw [areas, ← count] at bound
    omega
  obtain ⟨alloc⟩ : Nonempty (U ↪ ↥(pool w.2.1)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using card)
  let p (v : ℕ) := if h : v ∈ U then (alloc ⟨v, h⟩).val else (0, 0)
  have fresh (v : ℕ) (hv : v ∈ U) : Clear i w.1 (p v, p v) := by
    have hp : p v ∈ pool w.2.1 := by simpa only [p, dite_eq_left hv] using (alloc ⟨v, hv⟩).property
    obtain ⟨c, hc, hpc⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨⟨a, -, b, d, -, e⟩, hn⟩ := clear c (List.mem_toFinset.mp hc)
    simp only [points, Finset.mem_product, Finset.mem_Icc] at hpc
    refine ⟨⟨a.trans hpc.1.1, le_rfl, hpc.1.2.trans b, d.trans hpc.2.1, le_rfl,
      hpc.2.2.trans e⟩, fun r hr h => hn r hr ?_⟩
    exact ⟨hpc.1.1.trans h.1, h.2.1.trans hpc.1.2, hpc.2.1.trans h.2.2.1,
      h.2.2.2.trans hpc.2.2⟩
  have apart (u v : ℕ) (hu : u ∈ U) : ¬ Adj i.2.1 u v := by
    have hn := (Finset.mem_sdiff.mp hu).2
    rintro (h | h)
    · exact hn (List.mem_toFinset.mpr (cover _ h).1)
    · exact hn (List.mem_toFinset.mpr (cover _ h).2)
  have place (v : Fin i.1) : ∃ r, (v.val, r) ∈ w.1 ∨ (v.val ∈ U ∧ r = (p v, p v)) := by
    by_cases h : v.val ∈ S
    · obtain ⟨⟨u, r⟩, hr, e⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact ⟨r, .inl (by simpa only [← e] using hr)⟩
    · exact ⟨_, .inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr v.isLt, h⟩, rfl⟩⟩
  choose f hf using place
  have grid (v : Fin i.1) : RectOnGrid i.2.2.1 i.2.2.2 (f v) := by
    rcases hf v with h | ⟨h, e⟩
    · exact (legal _ h).2
    · rw [e]; exact (fresh _ h).1
  have spec (u v : Fin i.1) (hne : u ≠ v) :
      f u ≠ f v ∧ (Adj i.2.1 u v ↔ Hit (f u) (f v)) := by
    have ne := mt Fin.ext hne
    have neg (h : ¬ Adj i.2.1 u v) (k : ¬ Hit (f u) (f v)) :
        f u ≠ f v ∧ (Adj i.2.1 u v ↔ Hit (f u) (f v)) :=
      ⟨fun e => k (e ▸ hit_self (grid u)), iff_of_false h k⟩
    rcases hf u with hu | ⟨hu, eu⟩ <;> rcases hf v with hv | ⟨hv, ev⟩
    · exact pairs _ hu _ hv ne
    · refine neg (fun h => apart _ _ hv (Or.symm h)) fun h => ?_
      rw [ev] at h
      exact (fresh _ hv).2 _ hu (hit_symm h)
    · refine neg (apart _ _ hu) fun h => ?_
      rw [eu] at h
      exact (fresh _ hu).2 _ hv h
    · refine neg (apart _ _ hu) fun h => ?_
      rw [eu, ev] at h
      have he : p u = p v := Prod.ext (le_antisymm h.1 h.2.1) (le_antisymm h.2.2.1 h.2.2.2)
      simp only [p, dite_eq_left hu, dite_eq_left hv] at he
      exact ne (congrArg Subtype.val (alloc.injective (Subtype.ext he)))
  refine ⟨wf, f, fun u v he => by_contra fun h => (spec u v h).1 he, grid, fun u v h => ?_⟩
  rw [← hit_iff (grid u) (grid v), ← (spec u v h).2]
  exact and_iff_right h

private theorem certificate {i : Inst} (wf : WellFormed i)
    (hf : IntersectionGraphForRectanglesOnAGridFeasible i) :
    ∃ w : Cert, Accept i w ∧ w.1.length ≤ 2 * i.2.1.length ∧
      w.2.1.length ≤ (2 * w.1.length + 1) ^ 2 := by
  classical
  obtain ⟨f, inj, grid, adj⟩ := hf
  let F (u : ℕ) : Rect := if h : u < i.1 then f ⟨u, h⟩ else ((0, 0), (0, 0))
  have good (u : ℕ) (h : u < i.1) : RectOnGrid i.2.2.1 i.2.2.2 (F u) := by
    rw [show F u = f ⟨u, h⟩ from dite_eq_left h]
    exact grid _
  have spec (u v : ℕ) (hu : u < i.1) (hv : v < i.1) (hne : u ≠ v) :
      F u ≠ F v ∧ (Adj i.2.1 u v ↔ Hit (F u) (F v)) := by
    have ne : (⟨u, hu⟩ : Fin i.1) ≠ ⟨v, hv⟩ := fun e => hne (congrArg Fin.val e)
    rw [hit_iff (good _ hu) (good _ hv)]
    simp only [F, dite_eq_left hu, dite_eq_left hv, ← adj _ _ ne]
    exact ⟨fun h => ne (inj h), (and_iff_right ne).symm⟩
  let S := (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd).toFinset
  let U := Finset.range i.1 \ S
  let R := S.toList.map fun v => (v, F v)
  have labels : R.map Prod.fst = S.toList := by simp [R, List.map_map, Function.comp_def]
  have sub : S ⊆ Finset.range i.1 := by
    intro v hv
    rcases List.mem_append.mp (List.mem_toFinset.mp hv) with h | h <;>
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    · exact Finset.mem_range.mpr (wf.1.2 e he).1
    · exact Finset.mem_range.mpr (wf.1.2 e he).2.1
  have ends (e : Pt) (he : e ∈ i.2.1) : e.1 ∈ S ∧ e.2 ∈ S := by
    simp only [S, List.mem_toFinset, List.mem_append]
    exact ⟨.inl (List.mem_map_of_mem he), .inr (List.mem_map_of_mem he)⟩
  have row {r : Row} (h : r ∈ R) : r.1 ∈ S ∧ r.2 = F r.1 := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    exact ⟨Finset.mem_toList.mp hv, rfl⟩
  have table : Table i R := by
    refine ⟨labels.symm ▸ S.nodup_toList, fun r hr => ?_, fun e he => ?_, fun r hr s hs h => ?_⟩
    · have hv := Finset.mem_range.mp (sub (row hr).1)
      rw [(row hr).2]; exact ⟨hv, good _ hv⟩
    · simpa only [labels, Finset.mem_toList] using ends e he
    · rw [(row hr).2, (row hs).2]
      exact spec _ _ (Finset.mem_range.mp (sub (row hr).1)) (Finset.mem_range.mp (sub (row hs).1)) h
  obtain ⟨C, len, clear, disj, contain⟩ := compress i R
  have iso (u : ℕ) (hu : u ∈ U) (v : ℕ) (hv : v < i.1) (hne : u ≠ v) : ¬ Hit (F u) (F v) := by
    obtain ⟨h, hn⟩ := Finset.mem_sdiff.mp hu
    intro e
    rcases (spec u v (Finset.mem_range.mp h) hv hne).2.mpr e with a | a
    · exact hn (ends _ a).1
    · exact hn (ends _ a).2
  have capacity : U.card ≤ (pool C).card := by
    refine Finset.card_le_card_of_injOn (fun u => (F u).1) ?_ ?_
    · intro u hu
      have h := good u (Finset.mem_range.mp (Finset.mem_sdiff.mp hu).1)
      obtain ⟨a, b, c, d, e, g⟩ := h
      refine contain _ ⟨⟨a, le_rfl, b.trans c, d, le_rfl, e.trans g⟩, fun r hr k => ?_⟩
      obtain ⟨hv, eq⟩ := row hr
      apply iso u hu r.1 (Finset.mem_range.mp (sub hv))
        (fun he => (Finset.mem_sdiff.mp hu).2 (he.symm ▸ hv))
      rw [← eq]
      exact ⟨k.1, k.2.1.trans b, k.2.2.1, k.2.2.2.trans e⟩
    · intro u hu v hv he
      have gu := good u (Finset.mem_range.mp (Finset.mem_sdiff.mp hu).1)
      have gv := good v (Finset.mem_range.mp (Finset.mem_sdiff.mp hv).1)
      by_contra ne
      apply iso u hu v (Finset.mem_range.mp (Finset.mem_sdiff.mp hv).1) ne
      change (F u).1 = (F v).1 at he
      exact ⟨he.symm ▸ gv.2.1, he ▸ gu.2.1, he.symm ▸ gv.2.2.2.2.1, he ▸ gu.2.2.2.2.1⟩
  have sizeR : R.length = S.card := by simp [R]
  refine ⟨(R, C, C.map area, R.length), ⟨wf, table, clear, disj, rfl, rfl, ?_⟩, ?_, len⟩
  · rw [card_pool disj, Finset.card_sdiff_of_subset sub, Finset.card_range] at capacity
    change i.1 ≤ R.length + (C.map area).sum
    omega
  · change R.length ≤ _
    rw [sizeR]
    exact (List.toFinset_card_le _).trans (by simp [two_mul])

/-! ### Certificate length -/

open MinimumKConnectedSubgraphFixedK (Bits fieldId fieldConst rawPair)
open MinimumKConnectedSubgraphFixedK renaming Field → Reads, Test → Checks

private theorem short {x : Bits} {i : Inst} (hx : bitDecode x = some i) {w : Cert}
    (hw : Accept i w) (hr : w.1.length ≤ 2 * i.2.1.length)
    (hc : w.2.1.length ≤ (2 * w.1.length + 1) ^ 2) :
    (bitEncode w).length ≤ 2000 * (x.length + 1) ^ 3 := by
  let L := x.length + 1
  obtain ⟨hn, hx'⟩ := decode_pair_fields hx
  obtain ⟨he, hd⟩ := decode_pair_fields hx'
  obtain ⟨hM, hN⟩ := decode_pair_fields hd
  have h₁ := length_frames x
  have h₂ := length_frames (afterFrame x)
  have h₃ := length_frames (afterFrame (afterFrame x))
  have bound {n : ℕ} {b : Bits} (h : bitDecode b = some n) (hb : b.length ≤ x.length) :
      n.size ≤ L := by
    rw [← Option.some.inj h]
    exact (size_decodeNat_le _).trans (Nat.succ_le_succ hb)
  have bn := bound hn (by omega)
  have bm := bound hM (by omega)
  have by' := bound hN (by omega)
  have bR := hr.trans (Nat.mul_le_mul_left 2 ((decoded_list_length_le he).trans
    (show (firstFrame (afterFrame x)).length ≤ x.length by omega)))
  have bC := hc.trans (Nat.pow_le_pow_left (show 2 * w.1.length + 1 ≤ 4 * x.length + 1 by omega) 2)
  have rect {r : Rect} (h : RectOnGrid i.2.2.1 i.2.2.2 r) : (bitEncode r).length ≤ 9 * L + 4 := by
    obtain ⟨-, a, b, -, c, d⟩ := h
    have := (Nat.size_le_size (a.trans b)).trans bm
    have := (Nat.size_le_size b).trans bm
    have := (Nat.size_le_size (c.trans d)).trans by'
    have := (Nat.size_le_size d).trans by'
    change (delimit (bitEncode r.1) ++ bitEncode r.2).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  obtain ⟨-, table, clear, -, areas, count, -⟩ := hw
  have rows := length_encode_list_le (11 * L + 5) w.1 fun r h => by
    obtain ⟨hl, hg⟩ := table.2.1 r h
    have := (Nat.size_le_size hl.le).trans bn
    have := rect hg
    change (delimit (bitEncode r.1) ++ bitEncode r.2).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have cells := length_encode_list_le (9 * L + 4) w.2.1 fun c h => rect (clear c h).1
  have sizes := length_encode_list_le (L + L) w.2.2.1 fun a h => by
    rw [areas] at h
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp h
    obtain ⟨p, -, q, r, -, s⟩ := (clear c hc').1
    rw [BinaryNatEncoding.length_bitEncode, Nat.size_le, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (lt_of_le_of_lt (by omega : c.2.1 + 1 - c.1.1 ≤ i.2.2.1)
      (Nat.size_le.mp bm)) (lt_of_le_of_lt (by omega : c.2.2 + 1 - c.1.2 ≤ i.2.2.2)
      (Nat.size_le.mp by'))
  rw [areas, List.length_map, ← areas] at sizes
  have num : w.2.2.2.size ≤ 2 * x.length := by
    rw [← count]
    exact Nat.size_le.mpr (lt_of_le_of_lt bR (Nat.lt_pow_self (by decide)))
  have := rows.trans (Nat.mul_le_mul_right _ bR)
  have := cells.trans (Nat.mul_le_mul_right _ bC)
  have := sizes.trans (Nat.mul_le_mul_right _ bC)
  change (delimit (bitEncode w.1) ++ (delimit (bitEncode w.2.1) ++
    (delimit (bitEncode w.2.2.1) ++ bitEncode w.2.2.2))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  dsimp only [L] at *
  nlinarith [Nat.zero_le (x.length ^ 3)]

/-! ### Polynomial-time checks on decoded fields -/

open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw polyConst)

section

variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]

-- Compare fields at every ordered pair of valid indices, not just unequal payloads:
-- a repeated row must be seen twice even if it has exactly the same bit encoding.
private theorem checkPairs {l : A → List B} {P : B → B → Prop} (hl : Reads l)
    (hp : Checks fun q : B × B => P q.1 q.2) : Checks fun a => (l a).Pairwise P := by
  obtain ⟨f, hf, h⟩ := hl
  obtain ⟨p, ht, e⟩ := hp
  let indices (s : Bits) := (((List.range s.length).map encodeNat).map delimit).flatten
  have idx {F : Bits → Bits} (hF : IsPolyTime F) : IsPolyTime fun s => indices (F s) := by
    have H := polyTabulate hF (polyConst []) (f := fun u _ => delimit (encodeNat u.length))
      (polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength)
    simpa only [indices, List.flatMap_def, List.map_map, List.length_replicate,
      Function.comp_def] using H
  let pair (k j : Bits) :=
    let s := firstFrame k
    let i := afterFrame k
    !(frameLt j s && decide (decodeNat i < decodeNat j)) ||
      p (delimit (frameAt i s) ++ frameAt j s)
  let row (s i : Bits) := allF pair (delimit s ++ i) (indices s)
  have F := polyFirstFrame
  have G := polyAfterFrame
  have a := F.comp F
  have b := F.comp G
  have pp : IsPolyTime fun z => pair (firstFrame z) (afterFrame z) :=
    combine Bool.or (polyNotB (combine Bool.and (polyFrameLt G a) (polyNatLt b G)))
      ((polyPack (polyFrameAt b a) (polyFrameAt G a)).comp ht)
  have pr : IsPolyTime fun z => row (firstFrame z) (afterFrame z) :=
    polyAllF pp (polyPack F G) (idx F)
  refine ⟨_, polyAllF pr hf (idx hf), fun s x hx => ?_⟩
  have dec := h s x hx
  have size := decoded_list_length_le dec
  simp only [allF, indices, undelimitBlocks_flatten_delimit, List.all_map, List.all_eq_true,
    Function.comp_apply, List.mem_range, row, pair, firstFrame_delimit, afterFrame_delimit,
    Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true,
    frameLt_decode dec, decide_eq_true_eq, decode_encodeNat, List.pairwise_iff_getElem]
  have atIndex (j : ℕ) (hj : j < (l x).length) :
      bitDecode (frameAt (encodeNat j) (f s)) = some (l x)[j] := by
    simpa using frameAt_decode dec (j := encodeNat j) (by simpa)
  constructor
  · intro ok i j hi hj lt
    exact (e _ _ (rawPair (atIndex i hi) (atIndex j hj))).mp
      ((ok i (hi.trans_le size) j (hj.trans_le size)).resolve_left (not_not.mpr ⟨hj, lt⟩))
  · intro ok i _ j _
    apply or_iff_not_imp_left.mpr
    intro valid
    obtain ⟨hj, lt⟩ := not_not.mp valid
    exact (e _ _ (rawPair (atIndex i (lt.trans hj)) (atIndex j hj))).mpr
      (ok i j (lt.trans hj) hj lt)

private theorem checkVia {P : B → Prop} {Q : A → Prop} {f : A → B}
    (hp : Checks P) (hf : Reads f) (h : ∀ a, P (f a) ↔ Q a) : Checks Q := by
  obtain ⟨u, hu, du⟩ := hf
  obtain ⟨v, hv, dv⟩ := hp
  exact ⟨_, hu.comp hv, fun s a ha => (dv _ _ (du s a ha)).trans (h a)⟩

private theorem readSum {l : A → List ℕ} (hl : Reads l) : Reads fun a => (l a).sum := by
  obtain ⟨r, p, h⟩ := hl
  refine ⟨_, (p.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame,
    fun s a ha => ?_⟩
  simp only [Function.comp_apply, Partition.reduceToSubsetSum, h s a ha,
    Cslib.Complexity.Karp.encodeSS, firstFrame_delimit]
  exact bitDecode_bitEncode _

private theorem readArithmetic (op : ℕ → ℕ → ℕ)
    (poly : ∀ {u v : Bits → Bits}, IsPolyTime u → IsPolyTime v →
      IsPolyTime fun s => encodeNat (op (decodeNat (u s)) (decodeNat (v s))))
    {f g : A → ℕ} (hf : Reads f) (hg : Reads g) : Reads fun a => op (f a) (g a) := by
  obtain ⟨_, p, h⟩ := hf
  obtain ⟨_, q, k⟩ := hg
  refine ⟨_, poly p q, fun s a ha => ?_⟩
  rw [Option.some.inj (h s a ha), Option.some.inj (k s a ha)]
  exact bitDecode_bitEncode _

private theorem checkGrid {m n : A → ℕ} {r : A → Rect} (hm : Reads m) (hn : Reads n)
    (hr : Reads r) : Checks fun a => RectOnGrid (m a) (n a) (r a) :=
  ((fieldConst 1).le hr.fst.fst).and ((hr.fst.fst.le hr.snd.fst).and ((hr.snd.fst.le hm).and
    (((fieldConst 1).le hr.fst.snd).and ((hr.fst.snd.le hr.snd.snd).and (hr.snd.snd.le hn)))))

private theorem checkHit {r s : A → Rect} (hr : Reads r) (hs : Reads s) :
    Checks fun a => Hit (r a) (s a) :=
  (hr.fst.fst.le hs.snd.fst).and ((hs.fst.fst.le hr.snd.fst).and
    ((hr.fst.snd.le hs.snd.snd).and (hs.fst.snd.le hr.snd.snd)))

private theorem checkPoint {r s : A → Pt} (hr : Reads r) (hs : Reads s) :
    Checks fun a => r a = s a :=
  checkVia ((hr.fst.eq hs.fst).and (hr.snd.eq hs.snd)) fieldId fun _ => Prod.ext_iff.symm

end

private theorem checkWF : Checks WellFormed := by
  have i := fieldId (A := Inst)
  have e := fieldId (A := Inst × Pt)
  have f := fieldId (A := Pt × Pt)
  have nd := checkPairs (P := fun a b => a ≠ b) i.snd.fst (checkPoint f.fst f.snd).not
  have valid := i.snd.fst.all ((e.snd.fst.lt e.fst.fst).and ((e.snd.snd.lt e.fst.fst).and
    ((e.snd.fst.eq e.snd.snd).not.and (e.snd.snd.edge e.snd.fst e.fst.snd.fst).not)))
  exact (nd.and valid).and (((fieldConst 0).lt i.snd.snd.fst).and
    ((fieldConst 0).lt i.snd.snd.snd))

private theorem checkTable : Checks fun z : Inst × List Row => Table z.1 z.2 := by
  let T := Inst × List Row
  have t := fieldId (A := T)
  have d := fieldId (A := Row × Row)
  have nd := checkPairs (P := fun a b => a.1 ≠ b.1) t.snd (d.fst.fst.eq d.snd.fst).not
  have a := fieldId (A := T × Row)
  have b := fieldId (A := (T × Row) × Row)
  have r := b.fst.snd
  have s := b.snd
  have grid := t.snd.all ((a.snd.fst.lt a.fst.fst.fst).and
    (checkGrid a.fst.fst.snd.snd.fst a.fst.fst.snd.snd.snd a.snd.snd))
  have e := fieldId (A := T × Pt)
  have v := fieldId (A := (T × Pt) × Row)
  have cover := t.fst.snd.fst.all ((e.fst.snd.any (v.snd.fst.eq v.fst.snd.fst)).and
    (e.fst.snd.any (v.snd.fst.eq v.fst.snd.snd)))
  have diff := ((checkPoint r.snd.fst s.snd.fst).and (checkPoint r.snd.snd s.snd.snd)).not
  have edge := (r.fst.edge s.fst b.fst.fst.fst.snd.fst).or
    (s.fst.edge r.fst b.fst.fst.fst.snd.fst)
  have meet := checkHit r.snd s.snd
  have iffHit := ((edge.not.or meet).and (meet.not.or edge))
  have pairs := t.snd.all (a.fst.snd.all ((r.fst.eq s.fst).or (diff.and iffHit)))
  refine checkVia (nd.and (grid.and (cover.and pairs))) t fun z => ?_
  simp only [Table, List.Nodup, List.pairwise_map, List.mem_map, Adj, ne_eq,
    not_and_or, Prod.ext_iff, iff_iff_implies_and_implies, imp_iff_not_or, not_not]

-- Expand the product so a verifier needs only binary addition and multiplication.
private def AreaEq (r : Rect) (a : ℕ) : Prop :=
  a + r.1.1 * (r.2.2 + 1) + r.1.2 * (r.2.1 + 1) =
    (r.2.1 + 1) * (r.2.2 + 1) + r.1.1 * r.1.2

private theorem area_iff {r : Rect} {m n : ℕ} (h : RectOnGrid m n r) (a : ℕ) :
    AreaEq r a ↔ a = area r := by
  obtain ⟨-, hx, -, -, hy, -⟩ := h
  have h₁ := Nat.sub_add_cancel (hx.trans (Nat.le_succ _))
  have h₂ := Nat.sub_add_cancel (hy.trans (Nat.le_succ _))
  have e : AreaEq r (area r) := by
    unfold AreaEq area
    nlinarith [congrArg₂ Nat.mul h₁ h₂, congrArg (r.1.2 * ·) h₁, congrArg (r.1.1 * ·) h₂]
  refine ⟨fun ha => ?_, fun ha => ha ▸ e⟩
  exact Nat.add_right_cancel (Nat.add_right_cancel (ha.trans e.symm))

private theorem checkAreas : Checks fun z : Inst × Cert =>
    (∀ c ∈ z.2.2.1, Clear z.1 z.2.1 c) ∧ z.2.2.2.1 = z.2.2.1.map area := by
  let T := Inst × Cert
  have t := fieldId (A := T)
  have c := fieldId (A := T × Rect)
  have r := fieldId (A := (T × Rect) × Row)
  have clear := t.snd.snd.fst.all ((checkGrid c.fst.fst.snd.snd.fst c.fst.fst.snd.snd.snd
    c.snd).and (c.fst.snd.fst.all (checkHit r.fst.snd r.snd.snd).not))
  have z := fieldId (A := Rect × ℕ)
  have x := z.fst.fst.fst
  have y := z.fst.fst.snd
  have add := @readArithmetic (Rect × ℕ) _ (· + ·) polyEncodeAdd
  have mul := @readArithmetic (Rect × ℕ) _ (· * ·) polyEncodeMul
  have u := add z.fst.snd.fst (fieldConst 1)
  have v := add z.fst.snd.snd (fieldConst 1)
  have eq : Checks fun q : Rect × ℕ => AreaEq q.1 q.2 :=
    (add (add z.snd (mul x v)) (mul y u)).eq (add (mul u v) (mul x y))
  have aligned : Checks fun q : T => List.Forall₂ AreaEq q.2.2.1 q.2.2.2.1 := by
    classical
    obtain ⟨p, hp, spec⟩ := eq
    obtain ⟨_, hl, dl⟩ := t.snd.snd.fst
    obtain ⟨_, hn, dn⟩ := t.snd.snd.snd.fst
    refine ⟨_, polyAll2 (P := fun _ b n => p (delimit b ++ n))
      ((polyPack (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)).comp hp)
      (polyConst []) hl hn, fun s a ha => ?_⟩
    have test (b n : Bits) (r : Rect) (k : ℕ) (hb : bitDecode b = some r)
        (hk : bitDecode n = some k) : p (delimit b ++ n) = decide (AreaEq r k) := by
      rw [Bool.eq_iff_iff, spec _ _ (rawPair hb hk), decide_eq_true_eq]
    rw [all2_decode (Q := fun r k => decide (AreaEq r k)) (dl s a ha) (dn s a ha) test]
    simp [List.forall₂_iff_zip, Prod.forall]
  refine checkVia (clear.and aligned) t fun q => ?_
  refine and_congr_right fun h => ?_
  change ∀ c ∈ q.2.2.1, Clear q.1 q.2.1 c at h
  generalize q.2.2.2.1 = as
  generalize q.2.2.1 = cs at h ⊢
  induction cs generalizing as with
  | nil => cases as <;> simp
  | cons c cs ih =>
    cases as with
    | nil => simp
    | cons a as =>
      simp only [List.forall₂_cons, List.map_cons, List.cons.injEq,
        area_iff (h _ List.mem_cons_self).1, ih as (fun d hd => h d (by simp [hd]))]

private theorem checkAccept : Checks fun z : Inst × Cert => Accept z.1 z.2 := by
  let T := Inst × Cert
  have t := fieldId (A := T)
  have wf : Checks fun z : T => WellFormed z.1 := checkVia checkWF t.fst fun _ => Iff.rfl
  have tab : Checks fun z : T => Table z.1 z.2.1 :=
    checkVia checkTable (t.fst.pair t.snd.fst) fun _ => Iff.rfl
  have d := fieldId (A := Rect × Rect)
  have disj := checkPairs (P := fun c d => ¬ Hit c d) t.snd.snd.fst (checkHit d.fst d.snd).not
  have count := t.snd.fst.count t.snd.snd.snd.snd
  have cap := t.fst.fst.le (readArithmetic (· + ·) polyEncodeAdd t.snd.snd.snd.snd
    (readSum t.snd.snd.snd.fst))
  refine checkVia (wf.and (tab.and (checkAreas.and (disj.and (count.and cap))))) t fun z => ?_
  unfold Accept
  tauto

private instance instDecidableHit (c d : Rect) : Decidable (Hit c d) := by
  unfold Hit
  infer_instance

private instance instDecidableAccept (i : Inst) (w : Cert) : Decidable (Accept i w) := by
  unfold Accept WellFormed Table Clear RectOnGrid Adj
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals infer_instance

private def verify (q : Bits × Bits) : Bool :=
  match bitDecode (α := Inst) q.1, bitDecode (α := Cert) q.2 with
  | some i, some w => decide (Accept i w)
  | _, _ => false

private theorem polyVerify : IsPolyTime verify := by
  obtain ⟨test, ht, spec⟩ := checkAccept
  have p := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have box := polyDecodable_prod p p
  have input : PolyDecodable Inst := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list p) p)
  have cert : PolyDecodable Cert := polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat box))
    (polyDecodable_prod (polyDecodable_list box)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat))
  have unpack : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp unpack
  have y := polyAfterFrame.comp unpack
  apply polyFromRaw (combine Bool.and (input _ x)
    (combine Bool.and (cert _ y) ((polyPack x y).comp ht)))
  rintro ⟨s, t⟩
  rw [Bool.eq_iff_iff, show bitEncode (s, t) = delimit (bitEncode s) ++ bitEncode t from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]
  cases hs : bitDecode (α := Inst) s with
  | none => simp
  | some i =>
    cases kt : bitDecode (α := Cert) t with
    | none => simp
    | some w => simp [spec _ _ (rawPair hs kt)]

/-- **INTERSECTION GRAPH FOR RECTANGLES ON A GRID belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem intersectionGraphForRectanglesOnAGrid_mem_NP :
    intersectionGraphForRectanglesOnAGridDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 2000 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [intersectionGraphForRectanglesOnAGridDec, hx, verify]
  | some i =>
    simp only [intersectionGraphForRectanglesOnAGridDec, hx, decide_eq_true_eq,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    constructor
    · rintro ⟨wf, hf⟩
      obtain ⟨w, hw, hr, hc⟩ := certificate wf hf
      exact ⟨bitEncode w, short hx hw hr hc, by simp [verify, hx, bitDecode_bitEncode, hw]⟩
    · rintro ⟨y, -, hy⟩
      cases h : bitDecode (α := Cert) y with
      | none => simp [verify, hx, h] at hy
      | some w => exact sound (w := w) (by simpa [verify, hx, h] using hy)

end MetaMathlibExt.Complexity.NPComplete.IntersectionGraphForRectanglesOnAGrid
