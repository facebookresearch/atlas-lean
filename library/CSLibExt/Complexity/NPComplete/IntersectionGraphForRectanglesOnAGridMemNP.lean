/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IntersectionGraphForRectanglesOnAGridDefs
import CSLibExt.Complexity.NPComplete.IntersectionGraphForSegmentsOnAGridDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Nat

/-!
# INTERSECTION GRAPH FOR RECTANGLES ON A GRID belongs to NP

The certificate lists labelled rectangles for the edge endpoints and pairwise disjoint
rectangular cells reserved for isolated vertices. All numbers are binary.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntersectionGraphForRectanglesOnAGrid

open IntersectionGraphForSegmentsOnAGrid
  (IntersectionGraphForSegmentsOnAGridInstance Graph WellFormed)
open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Inst := IntersectionGraphForSegmentsOnAGridInstance
private abbrev Pt := ℕ × ℕ
private abbrev Rect := Pt × Pt
private abbrev Row := ℕ × Rect
private abbrev Cert := List Row × List Rect

private abbrev Hit (r s : Rect) : Prop :=
  r.1.1 ≤ s.2.1 ∧ s.1.1 ≤ r.2.1 ∧ r.1.2 ≤ s.2.2 ∧ s.1.2 ≤ r.2.2

private def points (r : Rect) : Finset Pt :=
  Finset.Icc r.1.1 r.2.1 ×ˢ Finset.Icc r.1.2 r.2.2

private abbrev area (r : Rect) := (r.2.1 + 1 - r.1.1) * (r.2.2 + 1 - r.1.2)

private def pool (C : List Rect) := C.toFinset.biUnion points

private abbrev Adj (E : List Pt) (u v : ℕ) := (u, v) ∈ E ∨ (v, u) ∈ E

private def Table (i : Inst) (R : List Row) : Prop :=
  (R.map Prod.fst).Nodup ∧
  (∀ r ∈ R, r.1 < i.1 ∧ RectOnGrid i.2.2.1 i.2.2.2 r.2) ∧
  (∀ e ∈ i.2.1, e.1 ∈ R.map Prod.fst ∧ e.2 ∈ R.map Prod.fst) ∧
  ∀ r ∈ R, ∀ s ∈ R, r.1 ≠ s.1 → r.2 ≠ s.2 ∧ (Adj i.2.1 r.1 s.1 ↔ Hit r.2 s.2)

private def Clear (i : Inst) (R : List Row) (c : Rect) : Prop :=
  RectOnGrid i.2.2.1 i.2.2.2 c ∧ ∀ r ∈ R, ¬ Hit c r.2

private def Accept (i : Inst) (w : Cert) : Prop :=
  WellFormed i ∧ Table i w.1 ∧ (∀ c ∈ w.2, Clear i w.1 c) ∧
  w.2.Pairwise (fun c d => ¬ Hit c d) ∧ i.1 ≤ w.1.length + (w.2.map area).sum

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
  obtain ⟨wf, ⟨nd, legal, cover, pairs⟩, clear, disj, bound⟩ := hw
  let S := (w.1.map Prod.fst).toFinset
  let U := Finset.range i.1 \ S
  have card : U.card ≤ (pool w.2).card := by
    have sub : S ⊆ Finset.range i.1 := by
      intro v hv
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      exact Finset.mem_range.mpr (legal r hr).1
    rw [card_pool disj, Finset.card_sdiff_of_subset sub, Finset.card_range,
      List.toFinset_card_of_nodup nd, List.length_map]
    omega
  obtain ⟨alloc⟩ : Nonempty (U ↪ ↥(pool w.2)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using card)
  let p (v : ℕ) := if h : v ∈ U then (alloc ⟨v, h⟩).val else (0, 0)
  have fresh (v : ℕ) (hv : v ∈ U) : Clear i w.1 (p v, p v) := by
    have hp : p v ∈ pool w.2 := by simpa only [p, dite_eq_left hv] using (alloc ⟨v, hv⟩).property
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
      w.2.length ≤ (2 * w.1.length + 1) ^ 2 := by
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
  refine ⟨(R, C), ⟨wf, table, clear, disj, ?_⟩, ?_, len⟩
  · rw [card_pool disj, Finset.card_sdiff_of_subset sub, Finset.card_range] at capacity
    change i.1 ≤ R.length + (C.map area).sum
    omega
  · change R.length ≤ _
    rw [sizeR]
    exact (List.toFinset_card_le _).trans (by simp [two_mul])

/-! ### The verifier -/

private instance instDecidableAccept (i : Inst) (w : Cert) : Decidable (Accept i w) := by
  unfold Accept WellFormed Table Clear RectOnGrid
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals infer_instance

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_accept : PolyRaw fun z : Inst × Cert => decide (Accept z.1 z.2) := by
  have disj : PolyRaw fun z : Inst × Cert => decide (z.2.2.Pairwise fun c d => ¬ Hit c d) := by
    have h := PolyRaw.listPairwise (h := fun z : Inst × Cert => z.2.2)
      (R := fun _ c d => !decide (Hit c d)) (by fun_prop) (by fun_prop)
    simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using h
  simp only [Accept, WellFormed, Table, Clear, RectOnGrid, Adj, Bool.decide_and,
    List.decide_forall_mem, ← List.dedup_eq_self]
  simp only [Hit, imp_iff_not_or, ne_eq, decide_not, Bool.decide_or, Bool.decide_iff_dist,
    Bool.beq_eq_decide_eq, Bool.decide_and] at disj ⊢
  fun_prop

/-- **INTERSECTION GRAPH FOR RECTANGLES ON A GRID belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem intersectionGraphForRectanglesOnAGrid_mem_NP :
    intersectionGraphForRectanglesOnAGridDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cp) cp))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dp) dp))
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cp cp)))
      (polyCanonical_list (polyCanonical_prod cp cp)))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dp dp)))
      (polyDecodable_list (polyDecodable_prod dp dp)))
    (P := fun i => WellFormed i ∧ IntersectionGraphForRectanglesOnAGridFeasible i) (fun x => ?_)
    polyRaw_accept (fun _ _ h => sound (of_decide_eq_true h)) (Polynomial.C 37 * Polynomial.X ^ 3)
    fun i hi => ?_
  · unfold intersectionGraphForRectanglesOnAGridDec
    cases bitDecode (α := Inst) x <;> simp
  · -- Let `N` be the encoded length of `i`. The certificate built by `certificate` has at most `N`
    -- rows and at most `4 * N ^ 2` cells, each encoded by fewer than `3 * N` bits.
    obtain ⟨w, hw, hr, hc⟩ := certificate hi.1 hi.2
    refine ⟨w, decide_eq_true hw, ?_⟩
    have hE := PolyRaw.length_le_encode_list i.2.1
    have hN : (bitEncode i).length = 2 * i.1.size + 1 + (2 * (bitEncode i.2.1).length + 1 +
        (2 * i.2.2.1.size + 1 + i.2.2.2.size)) := by
      simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    generalize (bitEncode i).length = N at hN ⊢
    have rect {r : Rect} (h : RectOnGrid i.2.2.1 i.2.2.2 r) :
        (bitEncode r).length ≤ 6 * i.2.2.1.size + 3 * i.2.2.2.size + 4 := by
      obtain ⟨-, a, b, -, c, d⟩ := h
      have := Nat.size_le_size (a.trans b)
      have := Nat.size_le_size b
      have := Nat.size_le_size (c.trans d)
      have := Nat.size_le_size d
      simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    obtain ⟨-, table, clear, -⟩ := hw
    have rows := (PolyRaw.length_encode_list_le w.1 (3 * N - 1) fun r h => by
      have := Nat.size_le_size (table.2.1 r h).1.le
      have := rect (table.2.1 r h).2
      rw [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
      omega).trans (Nat.mul_le_mul (show _ ≤ N by omega) (show _ ≤ 6 * N by omega))
    have cells := (PolyRaw.length_encode_list_le w.2 (3 * N - 1) fun c h =>
      (rect (clear c h).1).trans (by omega)).trans (Nat.mul_le_mul
        (hc.trans (Nat.pow_le_pow_left (show _ ≤ 2 * N by omega) 2)) (show _ ≤ 6 * N by omega))
    rw [PolyRaw.length_encode_prod]
    nlinarith [show 1 ≤ N by omega]

end MetaMathlibExt.Complexity.NPComplete.IntersectionGraphForRectanglesOnAGrid
