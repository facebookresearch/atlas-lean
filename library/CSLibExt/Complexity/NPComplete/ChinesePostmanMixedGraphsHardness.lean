/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ChinesePostmanMixedGraphsDefs
import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Hardness
import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ColorToFourBin
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to CHINESE POSTMAN FOR MIXED GRAPHS
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChinesePostmanMixedGraphs

open BitstringEncoding ComplexityTheory Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding
open MPMParallelTwoMachinesUnitChainsWeightedCompletion
open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal
open ThreeDimensionalMatching (ThreeDimensionalMatchingFeasible)

private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Row := Triple × ℕ
private abbrev Arc := ℕ × ℕ × ℕ
private abbrev Bits := List Bool
private abbrev Graph := Bits × List (ℕ × ℕ)

-- Vertices: hub 0, three element classes X/Y/Z, auxiliary vertices W and triple slots T.
private def X (i : ℕ) := 5 * i + 1
private def Y (i : ℕ) := 5 * i + 2
private def Z (i : ℕ) := 5 * i + 3
private def W (i : ℕ) := 5 * i + 4
private def T (i : ℕ) := 5 * i + 5

private def supply (i : ℕ) : List Arc :=
  [(0, X i, 1), (0, W i, 1), (W i, X i, 1), (Y i, 0, 1), (Z i, 0, 1)]

private def ports (r : Row) : List Arc :=
  [(0, T r.2, 1), (T r.2, 0, 1), (X r.1.1, T r.2, 1),
   (Y r.1.2.1, T r.2, 1), (Z r.1.2.2, T r.2, 1),
   (T r.2, Y r.1.2.1, 0), (T r.2, Z r.1.2.2, 0)]

private def switch (r : Row) : Arc := (X r.1.1, T r.2, 1)

private def network (q : ℕ) (rs : List Row) : ChinesePostmanMixedGraphsInstance :=
  (5 * (q + rs.length) + 1, (List.range q).flatMap supply ++ rs.flatMap ports,
    rs.map switch, 5 * q + 6 * rs.length)

private def target (g : Graph) : ChinesePostmanMixedGraphsInstance :=
  network ((4 * g.1.length + 1) * g.2.length) (colorTriples g.1.length g.2).zipIdx

private theorem row_nodup (ts : List Triple) : (ts.zipIdx.map Prod.snd).Nodup := by
  rw [List.zipIdx_map_snd, ← List.range_eq_range']
  exact List.nodup_range

private def ends (a : Arc) := (a.1, a.2.1)

private theorem supply_nodup (q : ℕ) : (((List.range q).flatMap supply).map ends).Nodup := by
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun i _ => ?_, List.nodup_range.imp ?_⟩
  · simp [supply, ends, X, Y, Z, W]
  · intro i j hij a ha hb
    simp only [supply, ends, X, Y, Z, W, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp at hb <;> omega

private theorem ports_nodup (ts : List Triple) : ((ts.zipIdx.flatMap ports).map ends).Nodup := by
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun r _ => ?_, ?_⟩
  · simp [ports, ends, X, Y, Z, T]
    omega
  · have h := List.pairwise_map.mp
      (show (ts.zipIdx.map Prod.snd).Pairwise (· ≠ ·) from row_nodup ts)
    apply h.imp
    intro r s hrs a ha hb
    simp only [ports, ends, X, Y, Z, T, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hb <;> omega

private theorem wellFormed_network (q : ℕ) (ts : List Triple) (hq : 0 < q)
    (hw : ThreeDimensionalMatching.WellFormed (q, ts)) :
    WellFormed (network q ts.zipIdx) := by
  have hr (r : Row) (h : r ∈ ts.zipIdx) :
      r.1.1 < q ∧ r.1.2.1 < q ∧ r.1.2.2 < q ∧ r.2 < ts.length := by
    have ht : r.1 ∈ ts := by simpa using List.mem_map_of_mem (f := Prod.fst) h
    obtain ⟨hx, hy, hz⟩ := hw _ ht
    exact ⟨hx, hy, hz, by simpa using List.snd_lt_of_mem_zipIdx h⟩
  unfold WellFormed network
  simp only [List.length_zipIdx, List.map_append, List.nodup_append]
  refine ⟨?_, ⟨supply_nodup q, ports_nodup ts, ?_⟩, ?_, ?_, by omega⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨i, hi, ha⟩ := List.mem_flatMap.mp ha
      replace hi := List.mem_range.mp hi
      simp only [supply, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp [X, Y, Z, W] <;> omega
    · obtain ⟨r, h, ha⟩ := List.mem_flatMap.mp ha
      have := hr r h
      simp only [ports, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [X, Y, Z, T] <;> omega
  · rintro a ha _ hb rfl
    rw [List.map_flatMap] at ha hb
    obtain ⟨i, _, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨r, _, hb⟩ := List.mem_flatMap.mp hb
    simp only [supply, X, Y, Z, W, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp [ports, X, Y, Z, T] at hb <;> omega
  · intro a ha
    obtain ⟨r, h, rfl⟩ := List.mem_map.mp ha
    have := hr r h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [switch, X]; omega
    · simp [switch, T]; omega
    · simp [switch, T, X]; omega
    · intro he
      obtain ⟨e, he, eq⟩ := List.mem_map.mp he
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp he
      simp [switch, T, X] at eq
      omega
  · rw [List.map_map]
    apply List.Nodup.map_on _ ((row_nodup ts).of_map _)
    intro r h s k e
    apply List.inj_on_of_nodup_map (row_nodup ts) h k
    simp [switch, T] at e
    omega

-- Walk representation by edge value rather than list index.
private abbrev Move := Bool × Arc × Bool

private def go (a : Arc) : Move := (true, a, true)
private def cross (a : Arc) (d : Bool) : Move := (false, a, d)
private def src (m : Move) := if m.2.2 then m.2.1.1 else m.2.1.2.1
private def dst (m : Move) := if m.2.2 then m.2.1.2.1 else m.2.1.1
private def cost (m : Move) := m.2.1.2.2

private def arcs (i : ChinesePostmanMixedGraphsInstance) (b : Bool) :=
  if b then i.2.1 else i.2.2.1

private def readMove (i : ChinesePostmanMixedGraphsInstance) (s : Step) : Move :=
  (s.1, (arcs i s.1).getD s.2.1 (0, 0, 0), s.1 || s.2.2)

private theorem read_ends (i : ChinesePostmanMixedGraphsInstance) (s : Step) :
    stepEnds i s = (src (readMove i s), dst (readMove i s)) := by
  obtain ⟨b, j, d⟩ := s
  cases b <;> cases d <;> rfl

private theorem read_cost (i : ChinesePostmanMixedGraphsInstance) (s : Step) :
    stepLength i s = cost (readMove i s) := by
  obtain ⟨b, j, d⟩ := s
  cases b <;> rfl

private def writeMove (i : ChinesePostmanMixedGraphsInstance) (m : Move) : Step :=
  (m.1, (arcs i m.1).idxOf m.2.1, m.2.2)

private def valid (i : ChinesePostmanMixedGraphsInstance) (m : Move) :=
  m.2.1 ∈ arcs i m.1 ∧ (m.1 = true → m.2.2 = true)

private theorem read_write (i : ChinesePostmanMixedGraphsInstance) (m : Move) (h : valid i m) :
    readMove i (writeMove i m) = m := by
  have hj := List.idxOf_lt_length_iff.mpr h.1
  simp only [readMove, writeMove, List.getD_eq_getElem _ _ hj, List.getElem_idxOf hj]
  rcases m with ⟨b, a, d⟩
  cases b
  · rfl
  · have : d = true := h.2 rfl
    rw [this]; rfl

private def path : ℕ → List Move → ℕ → Prop
  | u, [], v => u = v
  | u, a :: l, v => u = src a ∧ path (dst a) l v

private theorem path_append {x y z : ℕ} {l r : List Move}
    (hl : path x l y) (hr : path y r z) : path x (l ++ r) z := by
  induction l generalizing x with
  | nil => exact (show x = y from hl) ▸ hr
  | cons a l ih => exact ⟨hl.1, ih hl.2⟩

private theorem path_chain {x y : ℕ} {l : List Move} (h : path x l y) :
    l.IsChain (fun s t => dst s = src t) ∧
    (l ≠ [] → l.head?.map src = some x ∧ l.getLast?.map dst = some y) := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    rw [path] at h
    obtain ⟨hc, he⟩ := ih h.2
    cases l with
    | nil => simp_all [path]
    | cons b l =>
      obtain ⟨hb, hy⟩ := he (by simp)
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hb
      exact ⟨.cons_cons hb.symm hc, fun _ => ⟨by simp [h.1], by simpa using hy⟩⟩

private theorem feasible_of_path (i : ChinesePostmanMixedGraphsInstance) (hw : WellFormed i)
    (l : List Move) (hv : ∀ m ∈ l, valid i m) (hp : path 0 l 0)
    (hc : ∀ b, ∀ a ∈ arcs i b, ∃ m ∈ l, m.1 = b ∧ m.2.1 = a)
    (hb : (l.map cost).sum ≤ i.2.2.2) : ChinesePostmanMixedGraphsFeasible i := by
  let w := l.map (writeMove i)
  have he : w.map (readMove i) = l := by
    unfold w
    rw [List.map_map]
    exact (List.map_congr_left (g := id) fun m h => read_write i m (hv m h)).trans (List.map_id _)
  have hcov (b : Bool) (j : ℕ) (hj : j < (arcs i b).length) :
      ∃ s ∈ w, s.1 = b ∧ s.2.1 = j := by
    obtain ⟨m, h, e, eq⟩ := hc b _ (List.getElem_mem hj)
    have hn : (arcs i b).Nodup := by
      cases b
      · exact hw.2.2.2.1.of_map _
      · exact hw.2.1.of_map _
    refine ⟨writeMove i m, List.mem_map_of_mem h, e, ?_⟩
    simp only [writeMove, e, eq]
    exact hn.getElem_inj_iff.mp (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr
      (List.getElem_mem hj)))
  rw [← he] at hp hb
  obtain ⟨hc', he'⟩ := path_chain hp
  refine ⟨w, ?_, ?_, ?_, hcov true, hcov false, ?_⟩
  · intro s hs
    obtain ⟨m, h, rfl⟩ := List.mem_map.mp hs
    have heq (b : Bool) : (if b then i.2.1.length else i.2.2.1.length) =
        (arcs i b).length := by cases b <;> rfl
    rw [heq]
    exact List.idxOf_lt_length_iff.mpr (hv m h).1
  · simpa only [List.isChain_map, read_ends] using hc'
  · by_cases h : w = []
    · simp [h]
    obtain ⟨h₁, h₂⟩ := he' (by simpa using h)
    simpa [read_ends, Function.comp_def] using h₂.trans h₁.symm
  · rw [funext (read_cost i)]
    simpa only [List.map_map, Function.comp_def] using hb

-- The two possible tours for a row, according to membership in the matching.
private def tour (r : Row) (b : Bool) : List Move :=
  [go (0, T r.2, 1), go (T r.2, Y r.1.2.1, 0), go (Y r.1.2.1, T r.2, 1),
   go (T r.2, Z r.1.2.2, 0), go (Z r.1.2.2, T r.2, 1)] ++
  if b then
    [go (T r.2, 0, 1), go (0, X r.1.1, 1), go (X r.1.1, T r.2, 1),
     go (T r.2, Y r.1.2.1, 0), go (Y r.1.2.1, 0, 1),
     go (0, W r.1.1, 1), go (W r.1.1, X r.1.1, 1), cross (switch r) true,
     go (T r.2, Z r.1.2.2, 0), go (Z r.1.2.2, 0, 1)]
  else [cross (switch r) false, go (X r.1.1, T r.2, 1), go (T r.2, 0, 1)]

private theorem tour_path (rs : List Row) (b : Row → Bool) :
    path 0 (rs.flatMap fun r => tour r (b r)) 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons]
    refine path_append ?_ ih
    cases b r <;> simp [tour, path, go, src, dst, cross, switch]

private theorem tour_cost (rs : List Row) (b : Row → Bool) :
    ((rs.flatMap fun r => tour r (b r)).map cost).sum =
      5 * (rs.filter b).length + 6 * rs.length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
    cases h : b r <;> simp [tour, go, cost, cross, switch, h] <;> omega

private theorem in_tour (r : Row) (b : Bool) (m : Move) :
    m ∈ tour r b ↔ m = cross (switch r) b ∨ (∃ a ∈ ports r, m = go a) ∨
      b = true ∧ (m = go (0, X r.1.1, 1) ∨ m = go (0, W r.1.1, 1) ∨
        m = go (W r.1.1, X r.1.1, 1) ∨ m = go (Y r.1.2.1, 0, 1) ∨
        m = go (Z r.1.2.2, 0, 1)) := by
  cases b <;> simp [tour, ports] <;> tauto

private theorem coord_perm {q : ℕ} {rs : List Row} (hl : rs.length ≤ q)
    (f : Triple → ℕ) (h : ∀ i < q, ∃ r ∈ rs, f r.1 = i) :
    (List.range q).Perm (rs.map fun r => f r.1) := by
  apply List.Subperm.perm_of_length_le _ (by simpa using hl)
  apply List.nodup_range.subperm
  intro i hi
  exact List.mem_map.mpr (h i (List.mem_range.mp hi))

private def Covers (q : ℕ) (rs : List Row) (f : Triple → ℕ) :=
  ∀ i < q, ∃ r ∈ rs, f r.1 = i

private theorem matching_rows {q : ℕ} {ts : List Triple}
    (hm : ThreeDimensionalMatchingFeasible (q, ts)) :
    ∃ b : Row → Bool, (ts.zipIdx.filter b).length = q ∧
      Covers q (ts.zipIdx.filter b) Prod.fst ∧ Covers q (ts.zipIdx.filter b) (·.2.1) ∧
      Covers q (ts.zipIdx.filter b) (·.2.2) := by
  obtain ⟨m, hm, hl, hx, hy, hz⟩ := hm
  change m.Sublist ts at hm
  rw [← List.zipIdx_map_fst 0 ts] at hm
  obtain ⟨s, hs, he⟩ := List.sublist_map_iff.mp hm
  let b := fun r => decide (r ∈ s)
  have hp : (ts.zipIdx.filter b).Perm s := by
    have hn := (row_nodup ts).of_map _
    apply (List.perm_ext_iff_of_nodup (hn.filter _) (hn.sublist hs)).mpr
    intro r
    simp only [List.mem_filter, b, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun h => hs.subset h
  have lift (f : Triple → ℕ) (h : ∀ i < q, ∃! t ∈ m, f t = i) :
      Covers q (ts.zipIdx.filter b) f := by
    intro i hi
    obtain ⟨t, ⟨ht, eq⟩, _⟩ := h i hi
    rw [he] at ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    exact ⟨r, hp.symm.subset hr, eq⟩
  refine ⟨b, ?_, lift _ hx, lift _ hy, lift _ hz⟩
  rw [hp.length_eq]
  simpa [he] using hl

private theorem of_matching (q : ℕ) (ts : List Triple) (hw : WellFormed (network q ts.zipIdx))
    (hm : ThreeDimensionalMatchingFeasible (q, ts)) :
    ChinesePostmanMixedGraphsFeasible (network q ts.zipIdx) := by
  obtain ⟨b, hl, hx, hy, hz⟩ := matching_rows hm
  let rs := ts.zipIdx
  let l := rs.flatMap fun r => tour r (b r)
  have bound (f : Triple → ℕ) (h : Covers q (rs.filter b) f) (r : Row) (hr : r ∈ rs)
      (hb : b r = true) : f r.1 < q :=
    List.mem_range.mp ((coord_perm hl.le f h).symm.subset
      (List.mem_map_of_mem (List.mem_filter.mpr ⟨hr, hb⟩)))
  have inc (r : Row) (hr : r ∈ rs) (m : Move)
      (h : m ∈ tour r (b r)) : m ∈ l := List.mem_flatMap.mpr ⟨r, hr, h⟩
  apply feasible_of_path _ hw l _ (tour_path _ _) _ _
  · intro m h
    obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp h
    rcases (in_tour r (b r) m).mp h with rfl | ⟨a, ha, rfl⟩ | ⟨hb, hm⟩
    · exact ⟨List.mem_map_of_mem hr, by simp [cross]⟩
    · exact ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, ha⟩), fun _ => rfl⟩
    have ok (i : ℕ) (hi : i < q) (a : Arc) (ha : a ∈ supply i) :
        valid (network q rs) (go a) :=
      ⟨List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ha⟩), fun _ => rfl⟩
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact ok _ (bound _ hx r hr hb) _ (by simp [supply])
    · exact ok _ (bound _ hx r hr hb) _ (by simp [supply])
    · exact ok _ (bound _ hx r hr hb) _ (by simp [supply])
    · exact ok _ (bound _ hy r hr hb) _ (by simp [supply])
    · exact ok _ (bound _ hz r hr hb) _ (by simp [supply])
  · intro d a ha
    cases d with
    | false =>
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
      exact ⟨_, inc r hr _ ((in_tour _ _ _).mpr (.inl rfl)), rfl, rfl⟩
    | true =>
      refine ⟨go a, ?_, rfl, rfl⟩
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨i, hi, ha⟩ := List.mem_flatMap.mp ha
        replace hi := List.mem_range.mp hi
        obtain ⟨r, hr, ex⟩ := hx i hi
        obtain ⟨s, hs, ey⟩ := hy i hi
        obtain ⟨t, ht, ez⟩ := hz i hi
        obtain ⟨hr, br⟩ := List.mem_filter.mp hr
        obtain ⟨hs, bs⟩ := List.mem_filter.mp hs
        obtain ⟨ht, bt⟩ := List.mem_filter.mp ht
        simp only [supply, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl
        · exact inc r hr _ ((in_tour _ _ _).mpr (.inr (.inr ⟨br, by simp [ex]⟩)))
        · exact inc r hr _ ((in_tour _ _ _).mpr (.inr (.inr ⟨br, by simp [ex]⟩)))
        · exact inc r hr _ ((in_tour _ _ _).mpr (.inr (.inr ⟨br, by simp [ex]⟩)))
        · exact inc s hs _ ((in_tour _ _ _).mpr (.inr (.inr ⟨bs, by simp [ey]⟩)))
        · exact inc t ht _ ((in_tour _ _ _).mpr (.inr (.inr ⟨bt, by simp [ez]⟩)))
      · obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp ha
        exact inc r hr _ ((in_tour _ _ _).mpr (.inr (.inl ⟨a, h, rfl⟩)))
  · exact le_of_eq ((tour_cost rs b).trans (by rw [show (rs.filter b).length = q from hl]; rfl))

-- Potential-adjusted costs of a closed walk and its mandatory traversals.
private def fee (p : ℕ → ℤ) (m : Move) : ℤ :=
  2 * cost m + p (dst m) - p (src m)

private theorem fees_chain (p : ℕ → ℤ) (a : Move) (l : List Move)
    (h : (a :: l).IsChain (fun s t => dst s = src t)) :
    ((a :: l).map (fee p)).sum = 2 * (((a :: l).map cost).sum : ℤ) +
      ((a :: l).getLast?.map (p ∘ dst)).getD 0 - p (src a) := by
  induction l generalizing a with
  | nil => simp [fee]
  | cons b l ih =>
    obtain ⟨he, hc⟩ := List.isChain_cons_cons.mp h
    rw [List.map_cons, List.sum_cons, ih b hc, List.getLast?_cons_cons, fee, he]
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    omega

private theorem fees_closed (p : ℕ → ℤ) (l : List Move)
    (h : l.IsChain (fun s t => dst s = src t)) (he : l.getLast?.map dst = l.head?.map src) :
    (l.map (fee p)).sum = 2 * ((l.map cost).sum : ℤ) := by
  cases l with
  | nil => simp
  | cons a l =>
    rw [fees_chain p a l h, ← Option.map_map, he]
    simp

private def required (i : ChinesePostmanMixedGraphsInstance) (b : Arc → Bool) :=
  i.2.1.map go ++ i.2.2.1.map (fun a => cross a (b a))

private theorem fees_bound (i : ChinesePostmanMixedGraphsInstance) (hw : WellFormed i)
    (hf : ChinesePostmanMixedGraphsFeasible i) :
    ∃ b : Arc → Bool, ∀ p : ℕ → ℤ, (∀ m, valid i m → 0 ≤ fee p m) →
      ((required i b).map (fee p)).sum ≤ 2 * (i.2.2.2 : ℤ) := by
  obtain ⟨w, hv, hc, he, hd, hu, hb⟩ := hf
  let l := w.map (readMove i)
  let b (a : Arc) := decide (cross a true ∈ l)
  have hsub : required i b ⊆ l := by
    intro m hm
    rcases List.mem_append.mp hm with h | h
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨s, hs, h₁, h₂⟩ := hd j hj
      exact List.mem_map.mpr ⟨s, hs, by simp [readMove, go, arcs, h₁, h₂,
        List.getElem?_eq_getElem hj]⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      by_cases h : cross a true ∈ l
      · simp only [b, h, decide_true]
      rw [show b a = false by simp [b, h]]
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨s, hs, h₁, h₂⟩ := hu j hj
      have hx : cross i.2.2.1[j] s.2.2 ∈ l := List.mem_map.mpr ⟨s, hs, by
        simp [readMove, cross, arcs, h₁, h₂, List.getElem?_eq_getElem hj]⟩
      cases e : s.2.2 <;> rw [e] at hx
      · exact hx
      · contradiction
  have hn : (required i b).Nodup := by
    rw [required, List.nodup_append]
    refine ⟨(hw.2.1.of_map _).map (by intros a c h; simpa [go] using h),
      (hw.2.2.2.1.of_map _).map (by intros a c h; exact congrArg (·.2.1) h), ?_⟩
    rintro a ha c hc' rfl
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    simp [cross, go] at hc'
  obtain ⟨z, hz, hs⟩ := List.subperm_iff.mp (hn.subperm hsub)
  refine ⟨b, fun p hp => ?_⟩
  have hl : (l.map (fee p)).sum = 2 * ((w.map (stepLength i)).sum : ℤ) := by
    have hcost : w.map (stepLength i) = l.map cost := by
      simp only [l, List.map_map, Function.comp_def, funext (read_cost i)]
    rw [hcost]
    apply fees_closed
    · simpa only [l, List.isChain_map, read_ends] using hc
    · simpa [l, Function.comp_def, read_ends] using he
  rw [← (hz.map (fee p)).sum_eq] at hl
  refine (List.Sublist.sum_le_sum (hs.map (fee p)) ?_).trans (hl.trans_le (by omega))
  intro y hy
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hy
  obtain ⟨s, h, rfl⟩ := List.mem_map.mp (hz.subset hm)
  apply hp
  have hj : s.2.1 < (arcs i s.1).length := by
    have := hv s h
    cases e : s.1 <;> simpa [arcs, e] using this
  exact ⟨by simp only [readMove, List.getD_eq_getElem _ _ hj, List.getElem_mem],
    by simp only [readMove]; intro he; simp [he]⟩

private def shift (p : ℕ → ℤ) (i : ℕ) := 2 * p (X i) - p (Y i) - p (Z i)
private def changeAt (p : ℕ → ℤ) (r : Row) := 2 * (p (T r.2) - p (X r.1.1))

private theorem supply_fees (p : ℕ → ℤ) (is : List ℕ) :
    (((is.flatMap supply).map go).map (fee p)).sum =
      10 * (is.length : ℤ) + (is.map (shift p)).sum := by
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.flatMap_cons, List.map_append, List.map_append, List.sum_append, ih]
    simp only [supply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.length_cons, Nat.cast_add, Nat.cast_one, fee, cost, go, dst, src, ↓reduceIte, shift]
    omega

private theorem row_fees (p : ℕ → ℤ) (b : Arc → Bool) (rs : List Row) :
    (((rs.flatMap ports).map go).map (fee p)).sum +
        (((rs.map switch).map fun a => cross a (b a)).map (fee p)).sum =
      12 * (rs.length : ℤ) + ((rs.filter fun r => b (switch r)).map (changeAt p)).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatMap_cons, List.map_append, List.map_append, List.sum_append,
      List.map_cons, List.map_cons, List.map_cons, List.sum_cons]
    simp only [cross, switch] at ih
    cases h : b (switch r) <;>
      simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, List.length_cons,
        Nat.cast_add, Nat.cast_one, ports, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, changeAt] <;>
      simp only [fee, go, cross, switch, cost, src, dst, Bool.false_eq_true, ↓reduceIte,
        Nat.cast_zero, Nat.cast_one] <;> omega

private def Admissible (rs : List Row) (p : ℕ → ℤ) :=
  (∀ v, -1 ≤ p v ∧ p v ≤ 1) ∧
  ∀ r ∈ rs, p (T r.2) ≤ p (Y r.1.2.1) ∧ p (T r.2) ≤ p (Z r.1.2.2)

private theorem fee_nonneg (q : ℕ) (rs : List Row) (p : ℕ → ℤ) (hp : Admissible rs p)
    (m : Move) (hm : valid (network q rs) m) : 0 ≤ fee p m := by
  by_cases h : 0 < cost m
  · have := hp.1 (dst m)
    have := hp.1 (src m)
    unfold fee
    omega
  obtain ⟨d, a, b⟩ := m
  cases d with
  | false =>
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hm.1
    exact (h Nat.one_pos).elim
  | true =>
    have : b = true := hm.2 rfl
    subst b
    rcases List.mem_append.mp hm.1 with ha | ha
    · obtain ⟨i, _, ha⟩ := List.mem_flatMap.mp ha
      simp only [supply, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> exact (h Nat.one_pos).elim
    · obtain ⟨r, hr, ha⟩ := List.mem_flatMap.mp ha
      have := hp.2 r hr
      simp only [ports, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact (h Nat.one_pos).elim | (simp [fee, cost, src, dst]; omega)

private def Balanced (q : ℕ) (rs s : List Row) :=
  ∀ p : ℕ → ℤ, Admissible rs p →
    ((List.range q).map (shift p)).sum + (s.map (changeAt p)).sum ≤ 0

private theorem balanced_rows (q : ℕ) (rs : List Row) (hw : WellFormed (network q rs))
    (hf : ChinesePostmanMixedGraphsFeasible (network q rs)) :
    ∃ s : List Row, s.Sublist rs ∧ Balanced q rs s := by
  obtain ⟨b, hb⟩ := fees_bound _ hw hf
  refine ⟨rs.filter fun r => b (switch r), List.filter_sublist, fun p hp => ?_⟩
  specialize hb p (fee_nonneg q rs p hp)
  simp only [required, network, List.map_append, List.sum_append, supply_fees,
    List.length_range, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hb
  have := row_fees p b rs
  omega

-- Cardinality and coverage constraints on the rows with forward switches.
private theorem length_le {q : ℕ} {rs s : List Row} (h : Balanced q rs s) : s.length ≤ q := by
  let p (v : ℕ) : ℤ := if v % 5 = 1 then -1 else 0
  have hx (a) : p (X a) = -1 := ite_eq_left (by unfold X; omega)
  have hy (a) : p (Y a) = 0 := ite_eq_right (by unfold Y; omega)
  have hz (a) : p (Z a) = 0 := ite_eq_right (by unfold Z; omega)
  have ht (a) : p (T a) = 0 := ite_eq_right (by unfold T; omega)
  have hp : Admissible rs p := by
    refine ⟨fun v => ?_, fun r _ => by simp [ht, hy, hz]⟩
    unfold p; split <;> omega
  have hs : shift p = fun _ => -2 := funext fun i => by simp [shift, hx, hy, hz]
  have hc : changeAt p = fun _ => 2 := funext fun r => by simp [changeAt, hx, ht]
  specialize h p hp
  simp only [hs, hc, List.map_const', List.sum_replicate, nsmul_eq_mul, List.length_range] at h
  omega

private theorem no_gap {q i : ℕ} {rs s : List Row} (h : Balanced q rs s) (hi : i < q)
    (p : ℕ → ℤ) (hp : Admissible rs p) (hn : ∀ j, 0 ≤ shift p j)
    (hi' : 0 < shift p i) (hs : ∀ r ∈ s, changeAt p r = 0) : False := by
  have e : s.map (changeAt p) = s.map (fun _ => 0) := List.map_congr_left hs
  specialize h p hp
  rw [e, List.map_const', List.sum_replicate, smul_zero, add_zero] at h
  have hk := List.single_le_sum (l := (List.range q).map (shift p))
    (by simpa using fun j (_ : j < q) => hn j) _ (List.mem_map_of_mem (List.mem_range.mpr hi))
  omega

private theorem cover_x {q : ℕ} {rs s : List Row} (h : Balanced q rs s) : Covers q s Prod.fst := by
  intro i hi
  by_contra! hmiss
  let p (v : ℕ) : ℤ := if v = X i then 1 else 0
  have hy (a) : p (Y a) = 0 := ite_eq_right (by unfold Y X; omega)
  have hz (a) : p (Z a) = 0 := ite_eq_right (by unfold Z X; omega)
  have ht (a) : p (T a) = 0 := ite_eq_right (by unfold T X; omega)
  refine no_gap h hi p ⟨?_, fun r _ => by simp [ht, hy, hz]⟩ ?_ ?_ ?_
  · intro v; unfold p; split <;> omega
  · intro j; rw [shift, hy, hz]; unfold p; split <;> omega
  · rw [shift, hy, hz]; simp [p]
  · intro r hr
    have hx : X r.1.1 ≠ X i := by have := hmiss r hr; unfold X; omega
    rw [changeAt, ht]; simp [p, hx]

private theorem cover_output {q i : ℕ} {ts : List Triple} {s : List Row}
    (hs : s.Sublist ts.zipIdx) (h : Balanced q ts.zipIdx s) (hi : i < q)
    (v : ℕ) (hv : v = Y i ∨ v = Z i) :
    ∃ r ∈ s, Y r.1.2.1 = v ∨ Z r.1.2.2 = v := by
  by_contra! hmiss
  let p (a : ℕ) : ℤ := if a = v ∨ (a % 5 = 0 ∧ a ∉ s.map (fun r => T r.2)) then -1 else 0
  have hx (a) : p (X a) = 0 := by
    apply ite_eq_right
    unfold X Y Z at *
    omega
  have hp (a) : -1 ≤ p a ∧ p a ≤ 0 := by unfold p; split <;> omega
  have ht (r : Row) (hr : r ∈ s) : p (T r.2) = 0 := by
    have hmem : T r.2 ∈ s.map (fun u => T u.2) := List.mem_map_of_mem hr
    have hne : T r.2 ≠ v := by unfold T Y Z at *; omega
    simp [p, hne, hmem]
  have ho (a : ℕ) (ha : a ≠ v) (hd : a % 5 ≠ 0) : p a = 0 := by simp [p, ha, hd]
  have ha : Admissible ts.zipIdx p := by
    refine ⟨fun a => ⟨(hp a).1, (hp a).2.trans (by decide)⟩, ?_⟩
    intro r hr
    by_cases he : r ∈ s
    · rw [ht r he, ho _ (hmiss r he).1 (by unfold Y; omega),
        ho _ (hmiss r he).2 (by unfold Z; omega)]
      simp
    · have hn : T r.2 ∉ s.map (fun u => T u.2) := by
        intro hmem
        obtain ⟨u, hu, eq⟩ := List.mem_map.mp hmem
        have e : u = r := List.inj_on_of_nodup_map (row_nodup ts) (hs.subset hu) hr
          (by unfold T at eq; omega)
        exact he (e ▸ hu)
      have e : p (T r.2) = -1 := ite_eq_left (.inr ⟨by unfold T; omega, hn⟩)
      rw [e]
      exact ⟨(hp _).1, (hp _).1⟩
  refine no_gap h hi p ha ?_ ?_ (fun r hr => by simp [changeAt, ht r hr, hx])
  · intro j
    rw [shift, hx]
    have := hp (Y j); have := hp (Z j); omega
  · have e : p v = -1 := ite_eq_left (.inl rfl)
    rw [shift, hx]
    have := hp (Y i); have := hp (Z i)
    rcases hv with rfl | rfl <;> omega

private theorem to_matching (q : ℕ) (ts : List Triple) (hw : WellFormed (network q ts.zipIdx))
    (hf : ChinesePostmanMixedGraphsFeasible (network q ts.zipIdx)) :
    ThreeDimensionalMatchingFeasible (q, ts) := by
  obtain ⟨s, hs, h⟩ := balanced_rows _ _ hw hf
  have hl := length_le h
  have hx := cover_x h
  have hy : Covers q s (·.2.1) := by
    intro i hi
    obtain ⟨r, hr, e⟩ := cover_output hs h hi (Y i) (.inl rfl)
    exact ⟨r, hr, by dsimp only; unfold Y Z at e; omega⟩
  have hz : Covers q s (·.2.2) := by
    intro i hi
    obtain ⟨r, hr, e⟩ := cover_output hs h hi (Z i) (.inr rfl)
    exact ⟨r, hr, by dsimp only; unfold Y Z at e; omega⟩
  have uniq (f : Triple → ℕ) (hc : Covers q s f) (i : ℕ) (hi : i < q) :
      ∃! t ∈ s.map Prod.fst, f t = i := by
    have hn := (coord_perm hl f hc).nodup_iff.mp List.nodup_range
    obtain ⟨r, hr, eq⟩ := hc i hi
    refine ⟨r.1, ⟨List.mem_map_of_mem hr, eq⟩, ?_⟩
    rintro t ⟨ht, he⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact congrArg Prod.fst (List.inj_on_of_nodup_map hn hu hr (he.trans eq.symm))
  refine ⟨s.map Prod.fst, ?_, ?_, uniq _ hx, uniq _ hy, uniq _ hz⟩
  · simpa using hs.map Prod.fst
  · simpa using (coord_perm hl _ hx).length_eq.symm

section Encoding

open PolyRaw BinaryNatArith

variable {α : Type} [BitstringEncoding α] {f g : α → ℕ}

private theorem plus (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun a => f a + g a) :=
  (hf.pair hg).comp (show PolyRaw (fun p : ℕ × ℕ => p.1 + p.2) from natAdd_raw)

private theorem times (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun a => f a * g a) :=
  (hf.pair hg).comp (show PolyRaw (fun p : ℕ × ℕ => p.1 * p.2) from natMul_raw)

private theorem minus (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun a => f a - g a) :=
  (hf.pair hg).comp (show PolyRaw (fun p : ℕ × ℕ => p.1 - p.2) from natSub_raw)

private theorem modulo (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun a => f a % g a) :=
  (hf.pair hg).comp (show PolyRaw (fun p : ℕ × ℕ => p.1 % p.2) from natMod_raw)

private theorem tag (hf : PolyRaw f) (k : ℕ) : PolyRaw (fun a => 5 * f a + k) :=
  plus (times (.const 5) hf) (.const k)

private theorem triple {h : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) (hh : PolyRaw h) :
    PolyRaw (fun a => (f a, g a, h a)) := hf.pair (hg.pair hh)

private theorem poly_supply : PolyRaw supply := by
  have x := tag (PolyRaw.id (α := ℕ)) 1
  have w := tag (PolyRaw.id (α := ℕ)) 4
  exact (triple (.const 0) x (.const 1)).cons ((triple (.const 0) w (.const 1)).cons
    ((triple w x (.const 1)).cons ((triple (tag .id 2) (.const 0) (.const 1)).cons
      (triple (tag .id 3) (.const 0) (.const 1)).singleton)))

private theorem poly_switch : PolyRaw switch :=
  triple (tag (fst.comp fst) 1) (tag snd 5) (.const 1)

private theorem poly_ports : PolyRaw ports := by
  have t : PolyRaw (fun r : Row => T r.2) := tag snd 5
  have y : PolyRaw (fun r : Row => Y r.1.2.1) := tag ((fst.comp snd).comp fst) 2
  have z : PolyRaw (fun r : Row => Z r.1.2.2) := tag ((fst.comp snd).comp snd) 3
  exact (triple (.const 0) t (.const 1)).cons ((triple t (.const 0) (.const 1)).cons
    (poly_switch.cons ((triple y t (.const 1)).cons ((triple z t (.const 1)).cons
      ((triple t y (.const 0)).cons (triple t z (.const 0)).singleton)))))

private theorem poly_network {rs : α → List Row} (hr : PolyRaw rs)
    (hq : PolyRaw f) (hl : PolyRaw (fun a => List.range (f a))) :
    PolyRaw (fun a => network (f a) (rs a)) := by
  have hs := hl.listFlatMap (f := fun _ => supply) (snd.comp poly_supply)
  have hp := hr.listFlatMap (f := fun _ => ports) (snd.comp poly_ports)
  have hu := hr.listMap (f := fun _ => switch) (snd.comp poly_switch)
  have hn := hr.comp PolyRaw.length
  exact (tag (plus hq hn) 1).pair ((hs.append hp).pair
    (hu.pair (plus (times (.const 5) hq) (times (.const 6) hn))))

private theorem pn : PolyRaw (fun g : Graph => g.1.length) := fst.comp PolyRaw.length
private theorem pm : PolyRaw (fun g : Graph => g.2.length) := snd.comp PolyRaw.length

private theorem poly_free (c : ℕ) :
    PolyRaw (fun g : Graph => freeTriples g.1.length g.2.length c) := by
  unfold freeTriples
  apply PolyRaw.listMap (snd.comp PolyRaw.rangeLength)
  have n : PolyRaw (fun a : Graph × ℕ => a.1.1.length) := fst.comp pn
  have m : PolyRaw (fun a : Graph × ℕ => a.1.2.length) := fst.comp pm
  have h := plus (times (times (.const 3) n) m) (times snd (plus n (.const 1)))
  exact triple (plus h (.const 2)) (plus h (.const c)) (plus h n)

private abbrev Cell := (Graph × ℕ) × ℕ

private theorem poly_grid (f : Graph → ℕ → ℕ → Triple)
    (h : PolyRaw (fun a : Cell => f a.1.1 a.1.2 a.2)) :
    PolyRaw (fun g : Graph => (List.range g.1.length).flatMap fun v =>
      (List.range g.2.length).map (f g v)) := by
  apply PolyRaw.listFlatMap (fst.comp PolyRaw.rangeLength)
  exact PolyRaw.listMap (f := fun a : Graph × ℕ => f a.1 a.2)
    ((fst.comp snd).comp PolyRaw.rangeLength) h

private theorem poly_pass (c : ℕ) :
    PolyRaw (fun g : Graph => passTriples g.1.length g.2.length c) := by
  unfold passTriples
  apply poly_grid
  have n : PolyRaw (fun a : Cell => a.1.1.1.length) := (fst.comp fst).comp pn
  have m : PolyRaw (fun a : Cell => a.1.1.2.length) := (fst.comp fst).comp pm
  have v : PolyRaw (fun a : Cell => a.1.2) := fst.comp snd
  have h := plus (times (.const 3) (plus (times snd n) v)) (.const c)
  exact triple h h (plus (plus (times (times (.const 3) n) m) (times snd (plus n (.const 1)))) v)

private theorem poly_absorb (c : ℕ) :
    PolyRaw (fun g : Graph => absorbTriples g.1.length g.2.length c) := by
  unfold absorbTriples
  apply poly_grid
  have n : PolyRaw (fun a : Cell => a.1.1.1.length) := (fst.comp fst).comp pn
  have m : PolyRaw (fun a : Cell => a.1.1.2.length) := (fst.comp fst).comp pm
  have v : PolyRaw (fun a : Cell => a.1.2) := fst.comp snd
  have h := plus (times (.const 3) (plus (times snd n) v)) (.const c)
  have he := modulo (plus snd (.const 1)) m
  exact triple h (plus (times (.const 3) (plus (times he n) v)) (.const c)) h

private theorem poly_rank {u v w : α → ℕ} (hu : PolyRaw u) (hv : PolyRaw v) (hw : PolyRaw w) :
    PolyRaw (fun a => dummyRank (u a) (v a) (w a)) := by
  have ind {t : α → ℕ} (ht : PolyRaw t) : PolyRaw (fun a => if t a < w a then 1 else 0) :=
    (((ht.pair hw).comp natLt).ite (.const (1 : ℕ)) (.const 0)).congr fun a => by simp
  exact minus (minus hw (ind hu)) (ind hv)

private theorem branch {u v : α → ℕ} {a b : α → Triple} (hu : PolyRaw u) (hv : PolyRaw v)
    (ha : PolyRaw a) (hb : PolyRaw b) : PolyRaw (fun p => if u p = v p then a p else b p) :=
  (((hu.pair hv).comp natEq).ite ha hb).congr fun _ => by simp

private theorem poly_edge_grid (f : Graph → ℕ → ℕ → (ℕ × ℕ) → Triple)
    (h : PolyRaw (fun a : (Graph × ℕ) × ((ℕ × ℕ) × ℕ) => f a.1.1 a.1.2 a.2.2 a.2.1)) :
    PolyRaw (fun g : Graph => (List.range g.1.length).flatMap fun v =>
      (List.range g.2.length).map fun j => f g v j (g.2.getD j (0, 0))) := by
  apply PolyRaw.listFlatMap (fst.comp PolyRaw.rangeLength)
  refine (PolyRaw.listMapIdx (h := fun a : Graph × ℕ => a.1.2)
    (f := fun a ei => f a.1 a.2 ei.2 ei.1) (fst.comp snd) h).congr ?_
  intro a
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  have hj : j < a.1.2.length := by simpa using h₁
  simp [List.getElem?_eq_getElem hj]

private theorem poly_port (c : ℕ) :
    PolyRaw (fun g : Graph => portTriples g.1.length g.2 c) := by
  refine poly_edge_grid (fun g v j uv =>
    let n := g.1.length
    let k := 3 * n * g.2.length + j * (n + 1)
    let z := 3 * (j * n + v) + c
    let d := k + 3 + dummyRank uv.1 uv.2 v
    if v = uv.1 then (k, k + c, z) else if v = uv.2 then (k + 1, k + c, z) else (d, d, z)) ?_
  let A := (Graph × ℕ) × ((ℕ × ℕ) × ℕ)
  have n : PolyRaw (fun a : A => a.1.1.1.length) := (fst.comp fst).comp pn
  have m : PolyRaw (fun a : A => a.1.1.2.length) := (fst.comp fst).comp pm
  have v : PolyRaw (fun a : A => a.1.2) := fst.comp snd
  have e : PolyRaw (fun a : A => a.2.2) := snd.comp snd
  have u : PolyRaw (fun a : A => a.2.1.1) := (snd.comp fst).comp fst
  have w : PolyRaw (fun a : A => a.2.1.2) := (snd.comp fst).comp snd
  have base := plus (times (times (.const 3) n) m) (times e (plus n (.const 1)))
  have fin := plus (times (.const 3) (plus (times e n) v)) (.const c)
  have d := plus (plus base (.const 3)) (poly_rank u w v)
  exact branch v u (triple base (plus base (.const c)) fin)
    (branch v w (triple (plus base (.const 1)) (plus base (.const c)) fin) (triple d d fin))

private theorem poly_target : PolyRaw target := by
  have ht : PolyRaw (fun g : Graph => colorTriples g.1.length g.2) :=
    (((((poly_free 0).append (poly_free 1)).append (poly_free 2)).append
      (((poly_pass 0).append (poly_pass 1)).append (poly_pass 2))).append
      (((poly_absorb 0).append (poly_absorb 1)).append (poly_absorb 2))).append
      (((poly_port 0).append (poly_port 1)).append (poly_port 2))
  have hq := times (plus (times (.const 4) pn) (.const 1)) pm
  apply poly_network (ht.comp PolyRaw.zipIdx) hq
  apply PolyRaw.range hq ((Polynomial.C 4 * Polynomial.X + 1) * Polynomial.X)
  intro g
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, encode_prod g, List.length_append, length_delimit]
  have := length_le_encode_list g.1
  have := length_le_encode_list g.2
  exact Nat.mul_le_mul (by omega) (by omega)

end Encoding

open StreamScan

private def unary (n : ℕ) := List.replicate n true

-- States of the unary graph reader: header, first endpoint, second endpoint.
-- The first endpoint has one extra level of framing in the list of pairs.
private def scanStep (s : Option Bool) (b : Bool) : Option Bool × Bits :=
  if b then
    (s, if s = some false then List.replicate 11 true ++ [false]
      else List.replicate 5 true ++ [false])
  else if s = some false then (some true, [true, false]) else (some false, [false])

private def runScan := scan scanStep (fun _ => [])

private theorem header (n : ℕ) (w : Bits) :
    runScan none (unary n ++ false :: w) =
      delimit (bitEncode (unary n)) ++ runScan (some false) w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show unary (n + 1) = true :: unary n from List.replicate_succ]
    exact congrArg (List.append (List.replicate 5 true ++ [false])) ih

private theorem endpoints (n m : ℕ) (w : Bits) :
    runScan (some false) (unary n ++ false :: (unary m ++ false :: w)) =
      delimit (bitEncode (unary n, unary m)) ++ runScan (some false) w := by
  induction n with
  | zero =>
    have aux : runScan (some true) (unary m ++ false :: w) =
        delimit (bitEncode (unary m)) ++ runScan (some false) w := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [show unary (m + 1) = true :: unary m from List.replicate_succ]
        exact congrArg (List.append (List.replicate 5 true ++ [false])) ih
    exact congrArg (List.append [true, false]) aux
  | succ n ih =>
    rw [show unary (n + 1) = true :: unary n from List.replicate_succ]
    exact congrArg (List.append (List.replicate 11 true ++ [false])) ih

private abbrev UnaryGraph := Bits × List (Bits × Bits)

private theorem scan_graph (n : ℕ) (es : List (ℕ × ℕ)) :
    runScan none (encodeE n es) =
      bitEncode (unary n, es.map fun e => (unary e.1, unary e.2)) := by
  rw [encodeE, PolyRaw.encode_pair, ← show unary n = List.replicate n true from rfl, header]
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
      List.map_cons, PolyRaw.encode_cons]
    rw [← show unary e.1 = List.replicate e.1 true from rfl,
      ← show unary e.2 = List.replicate e.2 true from rfl, endpoints, ih]

private theorem parse_graph : ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ n es,
    f (encodeE n es) = bitEncode ((List.replicate n true, es) : Graph) := by
  have hp : PolyRaw (fun g : UnaryGraph =>
      (g.1, g.2.map fun e => (e.1.length, e.2.length))) :=
    PolyRaw.fst.pair (PolyRaw.snd.listMap
      (f := fun (_ : UnaryGraph) (e : Bits × Bits) => (e.1.length, e.2.length))
      (((PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.length).pair
        ((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.length)))
  obtain ⟨f, hf, he⟩ := hp
  refine ⟨f ∘ runScan none, (polyScan scanStep (fun _ => []) none).comp hf, ?_⟩
  intro n es
  rw [Function.comp_apply, scan_graph, he]
  simp [unary, Function.comp_def]

private noncomputable def reduce : Bits → Bits :=
  poly_target.choose ∘ parse_graph.choose ∘ reduceCol

private theorem poly_reduce : IsPolyTime reduce :=
  (isPolyTime_reduceCol.comp parse_graph.choose_spec.1).comp poly_target.choose_spec.1

private theorem correct (x : Bits) :
    Cslib.CookLevin.satDec x = chinesePostmanMixedGraphsDec (reduce x) := by
  obtain ⟨n, es, hx, hn, hm, he⟩ := reduceCol_good x
  have hw := wellFormed_network ((4 * n + 1) * es.length) (colorTriples n es)
    (Nat.mul_pos (by omega) hm) (colorTriples_bounds n es hn hm he)
  have hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(he e h).1, (he e h).2.1⟩
  rw [satDec_eq_col3Dec_reduceCol, reduce, Function.comp_apply, Function.comp_apply, hx,
    parse_graph.choose_spec.2, poly_target.choose_spec.2, Bool.eq_iff_iff,
    col3Dec_encodeE_eq_true, and_iff_right hb, colorable_iff_threeDM n es hn hm he]
  simp only [chinesePostmanMixedGraphsDec, bitDecode_bitEncode, decide_eq_true_eq, target,
    List.length_replicate, hw, true_and]
  exact ⟨of_matching _ _ hw, to_matching _ _ hw⟩

/-- **SAT reduces to CHINESE POSTMAN FOR MIXED GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND25]; Papadimitriou (1976). -/
public theorem satDec_polyManyOneRed_chinesePostmanMixedGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec chinesePostmanMixedGraphsDec :=
  ⟨reduce, poly_reduce, correct⟩

end MetaMathlibExt.Complexity.NPComplete.ChinesePostmanMixedGraphs
