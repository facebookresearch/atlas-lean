/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DirectedDisjointPathsDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# SAT reduces to DIRECTED DISJOINT PATHS

`satDec_polyManyOneRed_directedDisjointPaths` composes the reduction from SAT to graph 3-coloring
in `CSLibExt.Complexity.NPComplete.GraphColoring.Hardness` with a reduction from 3-coloring to
disjoint paths along a directed line.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DirectedDisjointPaths

open BitstringEncoding Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding

/-! ### Disjoint paths along a line choose disjoint intervals -/

-- The points `3 * z` form a line. Item `i < I` has the source `3 * i + 1`, which enters the line
-- at `x` for `(i, x) ∈ A`, and the sink `3 * i + 2`, reached from `y` for `(i, y) ∈ B`.
private def line (L I : ℕ) (A B : List (ℕ × ℕ)) : DirectedDisjointPathsInstance :=
  (3 * (L + I + 1),
    (List.range L).map (fun z => (3 * z, 3 * z + 3)) ++
      (A.map (fun p => (3 * p.1 + 1, 3 * p.2)) ++ B.map fun p => (3 * p.2, 3 * p.1 + 2)),
    (List.range I).map fun i => (3 * i + 1, 3 * i + 2))

-- The items `i < I` have pairwise disjoint intervals, each from an entry to an exit of the item.
private def DisjointIntervals (I : ℕ) (A B : List (ℕ × ℕ)) : Prop :=
  ∃ x y : ℕ → ℕ, (∀ i < I, (i, x i) ∈ A ∧ (i, y i) ∈ B ∧ x i ≤ y i) ∧
    ∀ i < I, ∀ j < I, i ≠ j → Disjoint (Finset.Icc (x i) (y i)) (Finset.Icc (x j) (y j))

variable {L I : ℕ} {A B : List (ℕ × ℕ)}

private theorem getD_tabulate {α : Type} (f : ℕ → α) {n j : ℕ} (h : j < n) (d : α) :
    ((List.range n).map f).getD j d = f j := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem mem_arcs {u v : ℕ} : (u, v) ∈ (line L I A B).2.1 ↔
    (∃ z < L, u = 3 * z ∧ v = 3 * z + 3) ∨ (∃ i x, (i, x) ∈ A ∧ u = 3 * i + 1 ∧ v = 3 * x) ∨
      ∃ i y, (i, y) ∈ B ∧ u = 3 * y ∧ v = 3 * i + 2 := by
  simp [line, eq_comm]

private theorem line_wellFormed (hA : A.Nodup) (hB : B.Nodup)
    (hA' : ∀ p ∈ A, p.1 < I ∧ p.2 < L) (hB' : ∀ p ∈ B, p.1 < I ∧ p.2 < L) :
    WellFormed (line L I A B) := by
  refine ⟨?_, fun e he => ?_, by simp [line]; omega⟩
  · refine List.nodup_append.2 ⟨List.nodup_range.map ?_,
      List.nodup_append.2 ⟨hA.map ?_, hB.map ?_, ?_⟩, ?_⟩ <;> grind [Function.Injective]
  · rcases mem_arcs.1 he with h | h | h <;> grind [line]

-- A walk from the source of `i` visits an interval of the line that starts at an entry of `i`,
-- and may then stop at a sink.
private theorem visited {l : List ℕ} {i : ℕ} (hs : l.getD 0 0 = 3 * i + 1)
    (hl : ∀ j, j + 1 < l.length → DAdj (line L I A B).2.1 (l.getD j 0) (l.getD (j + 1) 0))
    (j : ℕ) (hj : j < l.length) : l.getD j 0 = 3 * i + 1 ∨
      ∃ x y, (i, x) ∈ A ∧ x ≤ y ∧ (∀ z ∈ Finset.Icc x y, 3 * z ∈ l) ∧
        (l.getD j 0 = 3 * y ∨ ∃ i', (i', y) ∈ B ∧ l.getD j 0 = 3 * i' + 2) := by
  induction j with
  | zero => exact .inl hs
  | succ j ih =>
    have harc := mem_arcs.1 (List.contains_iff_mem.1 (hl j hj))
    have hmem : l.getD (j + 1) 0 ∈ l := by
      rw [List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem _
    specialize ih (by omega)
    clear hs hl hj
    rcases harc with ⟨z, -, hu, hv⟩ | ⟨i', x, hx, hu, hv⟩ | ⟨i', y, hy, hu, hv⟩ <;>
    rcases ih with ih | ⟨x', y', hx', hxy, hin, ih | ⟨i'', -, ih⟩⟩ <;> try omega
    · exact .inr ⟨x', y' + 1, hx', by omega, by grind, .inl (by omega)⟩
    · exact .inr ⟨x, x, by grind, le_rfl, by grind, .inl hv⟩
    · exact .inr ⟨x', y', hx', hxy, hin, .inr ⟨i', by grind, hv⟩⟩

private theorem intervals_of_feasible
    (h : DirectedDisjointPathsFeasible (line L I A B)) : DisjointIntervals I A B := by
  obtain ⟨paths, -, hp, hd⟩ := h
  rw [show (line L I A B).2.2.length = I by simp [line]] at hp hd
  have key : ∀ i < I, ∃ x y, (i, x) ∈ A ∧ (i, y) ∈ B ∧ x ≤ y ∧
      ∀ z ∈ Finset.Icc x y, 3 * z < 3 * (L + I + 1) ∧ 3 * z ∈ paths.getD i [] := by
    intro i hi
    obtain ⟨-, hlen, hs, ht, hb, hl⟩ := hp i hi
    rw [show (line L I A B).2.2.getD i (0, 0) = (3 * i + 1, 3 * i + 2) from
      getD_tabulate _ hi _] at hs ht
    rcases visited hs hl _ (Nat.sub_lt hlen Nat.one_pos) with
      h | ⟨x, y, hx, hxy, hin, h | ⟨i', hy, h⟩⟩ <;> try omega
    obtain rfl : i' = i := by omega
    exact ⟨x, y, hx, hy, hxy, fun z hz => ⟨hb _ (hin z hz), hin z hz⟩⟩
  choose! x y hx hy hxy hin using key
  exact ⟨x, y, fun i hi => ⟨hx i hi, hy i hi, hxy i hi⟩, fun i hi j hj hij =>
    Finset.disjoint_left.2 fun z hz hz' =>
      hd i hi j hj hij _ (hin i hi z hz).1 (hin i hi z hz).2 (hin j hj z hz').2⟩

private theorem feasible_of_intervals (hB : ∀ p ∈ B, p.1 < I ∧ p.2 < L)
    (h : DisjointIntervals I A B) : DirectedDisjointPathsFeasible (line L I A B) := by
  obtain ⟨x, y, hxy, hd⟩ := h
  let step (i j : ℕ) : ℕ :=
    if j = 0 then 3 * i + 1 else if j = y i - x i + 2 then 3 * i + 2 else 3 * (x i + j - 1)
  let path (i : ℕ) : List ℕ := (List.range (y i - x i + 3)).map (step i)
  refine ⟨(List.range I).map path, by simp [line], ?_⟩
  rw [show (line L I A B).2.2.length = I by simp [line]]
  refine ⟨fun i hi => ?_, fun i hi j hj hij v _ => ?_⟩
  · obtain ⟨hx, hy, hle⟩ := hxy i hi
    have hL := (hB _ hy).2
    have len : (path i).length = y i - x i + 3 := by simp [path]
    have get (j : ℕ) (hj : j < y i - x i + 3) : (path i).getD j 0 = step i j :=
      getD_tabulate _ hj _
    rw [getD_tabulate path hi, show (line L I A B).2.2.getD i (0, 0) = (3 * i + 1, 3 * i + 2) from
      getD_tabulate _ hi _, len, get 0 (by omega), get _ (by omega)]
    refine ⟨List.nodup_range.map_on (by grind), by omega, by simp [step], by simp [step], ?_,
      fun j hj => ?_⟩
    · simp only [path, List.mem_map, List.mem_range]
      grind [line]
    · rw [get j (by omega), get (j + 1) hj, DAdj, List.contains_iff_mem, mem_arcs]
      by_cases h0 : j = 0
      · exact .inr (.inl ⟨i, x i, hx, by grind, by grind⟩)
      · by_cases h1 : j = y i - x i + 1
        · exact .inr (.inr ⟨i, y i, hy, by grind, by grind⟩)
        · exact .inl ⟨x i + j - 1, by omega, by grind, by grind⟩
  · rw [getD_tabulate path hi, getD_tabulate path hj]
    simp only [path, List.mem_map, List.mem_range]
    rintro ⟨a, ha, rfl⟩ ⟨b, hb, h⟩
    have hz := Finset.disjoint_left.1 (hd i hi j hj hij)
    specialize @hz (x i + a - 1)
    simp only [Finset.mem_Icc] at hz
    grind

/-! ### Disjoint intervals choose colors without conflicts -/

-- Track `a` consists of the points `a * M + r` with `r < M`. Item `v < N` stops at the points `r`
-- of its tracks `3 * v`, `3 * v + 1` and `3 * v + 2`. Item `N + k` stops at the points `k` of the
-- two tracks that form the entry `k` of `T`.
private def stops (N M r : ℕ) (T : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range (3 * N)).map (fun a => (a / 3, a * M + r)) ++
    T.zipIdx.flatMap fun q => [(N + q.2, q.1.1 * M + q.2), (N + q.2, q.1.2 * M + q.2)]

-- The track `3 * v + d` is used by a coloring that gives the color `d` to `v`.
private def Uses (c : ℕ → Fin 3) (a : ℕ) : Prop := ∃ v, a = 3 * v + c v

variable {N M r : ℕ} {T : List (ℕ × ℕ)}

private theorem mem_stops {i x : ℕ} : (i, x) ∈ stops N M r T ↔
    (∃ a < 3 * N, i = a / 3 ∧ x = a * M + r) ∨
      ∃ a b k, T[k]? = some (a, b) ∧ i = N + k ∧ (x = a * M + k ∨ x = b * M + k) := by
  simp [stops, List.mem_zipIdx_iff_getElem?, and_or_left, eq_comm]

private theorem point_lt {a b r : ℕ} (ha : a < b) (hr : r < M) : a * M + r < b * M :=
  calc a * M + r < (a + 1) * M := by rw [Nat.succ_mul]; omega
    _ ≤ b * M := Nat.mul_le_mul_right _ ha

private theorem point_inj {a b r s : ℕ} (hr : r < M) (hs : s < M)
    (h : a * M + r = b * M + s) : a = b ∧ r = s := by
  rcases Nat.lt_trichotomy a b with hab | rfl | hab
  · have := point_lt hab hr
    omega
  · omega
  · have := point_lt hab hs
    omega

private theorem stops_nodup (hM : T.length < M)
    (hT : ∀ q ∈ T, q.1 < 3 * N ∧ q.2 < 3 * N ∧ q.1 ≠ q.2) : (stops N M r T).Nodup := by
  have h0 : 0 < M := by omega
  refine List.nodup_append.2 ⟨List.nodup_range.map fun a b h => ?_, List.nodup_flatMap.2 ⟨?_, ?_⟩,
    by grind⟩
  · simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h
    exact Nat.eq_of_mul_eq_mul_right h0 h.2
  · rintro ⟨q, k⟩ hq
    simpa [h0.ne'] using (hT q (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hq))).2.2
  · exact (List.pairwise_map.1 (List.nodup_zipIdx_map_snd T)).imp fun h => by
      simp [Function.onFun, Ne.symm h]

private theorem stops_bound (hM : T.length < M)
    (hT : ∀ q ∈ T, q.1 < 3 * N ∧ q.2 < 3 * N ∧ q.1 ≠ q.2) (hr : r < M) :
    ∀ p ∈ stops N M r T, p.1 < N + T.length ∧ p.2 < 3 * N * M := by
  rintro ⟨i, x⟩ h
  rcases mem_stops.1 h with ⟨a, ha, rfl, rfl⟩ | ⟨a, b, k, hq, rfl, hx⟩
  · exact ⟨by omega, point_lt ha hr⟩
  · have hk : k < T.length := (List.getElem?_eq_some_iff.1 hq).1
    obtain ⟨ha, hb, -⟩ := hT _ (List.mem_of_getElem? hq)
    refine ⟨by omega, ?_⟩
    rcases hx with rfl | rfl
    exacts [point_lt ha (by omega), point_lt hb (by omega)]

private theorem coloring_of_intervals (hM : T.length < M)
    (hT : ∀ q ∈ T, q.1 < 3 * N ∧ q.2 < 3 * N ∧ q.1 ≠ q.2)
    (h : DisjointIntervals (N + T.length) (stops N M 0 T) (stops N M (M - 1) T)) :
    ∃ c, ∀ q ∈ T, ¬ (Uses c q.1 ∧ Uses c q.2) := by
  obtain ⟨x, y, hxy, hd⟩ := h
  -- The interval of a vertex contains one of its three tracks.
  have pick : ∀ v < N, ∃ c : Fin 3, ∀ k < M, (3 * v + c) * M + k ∈ Finset.Icc (x v) (y v) := by
    intro v hv
    obtain ⟨hx, hy, hle⟩ := hxy v (by omega)
    obtain ⟨a, -, ha, hx⟩ := (mem_stops.1 hx).resolve_right (by grind)
    obtain ⟨b, -, hb, hy⟩ := (mem_stops.1 hy).resolve_right (by grind)
    have hab : a ≤ b := by
      by_contra h
      have := point_lt (show b < a by omega) (show M - 1 < M by omega)
      omega
    have := Nat.mul_le_mul_right M hab
    refine ⟨⟨a % 3, by omega⟩, fun k hk => ?_⟩
    rw [show 3 * v + a % 3 = a by omega, Finset.mem_Icc]
    omega
  choose! c hc using pick
  refine ⟨c, ?_⟩
  rintro ⟨_, _⟩ hq ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hq
  have hkT : k < T.length := (List.getElem?_eq_some_iff.1 hk).1
  obtain ⟨hu, hv, -⟩ := hT _ hq
  obtain ⟨hx, -, hle⟩ := hxy (N + k) (by omega)
  have free (v : ℕ) (hv : v < N) : x (N + k) ∉ Finset.Icc (x v) (y v) :=
    Finset.disjoint_left.1 (hd (N + k) (by omega) v (by omega) (by omega))
      (Finset.left_mem_Icc.2 hle)
  obtain ⟨a, b, k', hk', h, hx⟩ := (mem_stops.1 hx).resolve_left (by grind)
  obtain rfl : k = k' := by omega
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hk.symm.trans hk'))
  rcases hx with hx | hx
  · exact free u (by omega) (hx ▸ hc u (by omega) k (by omega))
  · exact free v (by omega) (hx ▸ hc v (by omega) k (by omega))

private theorem intervals_of_coloring (hM : T.length < M) {c : ℕ → Fin 3}
    (hc : ∀ q ∈ T, ¬ (Uses c q.1 ∧ Uses c q.2)) :
    DisjointIntervals (N + T.length) (stops N M 0 T) (stops N M (M - 1) T) := by
  -- A vertex takes the track of its color, a conflict takes one point of an unused track.
  have pick : ∀ i < N + T.length, ∃ t r s, r ≤ s ∧ s < M ∧ (i, t * M + r) ∈ stops N M 0 T ∧
      (i, t * M + s) ∈ stops N M (M - 1) T ∧
        (i < N ∧ t = 3 * i + c i ∨ ¬ Uses c t ∧ i = N + r ∧ r = s) := by
    intro i hi
    by_cases h : i < N
    · have (r : ℕ) : (i, (3 * i + c i) * M + r) ∈ stops N M r T :=
        mem_stops.2 (.inl ⟨3 * i + c i, by omega, by omega, rfl⟩)
      exact ⟨_, _, _, Nat.zero_le _, by omega, this 0, this (M - 1), .inl ⟨h, rfl⟩⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      have hk : k < T.length := by omega
      have hq := List.getElem?_eq_getElem hk
      have use {t : ℕ} (ht : t = T[k].1 ∨ t = T[k].2) (r : ℕ) :
          (N + k, t * M + k) ∈ stops N M r T :=
        mem_stops.2 (.inr ⟨_, _, k, hq, rfl, by grind⟩)
      rcases not_and_or.1 (hc T[k] (List.getElem_mem hk)) with h | h
      · exact ⟨_, k, k, le_rfl, by omega, use (.inl rfl) _, use (.inl rfl) _, .inr ⟨h, rfl, rfl⟩⟩
      · exact ⟨_, k, k, le_rfl, by omega, use (.inr rfl) _, use (.inr rfl) _, .inr ⟨h, rfl, rfl⟩⟩
  choose! t r s hrs hs hA hB ht using pick
  refine ⟨fun i => t i * M + r i, fun i => t i * M + s i, fun i hi =>
    ⟨hA i hi, hB i hi, Nat.add_le_add_left (hrs i hi) _⟩, fun i hi j hj hij =>
      Finset.disjoint_left.2 fun z hz hz' => ?_⟩
  simp only [Finset.mem_Icc] at hz hz'
  have := hs i hi
  have := hs j hj
  obtain ⟨h₁, h₂⟩ := point_inj (M := M) (a := t i) (b := t j) (r := z - t i * M)
    (s := z - t j * M) (by omega) (by omega) (by omega)
  rcases ht i hi with ⟨-, h⟩ | ⟨h, hi', hr⟩ <;> rcases ht j hj with ⟨-, h'⟩ | ⟨h', hj', hr'⟩
  · omega
  · exact h' ⟨i, by omega⟩
  · exact h ⟨j, by omega⟩
  · omega

/-! ### The reduction on bit strings -/

-- A list of conflicting pairs of tracks, with a bit string that only bounds the number of vertices
-- so that they can be enumerated in polynomial time.
private abbrev Input := List Bool × List (ℕ × ℕ)

private def network (p : Input) : DirectedDisjointPathsInstance :=
  let N := 2 * p.1.length
  let M := p.2.length + 1
  line (3 * N * M) (N + p.2.length) (stops N M 0 p.2) (stops N M p.2.length p.2)

private theorem network_correct {x : List Bool}
    (hT : ∀ q ∈ T, q.1 < 3 * (2 * x.length) ∧ q.2 < 3 * (2 * x.length) ∧ q.1 ≠ q.2) :
    directedDisjointPathsDec (bitEncode (network (x, T))) = true ↔
      ∃ c, ∀ q ∈ T, ¬ (Uses c q.1 ∧ Uses c q.2) := by
  have hM := Nat.lt_succ_self T.length
  have hB := stops_bound hM hT hM
  have hw : WellFormed (network (x, T)) := line_wellFormed (stops_nodup hM hT) (stops_nodup hM hT)
    (stops_bound hM hT (Nat.succ_pos _)) hB
  simp only [directedDisjointPathsDec, bitDecode_bitEncode, decide_eq_true_eq, hw, true_and]
  exact ⟨fun h => coloring_of_intervals hM hT (intervals_of_feasible h), fun ⟨_, hc⟩ =>
    feasible_of_intervals hB (intervals_of_coloring hM hc)⟩

-- An edge forbids the use of the same color at its two ends.
private def conflicts (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  es.flatMap fun e => (List.range 3).map fun d => (3 * e.1 + d, 3 * e.2 + d)

private theorem mem_conflicts {es : List (ℕ × ℕ)} {q : ℕ × ℕ} :
    q ∈ conflicts es ↔ ∃ e ∈ es, ∃ d < 3, q = (3 * e.1 + d, 3 * e.2 + d) := by
  simp [conflicts, eq_comm]

private theorem colProper_iff {es : List (ℕ × ℕ)} {c : ℕ → Fin 3} :
    (∀ q ∈ conflicts es, ¬ (Uses c q.1 ∧ Uses c q.2)) ↔ ColProper c es := by
  constructor
  · intro h e he hc
    exact h _ (mem_conflicts.2 ⟨e, he, c e.1, (c e.1).isLt, rfl⟩) ⟨⟨_, rfl⟩, ⟨e.2, by rw [← hc]⟩⟩
  · rintro h _ hq ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    obtain ⟨e, he, d, hd, rfl⟩ := mem_conflicts.1 hq
    obtain rfl : e.1 = u := by omega
    obtain rfl : e.2 = v := by omega
    exact h e he (Fin.ext (by omega))

open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyPack)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open PolyRaw (pair fst snd snd_fst snd_snd natAdd natMul natDiv const cons singleton append
  listMap listFlatMap listFlatMapIdx)

private theorem poly_conflicts : PolyRaw conflicts :=
  listFlatMap (f := fun (_ : List (ℕ × ℕ)) (e : ℕ × ℕ) =>
      (List.range 3).map fun d => (3 * e.1 + d, 3 * e.2 + d)) PolyRaw.id
    (listMap (f := fun (q : List (ℕ × ℕ) × ℕ × ℕ) d => (3 * q.2.1 + d, 3 * q.2.2 + d))
      (const (List.range 3)) (pair (natAdd (natMul (const 3) (fst.comp snd_fst)) snd)
        (natAdd (natMul (const 3) (fst.comp snd_snd)) snd)))

private theorem poly_network : PolyRaw network := by
  have hN : PolyRaw fun p : Input => 2 * p.1.length := natMul (const 2) (fst.comp PolyRaw.length)
  have hm : PolyRaw fun p : Input => p.2.length := snd.comp PolyRaw.length
  have hM : PolyRaw fun p : Input => p.2.length + 1 := hm.comp PolyRaw.succ
  have hV := natMul (const 3) hN
  have hL := natMul hV hM
  have range {g : Input → ℕ} (hg : PolyRaw g)
      (h : ∀ p, g p ≤ 3 * (2 * p.1.length) * (p.2.length + 1) + p.2.length) :
      PolyRaw fun p => List.range (g p) := by
    refine PolyRaw.range hg (.C 3 * .X * (.X + 1) + .X) fun p => (h p).trans ?_
    have h₁ := PolyRaw.length_le_encode_list p.1
    have h₂ := PolyRaw.length_le_encode_list p.2
    simp only [PolyRaw.encode_prod, List.length_append, length_delimit, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hS {r : Input → ℕ} (hr : PolyRaw r) :
      PolyRaw fun p => stops (2 * p.1.length) (p.2.length + 1) (r p) p.2 := by
    refine append (listMap (f := fun (p : Input) a => (a / 3, a * (p.2.length + 1) + r p))
      (range hV fun p => by nlinarith) ?_) (listFlatMapIdx (f := fun (p : Input) q =>
        [(2 * p.1.length + q.2, q.1.1 * (p.2.length + 1) + q.2),
          (2 * p.1.length + q.2, q.1.2 * (p.2.length + 1) + q.2)]) snd ?_)
    · exact pair (natDiv snd (const 3)) (natAdd (natMul snd (fst.comp hM)) (fst.comp hr))
    · have stop {f : ℕ × ℕ → ℕ} (hf : PolyRaw f) : PolyRaw fun w : Input × (ℕ × ℕ) × ℕ =>
          (2 * w.1.1.length + w.2.2, f w.2.1 * (w.1.2.length + 1) + w.2.2) :=
        pair (natAdd (fst.comp hN) snd_snd)
          (natAdd (natMul (snd_fst.comp hf) (fst.comp hM)) snd_snd)
      exact cons (stop fst) (singleton (stop snd))
  have h₀ : PolyRaw fun n : ℕ => 3 * n := natMul (const 3) PolyRaw.id
  have h₁ : PolyRaw fun n : ℕ => 3 * n + 1 := natAdd h₀ (const 1)
  have h₂ : PolyRaw fun n : ℕ => 3 * n + 2 := natAdd h₀ (const 2)
  have hI := natAdd hN hm
  refine pair ((natAdd (natAdd hL hI) (const 1)).comp h₀) (pair (append ?_ (append ?_ ?_)) ?_)
  · exact listMap (f := fun (_ : Input) z => (3 * z, 3 * z + 3))
      (range hL fun p => Nat.le_add_right _ _) (snd.comp (pair h₀ (natAdd h₀ (const 3))))
  · exact listMap (f := fun (_ : Input) (p : ℕ × ℕ) => (3 * p.1 + 1, 3 * p.2)) (hS (const 0))
      (snd.comp (pair (fst.comp h₁) (snd.comp h₀)))
  · exact listMap (f := fun (_ : Input) (p : ℕ × ℕ) => (3 * p.2, 3 * p.1 + 2)) (hS hm)
      (snd.comp (pair (snd.comp h₀) (fst.comp h₂)))
  · exact listMap (f := fun (_ : Input) i => (3 * i + 1, 3 * i + 2))
      (range hI fun p => by nlinarith) (snd.comp (pair h₁ h₂))

open GraphColoring.Hardness GraphColoring.Transducer in
/-- **SAT reduces to DIRECTED DISJOINT PATHS.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), DISJOINT PATHS; S. Fortune, J. Hopcroft, and J. Wyllie, "The directed
subgraph homeomorphism problem" (1980). -/
public theorem satDec_polyManyOneRed_directedDisjointPaths :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec directedDisjointPathsDec := by
  -- From a bit string and a graph to the network of its conflicts.
  have hF : PolyRaw fun p : List Bool × GraphColoring.GraphColoringInstance =>
      network (p.1, conflicts p.2.2.1) :=
    (pair fst ((snd.comp snd_fst).comp poly_conflicts)).comp poly_network
  obtain ⟨F, hF, henc⟩ := hF
  refine ⟨_, (isPolyTime_reduceCol.comp (polyPack polyEncode isPolyTime_convF)).comp hF,
    fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hg : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => by
      obtain ⟨h₁, h₂, h₃, -⟩ := (wellFormed_target hr).2 e he
      exact ⟨h₁, h₂, h₃⟩
  have size : n + 3 * es.length ≤ 2 * (encodeE n es).length := by
    have h (l : List (ℕ × ℕ)) : 2 * l.length ≤ (edgeBits l).length := by
      induction l with
      | nil => simp
      | cons e l ih =>
        simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
        omega
    have := h es
    simp only [encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
    omega
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx, convF_encodeE]
  change _ = directedDisjointPathsDec (F (bitEncode (encodeE n es, target n es)))
  rw [henc, Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr, ← colorable_target_iff hb,
    network_correct]
  · exact (colorable_iff_exists_colProper hg).trans (exists_congr fun c => colProper_iff.symm)
  · intro q hq
    obtain ⟨e, he, d, hd, rfl⟩ := mem_conflicts.1 hq
    have := hg e he
    dsimp only
    omega

end MetaMathlibExt.Complexity.NPComplete.DirectedDisjointPaths
