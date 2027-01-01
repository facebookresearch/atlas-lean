/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedKDefs
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.FinRange

/-!
# NP membership for edge-disjoint paths of length at most four

`maximumLengthBoundedEdgeDisjointPathsFour_mem_NP` uses one row of internal vertices per
walk. The first edges bound the row count. Removing cycles preserves edge disjointness.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFour

open MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedK

section Helpers

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MaximumLengthBoundedDisjointPaths
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameCount StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.Karp (edgeGraph)
open MinimumEquivalentDigraph (arcOkRaw arcOkRaw_eq arcOk polyArcOkRaw)

private abbrev Bits := List Bool
private abbrev Arcs := List (ℕ × ℕ)

private def undirected (e : ℕ × ℕ) := s(e.1, e.2)

private def route (t : ℕ) : ℕ → List ℕ → List (Sym2 ℕ)
  | u, [] => [s(u, t)]
  | u, v :: vs => s(u, v) :: route t v vs

private lemma initial (s t : ℕ) (vs : List ℕ) : s(s, vs.headD t) ∈ route t s vs := by
  cases vs <;> simp [route]

variable {n s t j : ℕ} {E : List (ℕ × ℕ)} {x w : List Bool}

private lemma readWalk {a b : Fin n} (p : (edgeGraph n E).Walk a b) (hp : ¬ p.Nil) :
    ∃ vs : List ℕ, vs.length + 1 = p.length ∧ (∀ v ∈ vs, v < n) ∧
      route b a vs = p.edges.map (Sym2.map Fin.val) ∧ route b a vs ⊆ E.map undirected := by
  induction p with
  | nil => exact absurd .nil hp
  | @cons u v z huv q ih =>
    have h : s(u.val, v.val) ∈ E.map undirected := by
      rcases ((SimpleGraph.fromRel_adj _ _ _).mp huv).2 with h | h
      · exact List.mem_map.mpr ⟨_, h, rfl⟩
      · exact List.mem_map.mpr ⟨_, h, Sym2.eq_swap⟩
    by_cases hq : q.Nil
    · cases hq
      exact ⟨[], rfl, by simp, rfl, by simpa [route] using h⟩
    obtain ⟨vs, hl, hv, he, hs⟩ := ih hq
    refine ⟨v.val :: vs, by simp [hl],
      by simpa only [List.forall_mem_cons] using And.intro v.isLt hv, ?_, ?_⟩
    · rw [route, he, SimpleGraph.Walk.edges_cons, List.map_cons]
      rfl
    · exact List.cons_subset.mpr ⟨h, hs⟩

private lemma assemble (hw : WellFormed (n, E, s, t, j, 4)) {a b : Fin n}
    (vs : List ℕ) (h : route b a vs ⊆ E.map undirected) :
    ∃ p : (edgeGraph n E).Walk a b, p.length = vs.length + 1 ∧
      p.edges.map (Sym2.map Fin.val) = route b a vs := by
  have link (u : Fin n) (v : ℕ) (he : s(u.val, v) ∈ E.map undirected) :
      ∃ hv : v < n, (edgeGraph n E).Adj u ⟨v, hv⟩ := by
    obtain ⟨⟨c,d⟩, hm, eq⟩ := List.mem_map.mp he
    obtain ⟨hc, hd, hne, -⟩ := hw.1.2 _ hm
    change s(c, d) = s(u.val, v) at eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hd, (SimpleGraph.fromRel_adj _ _ _).mpr
        ⟨fun e => hne (congrArg Fin.val e), Or.inl hm⟩⟩
    · exact ⟨hc, (SimpleGraph.fromRel_adj _ _ _).mpr
        ⟨fun e => hne (congrArg Fin.val e.symm), Or.inr hm⟩⟩
  induction vs generalizing a with
  | nil =>
    obtain ⟨_, hab⟩ := link a b (h (initial _ _ []))
    exact ⟨.cons hab .nil, rfl, rfl⟩
  | cons v vs ih =>
    rw [route, List.cons_subset] at h
    obtain ⟨hv, hav⟩ := link a v h.1
    obtain ⟨q, hl, he⟩ := ih (a := ⟨v, hv⟩) h.2
    exact ⟨.cons hav q, by simp [hl], by rw [SimpleGraph.Walk.edges_cons, List.map_cons, he]; rfl⟩

private def interior (p : Bits) := ((undelimitBlocks p).getD []).map decodeNat

private def track (s t : ℕ) (p : Bits) := route t s (interior p)

private def Good (E : Arcs) (s t j : ℕ) (rows : List Bits) : Prop :=
  rows.length = j ∧ rows.Nodup ∧
  (∀ p ∈ rows, (undelimitBlocks p).isSome = true ∧ (interior p).length ≤ 3 ∧
    track s t p ⊆ E.map undirected) ∧
  ∀ p ∈ rows, ∀ q ∈ rows, p ≠ q → List.Disjoint (track s t p) (track s t q)

private lemma recover (hw : WellFormed (n, E, s, t, j, 4)) {rows : List Bits}
    (h : Good E s t j rows) : EdgeDisjointFeasible (n, E, s, t, j, 4) := by
  obtain ⟨rfl, hn, hv, hd⟩ := h
  choose walk len edges using fun p hp =>
    assemble hw (a := ⟨s, hw.2.1⟩) (b := ⟨t, hw.2.2.1⟩) (interior p) (hv p hp).2.2
  refine ⟨hw.2.1, hw.2.2.1, fun i => (walk _ (rows.get_mem i)).toPath, ?_, ?_⟩
  · have used (i : Fin rows.length) {e : Sym2 (Fin n)}
        (he : e ∈ (walk _ (rows.get_mem i)).toPath.val.edges) :
        Sym2.map Fin.val e ∈ track s t (rows.get i) := by
      unfold track
      rw [← edges _ (rows.get_mem i)]
      exact List.mem_map_of_mem (SimpleGraph.Walk.edges_toPath_subset_edges _ he)
    intro i k hik e hi hk
    exact hd _ (rows.get_mem i) _ (rows.get_mem k)
      (fun e => hik (List.nodup_iff_injective_get.mp hn e)) (used i hi) (used k hk)
  · intro i
    apply (walk _ (rows.get_mem i)).length_bypass_le_length.trans
    rw [len]
    exact Nat.succ_le_succ (hv _ (rows.get_mem i)).2.1

private lemma encodedRow (vs : List ℕ) :
    (undelimitBlocks (bitEncode vs)).isSome = true ∧ interior (bitEncode vs) = vs := by
  have h := bitDecode_bitEncode vs
  rw [decode_list_nat] at h
  obtain ⟨ps, hp, he⟩ := Option.map_eq_some_iff.mp h
  simp [interior, hp, he]

private def pack (rows : List Bits) := (rows.map delimit).flatten

private lemma produce (hx : bitDecode x = some (n, E, s, t, j))
    (hw : WellFormed (n, E, s, t, j, 4)) (hf : EdgeDisjointFeasible (n, E, s, t, j, 4)) :
    ∃ rows, Good E s t j rows ∧
      (pack rows).length ≤ x.length * (2 * (3 * (2 * x.length + 1)) + 1) := by
  obtain ⟨hs, ht, P, hd, hl⟩ := hf
  have ne : (⟨s, hs⟩ : Fin n) ≠ ⟨t, ht⟩ := fun e => hw.2.2.2.1 (congrArg Fin.val e)
  choose vs len lt eq sub using fun i : Fin j =>
    readWalk (E := E) (P i).val (SimpleGraph.Walk.not_nil_of_ne ne)
  let row := fun i => bitEncode (vs i)
  have tr (i) : track s t (row i) = (P i).val.edges.map (Sym2.map Fin.val) := by
    unfold track row
    rw [(encodedRow _).2]
    exact eq i
  have dis (i k : Fin j) (hne : i ≠ k) : List.Disjoint (track s t (row i)) (track s t (row k)) := by
    rw [tr, tr]
    intro e hi hk
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
    obtain ⟨b, hb, hba⟩ := List.mem_map.mp hk
    exact hd i k hne a ha (Sym2.map.injective Fin.val_injective hba ▸ hb)
  let start := fun i => s(s, (interior (row i)).headD t)
  have inj : Function.Injective start := by
    intro i k h
    by_contra hne
    have hi : start i ∈ track s t (row i) := initial _ _ _
    rw [h] at hi
    exact dis i k hne hi (initial _ _ _)
  have short (i) : (vs i).length ≤ 3 := Nat.le_of_succ_le_succ ((len i).le.trans (hl i))
  refine ⟨List.ofFn row, ⟨List.length_ofFn, List.nodup_ofFn.mpr ?_, ?_, ?_⟩, ?_⟩
  · exact fun i k e => inj (by unfold start; rw [e])
  · rw [List.forall_mem_ofFn_iff]
    intro i
    refine ⟨(encodedRow _).1, ?_⟩
    unfold track row
    rw [(encodedRow _).2]
    exact ⟨short i, sub i⟩
  · simp only [List.forall_mem_ofFn_iff]
    exact fun i k h => dis i k (mt (congrArg row) h)
  · have incl : List.ofFn start ⊆ E.map undirected := by
      intro e he
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
      unfold start row
      rw [(encodedRow _).2]
      exact sub i (initial _ _ _)
    have hj : j ≤ E.length := by
      simpa using ((List.nodup_ofFn.mpr inj).subperm incl).length_le
    obtain ⟨N, r, rfl, hn, hr⟩ := decoded_pair_parts hx
    obtain ⟨R, u, rfl, he, -⟩ := decoded_pair_parts hr
    have hsize := MinimumEquivalentDigraph.size_decodeNat_le N
    rw [Option.some.inj hn] at hsize
    have hcount := hj.trans (decoded_list_length_le he)
    generalize hz : (delimit N ++ (delimit R ++ u)).length = m
    simp only [List.length_append, length_delimit] at hz
    have enc : pack (List.ofFn row) = bitEncode (List.ofFn vs) := by
      change ((List.ofFn row).map delimit).flatten =
        (((List.ofFn vs).map bitEncode).map delimit).flatten
      simp [List.map_ofFn, Function.comp_def, row]
    rw [enc]
    apply (MinimumEquivalentDigraph.length_encode_list_le _ (3 * (2 * m + 1)) ?_).trans
    · exact Nat.mul_le_mul_right _ (by rw [List.length_ofFn]; omega)
    rw [List.forall_mem_ofFn_iff]
    intro i
    exact (list_nat_encode_length_le _ m fun v hv =>
      (Nat.size_le_size (lt i v hv).le).trans (show n.size ≤ m by omega)).trans
        (Nat.mul_le_mul_right _ (short i))

/-! ## Checking individual steps -/

private def hasArc (r a b : Bits) := anyF MinimumEquivalentDigraph.pairEqRaw (delimit a ++ b) r

private lemma hasArc_spec {r : Bits} (hr : bitDecode r = some E) (a b : Bits) :
    hasArc r a b = true ↔ (decodeNat a, decodeNat b) ∈ E := by
  unfold hasArc
  rw [anyF_decode (Q := fun e => decide (e = (decodeNat a, decodeNat b))) hr]
  · simp
  intro p e hp
  obtain ⟨hu, hv⟩ := decode_pair_fields hp
  rw [Bool.eq_iff_iff]
  simp [MinimumEquivalentDigraph.pairEqRaw, Option.some.inj hu, Option.some.inj hv, Prod.ext_iff]

private def adjacent (r a b : Bits) := hasArc r a b || hasArc r b a

private lemma adjacent_spec {r : Bits} (hr : bitDecode r = some E) (a b : Bits) :
    adjacent r a b = true ↔ s(decodeNat a, decodeNat b) ∈ E.map undirected := by
  rw [adjacent, Bool.or_eq_true, hasArc_spec hr, hasArc_spec hr, List.mem_map]
  constructor
  · rintro (h | h)
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, Sym2.eq_swap⟩
  · rintro ⟨⟨u,v⟩, h, eq⟩
    change s(u, v) = s(decodeNat a, decodeNat b) at eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl h
    · exact .inr h

private def source (x : Bits) := firstFrame (afterFrame (afterFrame x))
private def target (x : Bits) := firstFrame (afterFrame (afterFrame (afterFrame x)))
private def graphBits (x : Bits) := firstFrame (afterFrame x)
private def quota (x : Bits) := afterFrame (afterFrame (afterFrame (afterFrame x)))

private def traverse (test : Bits → Bits → Bits → Bool) (x p context : Bits) :=
  all2 test context (delimit (source x) ++ p) (p ++ delimit (target x))

private lemma traverse_spec {p c : Bits} (hp : (undelimitBlocks p).isSome = true)
    {test : Bits → Bits → Bits → Bool} {R : Sym2 ℕ → Prop}
    (h : ∀ u v, test c u v = true ↔ R s(decodeNat u, decodeNat v)) :
    traverse test x p c = true ↔
      ∀ e ∈ track (decodeNat (source x)) (decodeNat (target x)) p, R e := by
  obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp hp
  have aux (a b : Bits) (l : List Bits) :
      ((a :: l).zip (l ++ [b])).all (fun e => test c e.1 e.2) = true ↔
        ∀ e ∈ route (decodeNat b) (decodeNat a) (l.map decodeNat), R e := by
    induction l generalizing a with
    | nil => simp [route, h]
    | cons u l ih =>
      change (test c a u && ((u :: l).zip (l ++ [b])).all _) = true ↔ _
      rw [Bool.and_eq_true, h, ih, List.map_cons, route, List.forall_mem_cons]
  have eq := blocks_decode_sound hps
  unfold traverse track interior
  rw [hps, eq, show delimit (source x) ++ (ps.map delimit).flatten =
    (((source x) :: ps).map delimit).flatten from rfl,
    show (ps.map delimit).flatten ++ delimit (target x) =
      ((ps ++ [target x]).map delimit).flatten by simp, all2_frames]
  simpa only [List.length_cons, List.length_append, List.length_nil, decide_true,
    Bool.true_and, Option.getD_some] using aux (source x) (target x) ps

private def different (key u v : Bits) :=
  !(MinimumEquivalentDigraph.pairEqRaw key (delimit u ++ v) ||
    MinimumEquivalentDigraph.pairEqRaw key (delimit v ++ u))

private def omitEdge (xp u v : Bits) :=
  traverse different (firstFrame xp) (afterFrame xp) (delimit u ++ v)

private def separate (x p q : Bits) := traverse omitEdge x p (delimit x ++ q)

private lemma separate_spec {p q : Bits} (hp : (undelimitBlocks p).isSome = true)
    (hq : (undelimitBlocks q).isSome = true) :
    separate x p q = true ↔ List.Disjoint (track (decodeNat (source x)) (decodeNat (target x)) p)
      (track (decodeNat (source x)) (decodeNat (target x)) q) := by
  unfold separate
  rw [traverse_spec hp (R := fun e => e ∉ track (decodeNat (source x)) (decodeNat (target x)) q)]
  · exact ⟨fun h _ => h _, fun h _ hm => h hm⟩
  intro u v
  simp only [omitEdge, firstFrame_delimit, afterFrame_delimit]
  rw [traverse_spec hq (R := fun e => e ≠ s(decodeNat u, decodeNat v))]
  · exact ⟨fun h hm => h _ hm rfl, fun h _ hm e => h (e ▸ hm)⟩
  intro a b
  simp [different, MinimumEquivalentDigraph.pairEqRaw]
  tauto


private def noRepeat (r : Bits) := countCheck false r [true, true]

private lemma noRepeat_spec {rows : List Bits} (h : undelimitBlocks w = some rows) :
    noRepeat w = true ↔ rows.Nodup := by
  rw [List.nodup_iff_count_eq_one]
  simp only [noRepeat, countCheck, h, List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not,
    List.length_cons, List.length_nil]
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  have := List.count_pos_iff.mpr hp
  omega

private def compareRows (xp q : Bits) :=
  !noRepeat (delimit (afterFrame xp) ++ delimit q) ||
    separate (firstFrame xp) (afterFrame xp) q

private def rowCheck (x p : Bits) :=
  (undelimitBlocks p).isSome && (!frameLt (encodeNat 3) p && traverse adjacent x p (graphBits x))

private def rowTests (x w : Bits) :=
  frameCountEq (quota x) w && (noRepeat w && (allF rowCheck x w &&
    allF (fun xw p => allF compareRows (delimit (firstFrame xw) ++ p) (afterFrame xw))
      (delimit x ++ w) w))

private lemma rowTests_spec {rows : List Bits} (hw : undelimitBlocks w = some rows)
    (he : bitDecode (graphBits x) = some E) :
    rowTests x w = true ↔ Good E (decodeNat (source x)) (decodeNat (target x))
      (decodeNat (quota x)) rows := by
  have check (p : Bits) : rowCheck x p = true ↔ (undelimitBlocks p).isSome = true ∧
      (interior p).length ≤ 3 ∧ track (decodeNat (source x)) (decodeNat (target x)) p ⊆
        E.map undirected := by
    rw [rowCheck, Bool.and_eq_true]
    refine and_congr_right fun hp => ?_
    obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp hp
    rw [Bool.and_eq_true, traverse_spec hp (R := fun e => e ∈ E.map undirected)
      (adjacent_spec he)]
    have three : decodeNat (encodeNat 3) = 3 := Option.some.inj (bitDecode_bitEncode (3 : ℕ))
    simp only [frameLt, hps, three, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      interior, Option.getD_some, List.length_map]
    rfl
  simp only [rowTests, Bool.and_eq_true, frameCountEq, hw, decide_eq_true_eq,
    noRepeat_spec hw, allF, List.all_eq_true, firstFrame_delimit, afterFrame_delimit, check, Good]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hv => ?_
  refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun q =>
    forall_congr' fun hq => ?_
  have two : undelimitBlocks (delimit p ++ delimit q) = some [p, q] := by
    simpa using undelimitBlocks_flatten_delimit [p, q]
  rw [compareRows, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, noRepeat_spec two, separate_spec (hv p hp).1 (hv q hq).1]
  simp [imp_iff_not_or]

private def valid (unique : Bits → Bool) (x : Bits) :=
  let N := firstFrame x
  let R := graphBits x
  unique R && (allF arcOkRaw N R &&
    (allF (fun r e => !hasArc r (afterFrame e) (firstFrame e)) R R &&
    (arcOkRaw N (delimit (source x) ++ target x) &&
    (decide (decodeNat [] < decodeNat (quota x)) &&
    (!decide (decodeNat N < decodeNat (quota x)) &&
    !decide (decodeNat N < decodeNat (encodeNat 4)))))))

private def accept (unique : Bits → Bool) (z : Bits × Bits) :=
  (bitDecode (α := FixedBoundInstance) z.1).isSome &&
    (valid unique z.1 && rowTests z.1 z.2)

private lemma valid_spec {unique : Bits → Bool} (hx : bitDecode x = some (n, E, s, t, j))
    (hu : unique (graphBits x) = true ↔ E.Nodup) :
    valid unique x = true ↔ WellFormed (n, E, s, t, j, 4) := by
  obtain ⟨hn, h₁⟩ := decode_pair_fields hx
  obtain ⟨he, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hs, h₃⟩ := decode_pair_fields h₂
  obtain ⟨ht, hj⟩ := decode_pair_fields h₃
  change bitDecode (graphBits x) = some E at he
  have rev (b : Bits) (e : ℕ × ℕ) (hb : bitDecode b = some e) :
      (!hasArc (graphBits x) (afterFrame b) (firstFrame b)) = decide ((e.2, e.1) ∉ E) := by
    obtain ⟨ha, hc⟩ := decode_pair_fields hb
    rw [Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true, hasArc_spec he, Option.some.inj ha,
      Option.some.inj hc, decide_eq_true_eq]
  unfold valid
  dsimp only
  rw [allF_decode (Q := arcOk (decodeNat (firstFrame x))) he
    (fun _ _ hb => arcOkRaw_eq _ hb),
    allF_decode (Q := fun e => decide ((e.2, e.1) ∉ E)) he rev]
  have four : decodeNat (encodeNat 4) = 4 := Option.some.inj (bitDecode_bitEncode (4 : ℕ))
  simp only [Bool.and_eq_true, hu, List.all_eq_true, arcOk, arcOkRaw, firstFrame_delimit,
    afterFrame_delimit, source, target, quota, Option.some.inj hn, Option.some.inj hs,
    Option.some.inj ht, Option.some.inj hj, four, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, not_lt, WellFormed, Ne, and_assoc]
  change _ ↔ E.Nodup ∧ (∀ e ∈ E, _) ∧ s < n ∧ t < n ∧ ¬s = t ∧ 0 < j ∧ j ≤ n ∧ 0 < 4 ∧ 4 ≤ n
  change E.Nodup ∧ _ ∧ _ ∧ s < n ∧ t < n ∧ ¬s = t ∧ 0 < j ∧ j ≤ n ∧ 4 ≤ n ↔ _
  constructor
  · rintro ⟨nd, h, hr, a, b, c, d, e, f⟩
    exact ⟨nd, fun v hv => ⟨(h v hv).1, (h v hv).2.1, (h v hv).2.2, hr v hv⟩,
      a, b, c, d, e, by decide, f⟩
  · rintro ⟨nd, h, a, b, c, d, e, -, f⟩
    exact ⟨nd, fun v hv => ⟨(h v hv).1, (h v hv).2.1, (h v hv).2.2.1⟩,
      fun v hv => (h v hv).2.2.2, a, b, c, d, e, f⟩


/-! ## Polynomial running time -/

private lemma polyHas {r u v : Bits → Bits} (hr : IsPolyTime r) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun i => hasArc (r i) (u i) (v i) := by
  have left := polyFirstFrame
  have right := polyAfterFrame
  apply polyAnyF (P := MinimumEquivalentDigraph.pairEqRaw) _ (polyPack hu hv) hr
  exact combine Bool.and (polyNatEq (right.comp left) (left.comp left))
    (polyNatEq (right.comp right) (left.comp right))

private lemma polyTraverse {test : Bits → Bits → Bits → Bool}
    {X P C : Bits → Bits} (hx : IsPolyTime X) (hp : IsPolyTime P) (hc : IsPolyTime C)
    (ht : IsPolyTime fun i => test (firstFrame i) (firstFrame (afterFrame i))
      (afterFrame (afterFrame i))) :
    IsPolyTime fun i => traverse test (X i) (P i) (C i) := by
  have tail := (hx.comp polyAfterFrame).comp polyAfterFrame
  have endCode := (tail.comp polyAfterFrame).comp polyFirstFrame
  exact polyAll2 ht hc (polyPack (tail.comp polyFirstFrame) hp)
    (polyAppend hp (endCode.comp polyDelimit))

private lemma polyCompare : IsPolyTime fun i => compareRows (firstFrame i) (afterFrame i) := by
  have l := polyFirstFrame
  have r := polyAfterFrame
  have u := r.comp l
  have v := r.comp r
  have diff : IsPolyTime fun i => different (firstFrame i) (firstFrame (afterFrame i))
      (afterFrame (afterFrame i)) := by
    simp only [different, MinimumEquivalentDigraph.pairEqRaw, firstFrame_delimit,
      afterFrame_delimit]
    exact polyNotB (combine Bool.or
      (combine Bool.and (polyNatEq u (l.comp l)) (polyNatEq v (l.comp r)))
      (combine Bool.and (polyNatEq v (l.comp l)) (polyNatEq u (l.comp r))))
  have omitStep : IsPolyTime fun i => omitEdge (firstFrame i) (firstFrame (afterFrame i))
      (afterFrame (afterFrame i)) :=
    polyTraverse (l.comp l) (l.comp r) (polyPack u v) diff
  have both := polyPack (l.comp r) (r.comp polyDelimit)
  have distinct := (polyPair both (polyConst [true, true])).comp (isPolyTime_countCheck false)
  exact combine Bool.or (polyNotB distinct)
    (polyTraverse (l.comp l) (l.comp r) (polyPack (l.comp l) r) omitStep)

private lemma polyAccept {unique : Bits → Bool} (hu : IsPolyTime unique) :
    IsPolyTime (accept unique) := by
  have l := polyFirstFrame
  have r := polyAfterFrame
  have unbox : IsPolyTime unframeBits := polyBlocks _ _ _
  have input := l.comp unbox
  have witness := r.comp unbox
  have N := input.comp l
  have R := (input.comp r).comp l
  have tail := (input.comp r).comp r
  have J := (tail.comp r).comp r
  have endpoints := polyPack (tail.comp l) ((tail.comp r).comp l)
  have nat := polyDecodable_nat
  have pair := polyDecodable_prod nat nat
  have dec : PolyDecodable FixedBoundInstance :=
    polyDecodable_prod nat
      (polyDecodable_prod (polyDecodable_list pair) (polyDecodable_prod nat pair))
  have bounds := combine Bool.and (polyNatLt (polyConst []) J)
    (combine Bool.and (polyNotB (polyNatLt N J)) (polyNotB (polyNatLt N (polyConst (encodeNat 4)))))
  have reverseTest := polyAllF (P := fun g e => !hasArc g (afterFrame e) (firstFrame e))
    (polyNotB (polyHas l (r.comp r) (r.comp l))) R R
  have goodInput := combine Bool.and (R.comp hu) (combine Bool.and (polyAllF polyArcOkRaw N R)
    (combine Bool.and reverseTest (combine Bool.and
      ((polyPack N endpoints).comp polyArcOkRaw) bounds)))
  have step : IsPolyTime fun i => adjacent (firstFrame i) (firstFrame (afterFrame i))
      (afterFrame (afterFrame i)) :=
    combine Bool.or (polyHas l (r.comp l) (r.comp r)) (polyHas l (r.comp r) (r.comp l))
  have check : IsPolyTime fun i => rowCheck (firstFrame i) (afterFrame i) :=
    combine Bool.and (r.comp polyUndelimitBlocksIsSome)
      (combine Bool.and (polyNotB (polyFrameLt (polyConst (encodeNat 3)) r))
        (polyTraverse l r ((l.comp r).comp l) step))
  have pairs := polyAllF
    (P := fun xw p => allF compareRows (delimit (firstFrame xw) ++ p) (afterFrame xw))
    (polyAllF polyCompare (polyPack (l.comp l) r) (l.comp r)) (polyPack input witness) witness
  have once := (polyPair witness (polyConst [true, true])).comp (isPolyTime_countCheck false)
  have rows := combine Bool.and (polyFrameCountEq J witness)
    (combine Bool.and once (combine Bool.and (polyAllF check input witness) pairs))
  refine polyFromRaw (combine Bool.and (dec _ input) (combine Bool.and goodInput rows)) ?_
  rintro ⟨a,b⟩
  simp only [show bitEncode (a,b) = delimit (bitEncode a) ++ bitEncode b from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

end Helpers

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- **MAXIMUM LENGTH-BOUNDED EDGE-DISJOINT PATHS belongs to NP for `K = 4`.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem maximumLengthBoundedEdgeDisjointPathsFour_mem_NP :
    fixedBoundDec 4 ∈ Cslib.Complexity.NP
    := by
  classical
  obtain ⟨unique, hu, spec⟩ := MinimumEquivalentDigraph.exists_polyNodupPairs
  open Polynomial in
    refine ⟨X * (2 * (3 * (2 * X + 1)) + 1), accept unique, polyAccept hu, fun x => ?_⟩
  cases hx : bitDecode (α := FixedBoundInstance) x with
  | none => simp [fixedBoundDec, accept, hx]
  | some i =>
    obtain ⟨n, E, s, t, j⟩ := i
    obtain ⟨he, tail⟩ := decode_pair_fields (decode_pair_fields hx).2
    obtain ⟨hs, rest⟩ := decode_pair_fields tail
    obtain ⟨ht, hj⟩ := decode_pair_fields rest
    have rows (w ps) (hw : undelimitBlocks w = some ps) :
        rowTests x w = true ↔ Good E s t j ps := by
      rw [rowTests_spec (x := x) hw he]
      simp only [source, target, quota, Option.some.inj hs, Option.some.inj ht, Option.some.inj hj]
    simp only [fixedBoundDec, hx, decide_eq_true_eq, withBound, accept, Option.isSome_some,
      Bool.true_and, Bool.and_eq_true, valid_spec hx (spec _ _ he)]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨ps, good, bound⟩ := produce hx hw hf
      exact ⟨pack ps, by simpa using bound, hw,
        (rows _ ps (undelimitBlocks_flatten_delimit ps)).mpr good⟩
    · rintro ⟨w, -, hw, test⟩
      cases h : undelimitBlocks w with
      | none => simp [rowTests, frameCountEq, h] at test
      | some ps => exact ⟨hw, recover hw ((rows w ps h).mp test)⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFour
