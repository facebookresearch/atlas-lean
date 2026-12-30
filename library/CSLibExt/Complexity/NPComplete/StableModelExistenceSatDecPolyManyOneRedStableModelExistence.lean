/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.StableModelExistenceDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit

/-!
# SAT reduces to STABLE MODEL EXISTENCE

This module proves `satDec_polyManyOneRed_stableModelExistence` by translating the
repository's SAT-to-three-coloring reduction into a program of negative choice rules.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.StableModelExistence

open Cslib.Logic.LegacyPL (CNF)
open Cslib.Complexity.Karp
open BitstringEncoding ComplexityTheory
open Cslib.Algorithms.SAT

section Helpers

private abbrev Rule := ℕ × List ℕ

private def liftRules (rs : List Rule) : StableModelExistenceInstance :=
  rs.map fun r => (r.1, [], r.2)

private def live (rs : List Rule) (M : Finset ℕ) : Finset ℕ :=
  ((rs.filter fun r => r.2.all fun y => y ∉ M).map Prod.fst).toFinset

private theorem derive_lift (rs : List Rule) (M T : Finset ℕ) :
    Horn.derive (reduct (liftRules rs) M) T = live rs M := by
  ext x
  simp [Horn.mem_derive, reduct, liftRules, live, List.filter_map, List.map_map]

private theorem close_lift (rs : List Rule) (M : Finset ℕ) :
    Horn.close (reduct (liftRules rs) M) ∅ = live rs M := by
  apply Finset.Subset.antisymm
  · apply Horn.close_subset (Finset.empty_subset _)
    rw [derive_lift]
  · rw [← derive_lift rs M (Horn.close (reduct (liftRules rs) M) ∅)]
    exact Horn.derive_close_subset _ _

private theorem mem_live (rs : List Rule) (M : Finset ℕ) (x : ℕ) :
    x ∈ live rs M ↔ ∃ bs, (x, bs) ∈ rs ∧ ∀ y ∈ bs, y ∉ M := by
  simp only [live, List.mem_toFinset, List.mem_map, List.mem_filter, List.all_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, bs⟩, ⟨hr, hb⟩, rfl⟩
    exact ⟨bs, hr, hb⟩
  · rintro ⟨bs, hr, hb⟩
    exact ⟨(x, bs), ⟨hr, hb⟩, rfl⟩

private theorem stable_lift (rs : List Rule) (M : Finset ℕ) :
    IsStableModel (liftRules rs) M ↔
      ∀ x, x ∈ M ↔ ∃ bs, (x, bs) ∈ rs ∧ ∀ y ∈ bs, y ∉ M := by
  simp only [IsStableModel, close_lift, Finset.ext_iff, mem_live]
  exact forall_congr' fun _ => iff_comm

private def atom (x i : ℕ) : ℕ := 2 ^ (3 * x + i)

private theorem atom_pos (x i : ℕ) : 0 < atom x i := by
  exact pow_pos (by decide) _

private theorem atom_inj {x y i j : ℕ} (hi : i < 3) (hj : j < 3)
    (h : atom x i = atom y j) : x = y ∧ i = j := by
  have := (pow_right_strictMono₀ (show (1 : ℕ) < 2 by decide)).injective h
  omega

private def others (x i : ℕ) : List ℕ :=
  ((List.range 3).filter fun j => j ≠ i).map (atom x)

private theorem mem_others (x i z : ℕ) :
    z ∈ others x i ↔ ∃ j, j < 3 ∧ j ≠ i ∧ atom x j = z := by
  simp [others, and_assoc]

private def choices (x : ℕ) : List Rule :=
  (List.range 3).map fun i => (atom x i, others x i)

private def conflicts (e : ℕ × ℕ) : List Rule :=
  (List.range 3).map fun i => (0, 0 :: (others e.1 i ++ others e.2 i))

private def rules (n : ℕ) (es : List (ℕ × ℕ)) : List Rule :=
  (List.range n).flatMap choices ++ es.flatMap conflicts

private theorem mem_rules (n : ℕ) (es : List (ℕ × ℕ)) (r : Rule) :
    r ∈ rules n es ↔
      (∃ x < n, ∃ i < 3, r = (atom x i, others x i)) ∨
      ∃ e ∈ es, ∃ i < 3, r = (0, 0 :: (others e.1 i ++ others e.2 i)) := by
  simp [rules, choices, conflicts, eq_comm]

private theorem stable_no_zero {n : ℕ} {es : List (ℕ × ℕ)} {M : Finset ℕ}
    (h : IsStableModel (liftRules (rules n es)) M) : 0 ∉ M := by
  intro hz
  obtain ⟨bs, hr, hb⟩ := (stable_lift _ _).mp h 0 |>.mp hz
  rcases (mem_rules _ _ _).mp hr with ⟨x, _, i, _, he⟩ | ⟨e, _, i, _, he⟩
  · have he' : 0 = atom x i := congrArg Prod.fst he
    have := atom_pos x i
    omega
  · have he' : bs = 0 :: (others e.1 i ++ others e.2 i) := congrArg Prod.snd he
    exact hb 0 (by simp [he']) hz

private theorem stable_atom {n : ℕ} {es : List (ℕ × ℕ)} {M : Finset ℕ}
    (h : IsStableModel (liftRules (rules n es)) M) (x i : ℕ) (hi : i < 3) :
    atom x i ∈ M ↔ x < n ∧ ∀ j < 3, j ≠ i → atom x j ∉ M := by
  rw [(stable_lift _ _).mp h]
  constructor
  · rintro ⟨bs, hr, hb⟩
    rcases (mem_rules _ _ _).mp hr with ⟨y, hy, j, hj, he⟩ | ⟨e, _, j, _, he⟩
    · have ha := atom_inj hi hj (congrArg Prod.fst he)
      obtain ⟨rfl, rfl⟩ := ha
      have he' : bs = others x i := congrArg Prod.snd he
      refine ⟨hy, fun k hk hki => hb _ ?_⟩
      rw [he']
      exact (mem_others _ _ _).mpr ⟨k, hk, hki, rfl⟩
    · have he' : atom x i = 0 := congrArg Prod.fst he
      have := atom_pos x i
      omega
  · rintro ⟨hx, hb⟩
    refine ⟨others x i, (mem_rules _ _ _).mpr (.inl ⟨x, hx, i, hi, rfl⟩), ?_⟩
    intro y hy
    obtain ⟨j, hj, hji, rfl⟩ := (mem_others _ _ _).mp hy
    exact hb j hj hji

private theorem coloring_of_stable {n : ℕ} {es : List (ℕ × ℕ)} {M : Finset ℕ}
    (h : IsStableModel (liftRules (rules n es)) M)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : ∃ c, ColProper c es := by
  classical
  have pick (x : ℕ) : ∃ i : Fin 3, x < n → atom x i ∈ M := by
    by_cases hx : x < n
    · by_contra! hn
      have no (i : ℕ) (hi : i < 3) : atom x i ∉ M := (hn ⟨i, hi⟩).2
      exact no 0 (by decide) ((stable_atom h x 0 (by decide)).mpr
        ⟨hx, fun i hi _ => no i hi⟩)
    · exact ⟨0, fun hxn => (hx hxn).elim⟩
  choose c hc using pick
  refine ⟨c, fun e he hsame => ?_⟩
  have hu := (stable_atom h e.1 (c e.1) (c e.1).isLt).mp (hc _ (hb e he).1)
  have hv := (stable_atom h e.2 (c e.2) (c e.2).isLt).mp (hc _ (hb e he).2)
  have hz : 0 ∈ M := (stable_lift _ _).mp h 0 |>.mpr
    ⟨0 :: (others e.1 (c e.1) ++ others e.2 (c e.1)),
      (mem_rules _ _ _).mpr (.inr ⟨e, he, c e.1, (c e.1).isLt, rfl⟩), by
        intro y hy
        simp only [List.mem_cons, List.mem_append] at hy
        rcases hy with rfl | hy | hy
        · exact stable_no_zero h
        · obtain ⟨j, hj, hji, rfl⟩ := (mem_others _ _ _).mp hy
          exact hu.2 j hj hji
        · obtain ⟨j, hj, hji, rfl⟩ := (mem_others _ _ _).mp hy
          exact hv.2 j hj (by simpa [hsame] using hji)⟩
  exact stable_no_zero h hz

private theorem stable_of_coloring {n : ℕ} {es : List (ℕ × ℕ)} {c : ℕ → Fin 3}
    (hc : ColProper c es) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    StableModelExistenceFeasible (liftRules (rules n es)) := by
  classical
  let M := (Finset.range n).image fun x => atom x (c x)
  have mem (x i : ℕ) (hi : i < 3) : atom x i ∈ M ↔ x < n ∧ (c x).val = i := by
    simp only [M, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨y, hy, he⟩
      obtain ⟨rfl, hci⟩ := atom_inj (c y).isLt hi he
      exact ⟨hy, hci⟩
    · rintro ⟨hx, hi⟩
      exact ⟨x, hx, by rw [hi]⟩
  refine ⟨M, (stable_lift _ _).mpr fun z => ⟨?_, ?_⟩⟩
  · intro hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have hx' : x < n := Finset.mem_range.mp hx
    refine ⟨others x (c x), (mem_rules _ _ _).mpr
      (.inl ⟨x, hx', c x, (c x).isLt, rfl⟩), ?_⟩
    intro y hy hm
    obtain ⟨j, hj, hji, rfl⟩ := (mem_others _ _ _).mp hy
    exact hji ((mem x j hj).mp hm).2.symm
  · rintro ⟨bs, hr, hbody⟩
    rcases (mem_rules _ _ _).mp hr with ⟨x, hx, i, hi, he⟩ | ⟨e, he, i, hi, hr⟩
    · cases he
      have hci : (c x).val = i := by
        by_contra hn
        exact hbody _ ((mem_others _ _ _).mpr ⟨c x, (c x).isLt, hn, rfl⟩)
          ((mem x (c x) (c x).isLt).mpr ⟨hx, rfl⟩)
      exact (mem x i hi).mpr ⟨hx, hci⟩
    · cases hr
      have h₁ : (c e.1).val = i := by
        by_contra hn
        exact hbody _ (List.mem_cons_of_mem _ (List.mem_append_left _
          ((mem_others _ _ _).mpr ⟨c e.1, (c e.1).isLt, hn, rfl⟩)))
          ((mem _ _ (c e.1).isLt).mpr ⟨(hb e he).1, rfl⟩)
      have h₂ : (c e.2).val = i := by
        by_contra hn
        exact hbody _ (List.mem_cons_of_mem _ (List.mem_append_right _
          ((mem_others _ _ _).mpr ⟨c e.2, (c e.2).isLt, hn, rfl⟩)))
          ((mem _ _ (c e.2).isLt).mpr ⟨(hb e he).2, rfl⟩)
      exact (hc e he (Fin.ext (h₁.trans h₂.symm))).elim

private theorem feasible_coloring (n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    StableModelExistenceFeasible (liftRules (rules n es)) ↔ ∃ c, ColProper c es :=
  ⟨fun ⟨_, h⟩ => coloring_of_stable h hb,
    fun ⟨_, h⟩ => stable_of_coloring h hb⟩

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)

private abbrev Word := List Bool

private def record (e : ℕ × ℕ) : Word :=
  delimit (List.replicate e.1 true) ++ delimit (List.replicate e.2 true)

private def frameStep (q : Fin 3) (b : Bool) : Fin 3 × Word :=
  if q = 0 then (if b then 0 else 1, if b then [true, true] else [false])
  else if q = 1 then (if b then 1 else 2,
    if b then [true, true, true, true] else [true, false])
  else (if b then 2 else 1,
    if b then [true, true, true, true] else [true, false, false])

private def reframe : Word → Word := scan frameStep (fun _ => []) 0

private theorem reframe_second (v : ℕ) (r : Word) :
    scan frameStep (fun _ => []) 2 (List.replicate v true ++ false :: r) =
      delimit (delimit (List.replicate v true)) ++ scan frameStep (fun _ => []) 1 r := by
  induction v with
  | zero => rfl
  | succ v ih => simp [List.replicate_succ, scan, frameStep, delimit, ih]

private theorem reframe_edge (u v : ℕ) (r : Word) :
    scan frameStep (fun _ => []) 1
        (List.replicate u true ++ false :: (List.replicate v true ++ false :: r)) =
      delimit (record (u, v)) ++ scan frameStep (fun _ => []) 1 r := by
  induction u with
  | zero => simp [scan, frameStep, reframe_second, record, delimit]
  | succ u ih => simp [List.replicate_succ, scan, frameStep, record, delimit, ih]

private theorem reframe_edges (es : List (ℕ × ℕ)) :
    scan frameStep (fun _ => []) 1 (edgeBits es) =
      ((es.map record).map delimit).flatten := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simpa only [edgeBits, List.flatMap_cons, List.append_assoc, List.cons_append,
      List.nil_append, List.map_cons, List.flatten_cons] using
      (reframe_edge e.1 e.2 (edgeBits es)).trans (congrArg (delimit (record e) ++ ·) ih)

private theorem reframe_count (n : ℕ) (r : Word) :
    scan frameStep (fun _ => []) 0 (List.replicate n true ++ false :: r) =
      delimit (List.replicate n true) ++ scan frameStep (fun _ => []) 1 r := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, scan, frameStep, delimit, ih]

private theorem reframe_graph (n : ℕ) (es : List (ℕ × ℕ)) :
    reframe (encodeE n es) =
      delimit (List.replicate n true) ++ ((es.map record).map delimit).flatten := by
  rw [reframe, encodeE_eq, reframe_count, reframe_edges]

private theorem atom_code (x i : ℕ) :
    bitEncode (atom x i) = List.replicate (3 * x + i) false ++ [true] :=
  Emit3.encodeNat_two_pow _

private theorem poly_atom {x : Word → Word} (hx : IsPolyTime x) (i : ℕ) :
    IsPolyTime fun s => bitEncode (atom (x s).length i) := by
  have h := polyAppend (hx.comp (polySize (Polynomial.C 3 * Polynomial.X)))
    (polyConst (List.replicate i false ++ [true]))
  simp only [atom_code, List.replicate_add, List.append_assoc]
  refine cast (congrArg IsPolyTime (funext fun s => ?_)) h
  simp

private theorem poly_atoms {x : Word → Word} (hx : IsPolyTime x) (js : List ℕ) :
    IsPolyTime fun s => bitEncode (js.map (atom (x s).length)) := by
  induction js with
  | nil => exact polyConst []
  | cons j js ih => exact polyPack (poly_atom hx j) ih

private theorem poly_others {x : Word → Word} (hx : IsPolyTime x) (i : ℕ) :
    IsPolyTime fun s => bitEncode (others (x s).length i) :=
  poly_atoms hx _

private theorem poly_choices {x : Word → Word} (hx : IsPolyTime x) :
    IsPolyTime fun s => bitEncode (liftRules (choices (x s).length)) := by
  have go (js : List ℕ) : IsPolyTime fun s => bitEncode
      (liftRules (js.map fun i => (atom (x s).length i, others (x s).length i))) := by
    induction js with
    | nil => exact polyConst []
    | cons j js ih =>
      exact polyPack (polyPack (poly_atom hx j) (polyPack (polyConst [])
        (poly_others hx j))) ih
  exact go (List.range 3)

private theorem poly_conflicts {x y : Word → Word} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => bitEncode (liftRules (conflicts ((x s).length, (y s).length))) := by
  have cat (a b : List ℕ) : bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
    change (((a ++ b).map bitEncode).map delimit).flatten =
      ((a.map bitEncode).map delimit).flatten ++ ((b.map bitEncode).map delimit).flatten
    simp
  have go (js : List ℕ) : IsPolyTime fun s => bitEncode (liftRules
      (js.map fun i => (0, 0 :: (others (x s).length i ++ others (y s).length i)))) := by
    induction js with
    | nil => exact polyConst []
    | cons j js ih =>
      have hn := polyAppend (poly_others hx j) (poly_others hy j)
      have hr := polyPack (polyConst []) (polyPack (polyConst []) (polyPack (polyConst []) hn))
      change IsPolyTime fun s => delimit (delimit [] ++ (delimit [] ++
        (delimit [] ++ bitEncode (others (x s).length j ++ others (y s).length j)))) ++
          bitEncode (liftRules (js.map fun i =>
            (0, 0 :: (others (x s).length i ++ others (y s).length i))))
      simpa only [cat] using polyPack hr ih
  exact go (List.range 3)

private def vertexOutput (s : Word) : Word :=
  (List.range (firstFrame s).length).flatMap fun x => bitEncode (liftRules (choices x))

private def edgeOutput (s : Word) : Word :=
  (List.range (frameMarks (afterFrame s)).length).flatMap fun i =>
    let e := frameAt (Computability.encodeNat i) (afterFrame s)
    bitEncode (liftRules (conflicts ((firstFrame e).length, (firstFrame (afterFrame e)).length)))

private def translate (s : Word) : Word := vertexOutput (reframe s) ++ edgeOutput (reframe s)

private theorem poly_vertexOutput : IsPolyTime vertexOutput := by
  unfold vertexOutput
  simpa only [List.length_replicate] using
    polyTabulate polyFirstFrame (polyConst []) (f := fun j _ =>
      bitEncode (liftRules (choices j.length))) (poly_choices polyFirstFrame)

private theorem poly_edgeOutput : IsPolyTime edgeOutput := by
  unfold edgeOutput
  have hlen : IsPolyTime fun s : Word => Computability.encodeNat (firstFrame s).length := by
    have hfirst (p : Word) : firstFrame (delimit p) = p := by
      simpa only [List.append_nil] using firstFrame_delimit p []
    simpa only [Function.comp_def, hfirst] using
      (polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
  have he := polyFrameAt hlen polyAfterFrame
  have hf := poly_conflicts (he.comp polyFirstFrame) ((he.comp polyAfterFrame).comp polyFirstFrame)
  simpa only [List.length_replicate, frameMarks, Function.comp_def] using
    polyTabulate (polyAfterFrame.comp (polyScan marksStep (fun _ => []) false))
      polyAfterFrame (f := fun j s =>
        let e := frameAt (Computability.encodeNat j.length) s
        bitEncode (liftRules (conflicts
          ((firstFrame e).length, (firstFrame (afterFrame e)).length)))) hf

private theorem poly_translate : IsPolyTime translate :=
  (polyScan frameStep (fun _ => []) 0).comp (polyAppend poly_vertexOutput poly_edgeOutput)

private theorem code_append (rs ts : List Rule) :
    bitEncode (liftRules (rs ++ ts)) = bitEncode (liftRules rs) ++ bitEncode (liftRules ts) := by
  change (((liftRules (rs ++ ts)).map bitEncode).map delimit).flatten = _
  change (((liftRules (rs ++ ts)).map bitEncode).map delimit).flatten =
    (((liftRules rs).map bitEncode).map delimit).flatten ++
      (((liftRules ts).map bitEncode).map delimit).flatten
  simp [liftRules]

private theorem code_flatMap {α : Type} (xs : List α) (f : α → List Rule) :
    bitEncode (liftRules (xs.flatMap f)) = xs.flatMap fun x => bitEncode (liftRules (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, code_append, ih, List.flatMap_cons]

private theorem range_getD {α β : Type} (xs : List α) (d : α) (f : α → List β) :
    (List.range xs.length).flatMap (fun i => f (xs.getD i d)) = xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map, List.getD_cons_zero, List.getD_cons_succ, ih]

private theorem translate_graph (n : ℕ) (es : List (ℕ × ℕ)) :
    translate (encodeE n es) = bitEncode (liftRules (rules n es)) := by
  have hrecs : ∀ e : ℕ × ℕ,
      (firstFrame (record e)).length = e.1 ∧
        (firstFrame (afterFrame (record e))).length = e.2 := by
    intro e
    have hfirst (p : Word) : firstFrame (delimit p) = p := by
      simpa only [List.append_nil] using firstFrame_delimit p []
    simp [record, hfirst]
  have hget (i : ℕ) : frameAt (Computability.encodeNat i)
      ((es.map record).map delimit).flatten = (es.map record).getD i [] := by
    unfold frameAt
    rw [undelimitBlocks_flatten_delimit]
    simp
  have he : (List.range es.length).flatMap (fun i =>
      let e := (es.map record).getD i []
      bitEncode (liftRules (conflicts
        ((firstFrame e).length, (firstFrame (afterFrame e)).length)))) =
        es.flatMap fun e => bitEncode (liftRules (conflicts e)) := by
    have hn : (es.map record).length = es.length := List.length_map record
    rw [← hn, range_getD (es.map record) [] (fun e =>
      bitEncode (liftRules (conflicts
        ((firstFrame e).length, (firstFrame (afterFrame e)).length)))), List.flatMap_map]
    congr 1
    funext e
    rw [(hrecs e).1, (hrecs e).2]
  simp only [translate, vertexOutput, edgeOutput, reframe_graph, firstFrame_delimit,
    afterFrame_delimit, List.length_replicate, frameMarks_frames, List.length_map,
    hget, he]
  rw [rules, code_append, code_flatMap, code_flatMap]

private theorem translate_correct (n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = stableModelExistenceDec (translate (encodeE n es)) := by
  classical
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, translate_graph]
  simp only [and_iff_right hr, stableModelExistenceDec, bitDecode_bitEncode,
    decide_eq_true_eq, feasible_coloring n es hr, colorable_iff_exists_colProper hb]

end Helpers

/-- **SAT reduces to STABLE MODEL EXISTENCE.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Marek and Truszczyński (1991). -/
public theorem satDec_polyManyOneRed_stableModelExistence :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec stableModelExistenceDec
    := by
  refine ⟨translate ∘ reduceCol, isPolyTime_reduceCol.comp poly_translate, ?_⟩
  intro x
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he]
  exact translate_correct n es hb

end MetaMathlibExt.Complexity.NPComplete.StableModelExistence
