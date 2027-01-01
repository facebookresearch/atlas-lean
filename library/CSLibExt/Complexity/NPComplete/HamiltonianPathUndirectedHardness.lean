/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianPathBetweenTwoPointsDefs
public import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedDefs
public import CSLibExt.Computability.Complexity.Karp.Clique
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirected.Internal.Paths
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to undirected Hamiltonian path

Start with the directed path instance produced by `reduceHam`. Split each vertex into an
entry, a middle and an exit, and give the prescribed start and end one leaf each. The leaves
force the orientation up to reversal; the two neighbours of each middle force its triple.

For the bit complexity we reuse the graph-coloring transducer: it already writes a fresh
triple of consecutive binary numbers for each unary edge, as well as both original endpoints.
Two projections of its output give the internal edges and the connections between triples.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected

open Cslib.Complexity Cslib.Complexity.Karp Cslib.Logic.LegacyPL
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open HamiltonianPathUndirected.Internal (near nodup_split_edges expand_blocks_feasible
  deg2_forced contract_step contract_blocks ham_range scan_run scan_skip scan_edgeBits
  edgeBits_replicate_zero)

private abbrev Edges := List (ℕ × ℕ)

private def entry (i : ℕ) := 3 * i + 2
private def mid (i : ℕ) := 3 * i + 3
private def exitV (i : ℕ) := 3 * i + 4

private def links (i : ℕ) : Edges := [(entry i, mid i), (exitV i, mid i)]

private def joins (s t : ℕ) (es : Edges) : Edges :=
  (0, entry s) :: (1, exitV t) :: es.map fun e => (exitV e.1, entry e.2)

private def splitGraph (s t n : ℕ) (es : Edges) : HamiltonianPathUndirectedInstance :=
  (3 * n + 2, (List.range n).flatMap links ++ joins s t es)

private theorem mem_split {s t n u v : ℕ} {es : Edges} :
    (u, v) ∈ (splitGraph s t n es).2 ↔
      (∃ i < n, (u = entry i ∨ u = exitV i) ∧ v = mid i) ∨
      (u = 0 ∧ v = entry s) ∨ (u = 1 ∧ v = exitV t) ∨
      ∃ i j, (i, j) ∈ es ∧ u = exitV i ∧ v = entry j := by
  simp only [splitGraph, List.mem_append, List.mem_flatMap, List.mem_range, links, joins,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.mem_map, Prod.exists]
  simp only [← or_and_right, @eq_comm ℕ u, @eq_comm ℕ v]

private theorem split_wf {s t n : ℕ} {es : Edges} (hs : s < n) (ht : t < n)
    (hd : es.Nodup) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : WellFormed (splitGraph s t n es) := by
  have hm {u v : ℕ} (h : (u, v) ∈ (splitGraph s t n es).2) :
      u < 3 * n + 2 ∧ v < 3 * n + 2 ∧ u ≠ v ∧ (v, u) ∉ (splitGraph s t n es).2 := by
    rw [mem_split] at h
    rw [mem_split]
    rcases h with ⟨i, hi, hu, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩
    case' inr.inr.inr => have hh : i < n ∧ j < n := hb _ hij
    all_goals
      simp only [entry, exitV, mid] at *
      refine ⟨by omega, by omega, by omega, ?_⟩
      rintro (⟨k, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨k, l, _, _, _⟩) <;> omega
  refine ⟨Nat.zero_lt_succ _, ?_, fun e he => hm he⟩
  refine nodup_split_edges hd (fun i _ => by simp [links, entry, exitV]) ?_ ?_ ?_ ?_ ?_
  · rintro i _ j _ h ⟨u, v⟩ hi hj
    simp [links, mid] at hi hj
    omega
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
    simp only [Prod.mk.injEq, exitV, entry] at h ⊢
    omega
  · exact ⟨by simp, fun e _ => by simp [exitV]⟩
  · exact fun e _ => by simp [exitV]
  · rintro i _ ⟨u, v⟩ hi
    simp only [links, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, mid, entry,
      exitV] at hi
    refine ⟨?_, ?_, fun e _ => ?_⟩ <;> simp only [ne_eq, Prod.mk.injEq, entry, exitV] <;> omega

/-! ### Paths on natural-number labels -/

private def block (i : ℕ) := [entry i, mid i, exitV i]

private theorem expand {s t n : ℕ} {es : Edges} (hw : WellFormed (splitGraph s t n es))
    {p : List ℕ} (h : IsHamPath n es s t p) :
    HamiltonianPathUndirectedFeasible (splitGraph s t n es) :=
  expand_blocks_feasible (block := block) (first := entry) (last := exitV) hw rfl (fun _ => rfl)
    (fun u hu => ⟨by
      simp only [block, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨Or.inl (mem_split.mpr (.inl ⟨u, hu, .inl rfl, rfl⟩)),
        Or.inr (mem_split.mpr (.inl ⟨u, hu, .inr rfl, rfl⟩))⟩, rfl, rfl⟩)
    (.inl (mem_split.mpr (.inr (.inl ⟨rfl, rfl⟩))))
    (fun u v huv => .inl (mem_split.mpr (.inr (.inr (.inr ⟨u, v, huv.1, rfl, rfl⟩)))))
    (.inr (mem_split.mpr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
    (fun v hv => by
      by_cases hv' : v < 2
      · omega
      refine .inr (.inr ⟨(v - 2) / 3, by omega, ?_⟩)
      simp only [block, entry, mid, exitV, List.mem_cons, List.not_mem_nil, or_false]
      omega) h

/-! ### Recovering the directed path -/

private theorem leaf_zero {s t n u : ℕ} {es : Edges}
    (h : near (splitGraph s t n es).2 0 u) : u = entry s := by
  simp only [near, mem_split, entry, mid, exitV] at h ⊢
  rcases h with (⟨i, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨i, j, _, _, _⟩) |
    (⟨i, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨i, j, _, _, _⟩) <;> omega

private theorem leaf_one {s t n u : ℕ} {es : Edges}
    (h : near (splitGraph s t n es).2 1 u) : u = exitV t := by
  simp only [near, mem_split, entry, mid, exitV] at h ⊢
  rcases h with (⟨i, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨i, j, _, _, _⟩) |
    (⟨i, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨i, j, _, _, _⟩) <;> omega

private theorem middle_near {s t n u i : ℕ} {es : Edges}
    (h : near (splitGraph s t n es).2 (mid i) u) : u = entry i ∨ u = exitV i := by
  simp only [near, mem_split, entry, mid, exitV] at h ⊢
  rcases h with (⟨k, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨k, j, _, _, _⟩) |
    (⟨k, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨k, j, _, _, _⟩) <;> omega

private theorem exit_near {s t n u i : ℕ} {es : Edges}
    (h : near (splitGraph s t n es).2 (exitV i) u) (hne : u ≠ mid i) :
    (u = 1 ∧ i = t) ∨ ∃ j, (i, j) ∈ es ∧ u = entry j := by
  simp only [near, mem_split, entry, mid, exitV] at h hne ⊢
  rcases h with (⟨k, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨k, j, hkj, he, hu⟩) |
    (⟨k, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨k, j, _, _, _⟩) <;> try omega
  obtain rfl : k = i := by omega
  exact .inr ⟨j, hkj, hu⟩

-- Peel triples from a suffix, keeping the preceding label `z` to exclude a backward step.
private theorem contract_tail {p : List ℕ} {s t n : ℕ} {es : Edges} (hd : p.Nodup)
    (ha : p.IsChain (near (splitGraph s t n es).2)) (hh : p.head? = some 0)
    (hl : p.getLast? = some 1) (hm : ∀ v < 3 * n + 2, v ∈ p)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (k : ℕ) (i z : ℕ) (l : List ℕ)
    (hk : l.length ≤ k) (hi : i < n) (hz : z ≠ mid i)
    (hs : z :: entry i :: l <:+ p) (ht : (entry i :: l).getLast? = some 1) :
    ∃ q : List ℕ, entry i :: l = q.flatMap block ++ [1] ∧ q.head? = some i ∧
      q.getLast? = some t ∧ (∀ u ∈ q, u < n) ∧ q.IsChain (Path.arc n es) := by
  induction k using Nat.strong_induction_on generalizing i z l with
  | ind k ih =>
    have first : [z, entry i] <:+: p := (show [z, entry i] <+: z :: entry i :: l from
      ⟨l, rfl⟩).isInfix.trans hs.isInfix
    obtain ⟨h₁, h₂⟩ := deg2_forced hd ha (hm (mid i) (by unfold mid; omega))
      (by simp [hh, mid]) (by simp [hl, mid]) (fun _ h => middle_near h) hz first
    obtain _ | ⟨x, l⟩ := l
    · simp [entry] at ht
    have hx : [entry i, x] <:+: p := (show [entry i, x] <:+: z :: entry i :: x :: l from
      ⟨[z], l, rfl⟩).trans hs.isInfix
    obtain rfl := pair_infix_right_unique hd hx h₁
    obtain _ | ⟨y, l⟩ := l
    · simp [mid] at ht
    have hy : [mid i, y] <:+: p := (show [mid i, y] <:+: z :: entry i :: mid i :: y :: l from
      ⟨[z, entry i], l, rfl⟩).trans hs.isInfix
    obtain rfl := pair_infix_right_unique hd hy h₂
    obtain _ | ⟨w, l⟩ := l
    · simp [exitV] at ht
    have hs' : exitV i :: w :: l <:+ p :=
      (show exitV i :: w :: l <:+ z :: entry i :: mid i :: exitV i :: w :: l from
        ⟨[z, entry i, mid i], rfl⟩).trans hs
    have hw : [exitV i, w] <:+: p := (show [exitV i, w] <+: exitV i :: w :: l from
      ⟨l, rfl⟩).isInfix.trans hs'.isInfix
    have hne : w ≠ mid i := fun he => not_pair_infix_swap hd h₂ (he ▸ hw)
    exact contract_step hi (List.nodup_cons.mp (hs'.nodup hd)).2 ht
      (exit_near (List.isChain_pair.mp (ha.infix hw)) hne)
      (fun j hij hwf => by
        subst hwf
        exact ih l.length (by simp at hk; omega) j (exitV i) l le_rfl (hb _ hij).2
          (by unfold exitV mid; omega) hs' ht)

private theorem contract {s t n : ℕ} {es : Edges} (hs : s < n)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hw : WellFormed (splitGraph s t n es))
    (h : HamiltonianPathUndirectedFeasible (splitGraph s t n es)) :
    ∃ p, IsHamPath n es s t p :=
  contract_blocks (by decide) (by decide) (by omega) (by omega) hw rfl (fun _ => rfl)
    (fun _ h => leaf_zero h) (fun _ h => leaf_one h)
    (fun hq hd ha hm ht => by
      subst hq
      exact contract_tail hd ha rfl ht hm hb _ s 0 _ le_rfl hs (by simp [mid]) ⟨[], rfl⟩ ht) h

/-! ### Two unary inputs to the graph-coloring transducer -/

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons length_bitEncode_list)
open GraphColoring.Hardness (gad gadget target convF_encodeE)
open GraphColoring.Transducer (convF isPolyTime_convF)

private abbrev Word := List Bool

-- States 0, 1, 2 read the header; 3 and 4 alternate over the endpoints of arcs.
-- In one pass emit two zeros per vertex; in the other emit the two leaf edges
-- and scale and offset the arc endpoints.
private def unaryStep (internal : Bool) (q : Fin 5) (b : Bool) : Fin 5 × Word :=
  if internal then
    if b then (q, if q = 2 then [false, false] else [])
    else (if q = 0 then 1 else if q = 1 then 2 else 3, [])
  else if b then (q, if q = 2 then [] else [true, true, true])
  else match q with
    | 0 => (1, [true, true, false, true, false])
    | 1 => (2, [true, true, true, true, false])
    | 2 => (3, [])
    | 3 => (4, [true, true, true, true, false])
    | 4 => (3, [true, true, false])

private def unary (internal : Bool) (x : Word) : Word :=
  (if internal then [true, true, false] else [false, false]) ++
    scan (unaryStep internal) (fun _ => []) 0 x

private theorem unary_poly (b : Bool) : IsPolyTime (unary b) :=
  polyAppend (polyConst _) (polyScan _ _ _)

private theorem unary_joins (s t n : ℕ) (es : Edges) :
    unary false (Path.encodeP s t n es) = encodeE 0 (joins s t es) := by
  rw [unary, Path.encodeP, encodeE_eq, encodeE_eq,
    scan_run (k := 3) (a := true) (q' := 1) (w := [true, true, false, true, false]) rfl rfl,
    scan_run (k := 3) (a := true) (q' := 2) (w := [true, true, true, true, false]) rfl rfl,
    scan_run (k := 0) (a := true) (q' := 3) (w := []) rfl rfl,
    scan_edgeBits (k := 3) (c₁ := 4) (c₂ := 2) (q₂ := 4) rfl rfl rfl rfl]
  simp only [joins, edgeBits, List.flatMap_cons, Nat.zero_mul, List.replicate_zero,
    List.nil_append, entry, exitV, List.replicate_add, List.append_assoc, List.cons_append]
  rfl

private theorem unary_links (s t n : ℕ) (es : Edges) :
    unary true (Path.encodeP s t n es) = encodeE 2 (List.replicate n (0, 0)) := by
  rw [unary, Path.encodeP, encodeE_eq, encodeE_eq,
    scan_run (k := 0) (a := true) (q' := 1) (w := []) rfl rfl,
    scan_run (k := 0) (a := true) (q' := 2) (w := []) rfl rfl,
    scan_run (k := 2) (a := false) (q' := 3) (w := []) rfl rfl,
    scan_skip (fun b => by cases b <;> rfl), edgeBits_replicate_zero]
  simp only [Nat.zero_mul, List.replicate_zero, List.nil_append, List.append_nil]
  rfl

/-! ### Projecting six-edge gadgets from the binary output -/

private def skipFrames : ℕ → Word → Word
  | 0, w => w
  | n + 1, w => afterFrame (skipFrames n w)

private theorem skip_poly (i : ℕ) : IsPolyTime (skipFrames i) := by
  induction i with
  | zero => exact ⟨Turing.idComputableInPolyTime bitEncode⟩
  | succ i ih => exact ih.comp polyAfterFrame

-- In internal mode keep the third and fifth edges. Otherwise the first edge
-- gives the original source and the sixth gives the original destination.
private def extract (internal : Bool) (w : Word) : Word :=
  if internal then
    delimit (firstFrame (skipFrames 2 w)) ++ delimit (firstFrame (skipFrames 4 w))
  else
    delimit (delimit (firstFrame (firstFrame w)) ++ afterFrame (firstFrame (skipFrames 5 w)))

private theorem extract_poly (b : Bool) : IsPolyTime (extract b) := by
  cases b with
  | true =>
    exact polyPack ((skip_poly 2).comp polyFirstFrame)
      (((skip_poly 4).comp polyFirstFrame).comp polyDelimit)
  | false =>
    exact (polyPack (polyFirstFrame.comp polyFirstFrame)
      (((skip_poly 5).comp polyFirstFrame).comp polyAfterFrame)).comp polyDelimit

-- Loop state: the remaining gadget frames, delimited together, followed by the output so far.
private def advance (b : Bool) (s : Word) : Word :=
  if (firstFrame s).isEmpty then s
  else delimit (skipFrames 6 (firstFrame s)) ++ (afterFrame s ++ extract b (firstFrame s))

private theorem advance_poly (b : Bool) : IsPolyTime (advance b) :=
  polyIte (polyFirstFrame.comp polyIsEmpty) (skip_poly 0)
    (polyPack (polyFirstFrame.comp (skip_poly 6))
      (polyAppend polyAfterFrame (polyFirstFrame.comp (extract_poly b))))

-- The length bound must hold even on malformed states, not just the transducer output.
private theorem advance_size (b : Bool) (s : Word) :
    (advance b s).length ≤ s.length + 4 := by
  unfold advance
  split
  · omega
  have h := length_frames s
  have hi (i : ℕ) : 2 * (firstFrame (skipFrames i (firstFrame s))).length +
      (skipFrames (i + 1) (firstFrame s)).length ≤ (skipFrames i (firstFrame s)).length :=
    length_frames _
  have h₀ : 2 * (firstFrame (firstFrame s)).length + (skipFrames 1 (firstFrame s)).length ≤
      (firstFrame s).length := hi 0
  have h₁ := hi 1
  have h₂ := hi 2
  have h₃ := hi 3
  have h₄ := hi 4
  have h₅ := hi 5
  norm_num only at h₁ h₂ h₃ h₄ h₅
  have hf := length_frames (firstFrame (firstFrame s))
  have ha := length_afterFrame_le (firstFrame (skipFrames 5 (firstFrame s)))
  cases b <;> simp only [extract, Bool.false_eq_true, ite_false, ite_true, List.length_append,
    length_delimit] <;> omega

private def project (b : Bool) (w : Word) : Word :=
  afterFrame ((advance b)^[(bitEncode (delimit w)).length + 1] (delimit w))

private theorem project_poly (b : Bool) : IsPolyTime (project b) := by
  have hi := (advance_poly b).iterate 12 (fun s => by
    rw [length_bitEncode_list, length_bitEncode_list]
    have := advance_size b s
    omega)
  exact (polyDelimit.comp hi).comp polyAfterFrame

private def piece (b : Bool) (c u v : ℕ) : Edges :=
  if b then [(c, c + 1), (c + 2, c + 1)] else [(u, v)]

private def pieces (b : Bool) : ℕ → Edges → Edges
  | _, [] => []
  | c, (u, v) :: es => piece b c u v ++ pieces b (c + 3) es

private theorem encode_append (es fs : Edges) :
    bitEncode (es ++ fs) = bitEncode es ++ bitEncode fs := by
  induction es with
  | nil => rfl
  | cons a es ih => rw [List.cons_append, bitEncode_cons, ih, bitEncode_cons, List.append_assoc]

private theorem advance_gad (b : Bool) (c u v : ℕ) (es : Edges) (acc : Word) :
    advance b (delimit (bitEncode (gad c ((u, v) :: es))) ++ acc) =
      delimit (bitEncode (gad (c + 3) es)) ++ (acc ++ bitEncode (piece b c u v)) := by
  have pair (x y : ℕ) : bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y := rfl
  have empty (l : Word) : (delimit l).isEmpty = false := by cases l <;> rfl
  have nil : bitEncode ([] : Edges) = [] := rfl
  cases b <;> simp only [advance, firstFrame_delimit, afterFrame_delimit, gad, gadget,
    List.cons_append, List.nil_append, bitEncode_cons, List.isEmpty_append, empty, Bool.false_and,
    Bool.false_eq_true, ite_false, ite_true, skipFrames, piece, extract, pair, nil, List.append_nil]

private theorem project_run (b : Bool) (es : Edges) (c : ℕ) (acc : Word) (k : ℕ)
    (hk : es.length ≤ k) : (advance b)^[k] (delimit (bitEncode (gad c es)) ++ acc) =
      delimit [] ++ (acc ++ bitEncode (pieces b c es)) := by
  induction es generalizing k c acc with
  | nil =>
    have fix : advance b (delimit [] ++ acc) = delimit [] ++ acc := by
      simp [advance]
    change (advance b)^[k] (delimit [] ++ acc) = delimit [] ++ (acc ++ [])
    rw [List.append_nil, Function.iterate_fixed fix]
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    obtain _ | k := k
    · simp at hk
    rw [Function.iterate_succ_apply, advance_gad, ih _ _ _ (by simpa using hk), pieces,
      encode_append, List.append_assoc]

private theorem project_gad (b : Bool) (c : ℕ) (es : Edges) :
    project b (bitEncode (gad c es)) = bitEncode (pieces b c es) := by
  have bound : es.length ≤ (bitEncode (gad c es)).length := by
    induction es generalizing c with
    | nil => simp
    | cons e es ih =>
      obtain ⟨u, v⟩ := e
      have := ih (c + 3)
      rw [gad, encode_append, List.length_append, gadget, bitEncode_cons, List.length_append,
        length_delimit, List.length_cons]
      omega
  have h := project_run b es c [] ((bitEncode (delimit (bitEncode (gad c es)))).length + 1)
    (by rw [length_bitEncode_list, length_delimit]; omega)
  simp only [List.append_nil, List.nil_append] at h
  rw [project, h, afterFrame_delimit]

private theorem pieces_joins (es : Edges) (c : ℕ) : pieces false c es = es := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih => obtain ⟨u, v⟩ := e; rw [pieces, ih]; rfl

private theorem pieces_links (n k : ℕ) :
    pieces true (entry k) (List.replicate n (0, 0)) = (List.range' k n).flatMap links := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, pieces, show entry k + 3 = entry (k + 1) by unfold entry; omega,
      ih, List.range'_succ, List.flatMap_cons]
    rfl

-- The first run also supplies the new vertex count: two leaves plus three vertices per edge
-- in the list of dummy edges. The second run supplies only the connections.
private def convert (x : Word) : Word :=
  let a := convF (unary true x)
  let b := convF (unary false x)
  delimit (firstFrame a) ++ (project true (firstFrame (afterFrame a)) ++
    project false (firstFrame (afterFrame b)))

private theorem convert_poly : IsPolyTime convert := by
  have h (b : Bool) := (unary_poly b).comp isPolyTime_convF
  have hp (b : Bool) := (((h b).comp polyAfterFrame).comp polyFirstFrame).comp (project_poly b)
  exact polyPack ((h true).comp polyFirstFrame) (polyAppend (hp true) (hp false))

private theorem convert_encode (s t n : ℕ) (es : Edges) :
    convert (Path.encodeP s t n es) = bitEncode (splitGraph s t n es) := by
  have enc (m : ℕ) (l : Edges) : bitEncode (target m l) =
      delimit (bitEncode (m + 3 * l.length)) ++ (delimit (bitEncode (gad m l)) ++
        bitEncode (3 : ℕ)) := rfl
  have hl : pieces true 2 (List.replicate n (0, 0)) = (List.range n).flatMap links := by
    rw [List.range_eq_range']
    exact pieces_links n 0
  unfold convert
  simp only [unary_links, unary_joins, convF_encodeE, enc, firstFrame_delimit, afterFrame_delimit,
    project_gad, hl, pieces_joins, List.length_replicate, ← encode_append, Nat.add_comm 2]
  rfl

/-- **SAT reduces to HAMILTONIAN PATH (UNDIRECTED).** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), HAMILTONIAN PATH. -/
public theorem satDec_polyManyOneRed_hamiltonianPathUndirected :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hamiltonianPathUndirectedDec := by
  refine ⟨convert ∘ reduceHam, isPolyTime_reduceHam.comp convert_poly, fun x => ?_⟩
  obtain ⟨s, t, n, es, hx, hs, ht, hd, hb⟩ := ham_range x
  have hw := split_wf hs ht hd hb
  rw [satDec_eq_hamPathDec_reduceHam, Function.comp_apply, hx, convert_encode, Bool.eq_iff_iff,
    hamPathDec_encodeP, hamiltonianPathUndirectedDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq, hw, true_and]
  exact ⟨fun ⟨_, h⟩ => expand hw h, contract hs hb hw⟩

/-! ### Prescribing the two leaves

For VERTEX COVER we first use Cook–Levin to reach SAT. On the range of `reduceHam`,
`convert` always produces a graph obtained by splitting vertices, so we can specify its
leaves 0 and 1 as endpoints.
-/

open HamiltonianPathUndirected.Internal (leaf_ends)
open HamiltonianPathBetweenTwoPoints (HamiltonianPathBetweenTwoPointsFeasible
  HamiltonianPathBetweenTwoPointsInstance hamiltonianPathBetweenTwoPointsDec)

private theorem split_ends {s t n : ℕ} {es : Edges} {p : List ℕ} (hd : p.Nodup)
    (ha : p.IsChain (near (splitGraph s t n es).2)) (hm : ∀ v < 3 * n + 2, v ∈ p) :
    (p.head? = some 0 ∧ p.getLast? = some 1) ∨ (p.head? = some 1 ∧ p.getLast? = some 0) := by
  have h₀ := leaf_ends hd ha (hm 0 (by omega)) (fun _ h => leaf_zero h)
  have h₁ := leaf_ends hd ha (hm 1 (by omega)) (fun _ h => leaf_one h)
  rcases h₀ with h₀ | h₀
  · exact .inl ⟨h₀, h₁.resolve_left (by simp [h₀])⟩
  · exact .inr ⟨h₁.resolve_right (by simp [h₀]), h₀⟩

-- Read the ends from the spanning list and reverse the walk if the list starts at 1.
-- In the other direction the support forgets the endpoints.
open SimpleGraph.Walk in
private theorem split_between_iff (s t n : ℕ) (es : Edges) :
    let g := splitGraph s t n es
    HamiltonianPathUndirectedFeasible g ↔
      HamiltonianPathBetweenTwoPointsFeasible (g.1, g.2, 0, 1) := by
  intro g
  constructor
  · rintro ⟨p, hd, hl, hm, ha⟩
    have hn : 1 < g.1 := Nat.succ_lt_succ (Nat.zero_lt_succ _)
    have hp : p ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hc : p.IsChain (Graph g).Adj := List.isChain_iff_getElem.mpr ha
    let w := ofSupport p hp hc
    have hw : w.IsHamiltonian := by
      rw [isHamiltonian_iff_isPath_and_forall_mem_support, isPath_def, support_ofSupport]
      exact ⟨hd, hm⟩
    have hc' : (p.map Fin.val).IsChain (near g.2) := by
      rw [List.isChain_map]
      exact hc.imp fun _ _ h => h.2
    have he := split_ends (hd.map Fin.val_injective) hc' fun v hv =>
      List.mem_map.mpr ⟨⟨v, hv⟩, hm _, rfl⟩
    simp only [List.head?_map, List.getLast?_map, List.head?_eq_some_head hp,
      List.getLast?_eq_some_getLast hp, Option.map_some, Option.some.injEq] at he
    refine ⟨Nat.zero_lt_of_lt hn, hn, ?_⟩
    rcases he with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
    · exact ⟨_, hw.copy (Fin.ext h₀) (Fin.ext h₁)⟩
    · exact ⟨_, hw.reverse.copy (Fin.ext h₀) (Fin.ext h₁)⟩
  · rintro ⟨hu, hv, w, hw⟩
    refine ⟨w.support, hw.isPath.support_nodup, ?_, hw.mem_support, ?_⟩
    · simpa using hw.length_support
    · exact List.isChain_iff_getElem.mp w.isChain_adj_support

-- In a pair the edge list is the entire tail. Frame it before appending the endpoints.
private def pin (x : Word) : Word :=
  delimit (firstFrame x) ++ (delimit (afterFrame x) ++ bitEncode ((0, 1) : ℕ × ℕ))

private theorem pin_poly : IsPolyTime pin :=
  polyPack polyFirstFrame (polyPack polyAfterFrame (polyConst _))

private theorem pin_encode (g : HamiltonianPathUndirectedInstance) :
    pin (bitEncode g) = bitEncode ((g.1, g.2, 0, 1) : HamiltonianPathBetweenTwoPointsInstance) := by
  change pin (delimit (bitEncode g.1) ++ bitEncode g.2) = _
  rw [pin, firstFrame_delimit, afterFrame_delimit]
  rfl

private theorem sat_to_between :
    PolyManyOneRed Cslib.CookLevin.satDec hamiltonianPathBetweenTwoPointsDec := by
  refine ⟨pin ∘ convert ∘ reduceHam, (isPolyTime_reduceHam.comp convert_poly).comp pin_poly,
    fun x => ?_⟩
  obtain ⟨s, t, n, es, hx, hs, ht, hd, hb⟩ := ham_range x
  have hw := split_wf hs ht hd hb
  have hw' : HamiltonianPathBetweenTwoPoints.WellFormed
      ((splitGraph s t n es).1, (splitGraph s t n es).2, 0, 1) :=
    ⟨hw, hw.1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
  rw [satDec_eq_hamPathDec_reduceHam, Function.comp_apply, Function.comp_apply, hx,
    convert_encode, pin_encode, Bool.eq_iff_iff, hamPathDec_encodeP,
    hamiltonianPathBetweenTwoPointsDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq, hw', true_and]
  refine Iff.trans ?_ (split_between_iff s t n es)
  exact ⟨fun ⟨_, h⟩ => expand hw h, contract hs hb hw⟩

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathBetweenTwoPoints

/- Historical credits from the wanted statement, not used as proof premises:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), [GT39] comment and §3.1.4, p. 60 (not read; unverified);
R. M. Karp, *Reducibility among combinatorial problems*, in *Complexity of Computer Computations*
(R. E. Miller and J. W. Thatcher, eds.), Plenum Press (1972), pp. 85–103,
doi:10.1007/978-1-4684-2001-2_9 (not read; unverified). -/

/-- **VERTEX COVER reduces to HAMILTONIAN PATH BETWEEN TWO POINTS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT39] and Section 3.1.4; Karp
(1972). -/
public theorem vertexCoverDec_polyManyOneRed_hamiltonianPathBetweenTwoPoints :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.vertexCoverDec hamiltonianPathBetweenTwoPointsDec :=
  (Cslib.Complexity.CookLevin.Hardness.satDec_npHard _
    Cslib.Complexity.Karp.vertexCoverDec_mem_NP).trans HamiltonianPathUndirected.sat_to_between

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathBetweenTwoPoints
