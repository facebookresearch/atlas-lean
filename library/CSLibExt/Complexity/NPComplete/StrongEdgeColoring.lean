/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.StrongEdgeColoringMemNP
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.List.GetD
import Mathlib.Data.Fintype.EquivFin

/-!
# SAT reduces to strong edge coloring

The construction here starts with the simple graph produced by the library's reduction to
GRAPH COLORING. Pad it with isolated vertices to a size `n` at least the number of edges.
Add a star with `2n` spokes and join each old vertex to its own star leaf by a new edge (a
wire). Give the resulting graph `2n + 3` colors.

The spokes use `2n` colors, none available to any wire. Two different wires are near exactly
when the old vertices they represent are adjacent. Conversely, any proper three-coloring gives
colors for the wires, and the old edges can reuse distinct colors from the `n` spokes whose
leaves have no wire. This variable-palette reduction is derived here.

We start from `Karp.reduceCol`, which sends undecodable SAT inputs to a copy of the complete
graph on four vertices. `GraphColoring.Transducer.convF` replaces each edge by a six-edge
gadget, preserving three-colorability and eliminating duplicates. Thus the star construction
only needs to handle simple graphs, even on malformed inputs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.StrongEdgeColoring

open EdgeColoring (EdgeColoringInstance WellFormed)
open Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding

/-! ### The star construction -/

private def wire (n i : ℕ) : ℕ × ℕ := (i, n + i)

private def spoke (n i : ℕ) : ℕ × ℕ := (3 * n, n + i)

private def edges (n : ℕ) (es : List (ℕ × ℕ)) :=
  es ++ ((List.range n).map (wire n) ++ (List.range (2 * n)).map (spoke n))

private def augment (n : ℕ) (es : List (ℕ × ℕ)) : EdgeColoringInstance :=
  (3 * n + 1, edges n es, 2 * n + 3)

private theorem mem_edges {n : ℕ} {es : List (ℕ × ℕ)} {e : ℕ × ℕ} :
    e ∈ edges n es ↔ e ∈ es ∨ (∃ i < n, e = wire n i) ∨ ∃ i < 2 * n, e = spoke n i := by
  simp only [edges, List.mem_append, List.mem_map, List.mem_range, eq_comm]

private theorem wellFormed_augment {n : ℕ} {es : List (ℕ × ℕ)}
    (hw : WellFormed (n, es, 3)) : WellFormed (augment n es) := by
  simp only [WellFormed] at hw
  refine ⟨?_, ?_⟩
  · change (edges n es).Nodup
    rw [edges, List.nodup_append, List.nodup_append]
    refine ⟨hw.1, ⟨List.nodup_range.map (fun i j h => congrArg Prod.fst h),
      List.nodup_range.map (fun i j h => Nat.add_left_cancel (congrArg Prod.snd h)), ?_⟩, ?_⟩
    · simp only [List.mem_map, List.mem_range, wire, spoke]
      rintro _ ⟨i, hi, rfl⟩ _ ⟨j, _, rfl⟩ h
      have := congrArg Prod.fst h
      dsimp at this
      omega
    · intro e he f hf h
      subst f
      have := (hw.2 e he).2.1
      simp only [List.mem_append, List.mem_map, List.mem_range, wire, spoke] at hf
      rcases hf with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;> dsimp at this <;> omega
  · change ∀ e ∈ edges n es, e.1 < 3 * n + 1 ∧ e.2 < 3 * n + 1 ∧ e.1 ≠ e.2 ∧
      (e.2, e.1) ∉ edges n es
    intro e he
    have small (f) (hf : f ∈ es) := And.intro (hw.2 f hf).1 (hw.2 f hf).2.1
    rcases mem_edges.mp he with he | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · obtain ⟨h₁, h₂, hne, hr⟩ := hw.2 e he
      refine ⟨by omega, by omega, hne, fun h => ?_⟩
      rcases mem_edges.mp h with h | ⟨j, _, h⟩ | ⟨j, _, h⟩
      · exact hr h
      all_goals simp only [wire, spoke, Prod.mk.injEq] at h; omega
    all_goals
      simp only [wire, spoke]
      refine ⟨by omega, by omega, by omega, fun h => ?_⟩
      rcases mem_edges.mp h with h | ⟨j, hj, h⟩ | ⟨j, hj, h⟩
      · have := small _ h; dsimp at this; omega
      all_goals simp only [wire, spoke, Prod.mk.injEq] at h; omega

-- On a simple edge list, one may work with a color function instead of list positions.
private theorem feasible_iff {n k : ℕ} {es : List (ℕ × ℕ)} (hd : es.Nodup) :
    StrongEdgeColoringFeasible (n, es, k) ↔
      ∃ c : ℕ × ℕ → ℕ, (∀ e ∈ es, c e < k) ∧
        ∀ e ∈ es, ∀ f ∈ es, e ≠ f → Near es e f → c e ≠ c f := by
  simp only [StrongEdgeColoringFeasible]
  constructor
  · rintro ⟨l, hl, hb, hc⟩
    refine ⟨fun e => l.getD (es.idxOf e) 0, fun e he => ?_, fun e he f hf hne h => ?_⟩
    · have hi : es.idxOf e < l.length := hl.symm ▸ List.idxOf_lt_length_of_mem he
      dsimp only
      rw [List.getD_eq_getElem _ _ hi]
      exact hb _ (List.getElem_mem hi)
    · have hi := List.idxOf_lt_length_of_mem he
      have hj := List.idxOf_lt_length_of_mem hf
      apply hc _ hi _ hj (fun eq => hne ((List.idxOf_inj he).mp eq))
      rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj, List.getElem_idxOf,
        List.getElem_idxOf]
  · rintro ⟨c, hb, hc⟩
    refine ⟨es.map c, List.length_map _, ?_, fun i hi j hj hne h => ?_⟩
    · intro a ha
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      exact hb _ he
    · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
      rw [List.getD_eq_getElem _ _ (by simpa using hi),
        List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_map]
      exact hc _ (List.getElem_mem hi) _ (List.getElem_mem hj)
        (fun eq => hne (hd.getElem_inj_iff.mp eq)) h

private theorem near_symm {es : List (ℕ × ℕ)} {e f : ℕ × ℕ} (h : Near es e f) : Near es f e := by
  rcases h with h | h | h | h | ⟨g, hg, h⟩
  · exact .inl h.symm
  · exact .inr (.inr (.inl h.symm))
  · exact .inr (.inl h.symm)
  · exact .inr (.inr (.inr (.inl h.symm)))
  · exact .inr (.inr (.inr (.inr ⟨g, hg, h.symm.imp And.symm And.symm⟩)))

private theorem far_spoke {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {e : ℕ × ℕ} (he : e ∈ es) {i : ℕ} (hi : n ≤ i) :
    ¬Near (edges n es) e (spoke n i) := by
  obtain ⟨h₁, h₂⟩ := hb _ he
  simp only [Near, spoke]
  rintro (h | h | h | h | ⟨g, hg, h⟩) <;> try omega
  rcases mem_edges.mp hg with hg | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · obtain ⟨h₃, h₄⟩ := hb _ hg; omega
  all_goals simp only [wire, spoke] at h; omega

private theorem wire_colors {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {c : ℕ → Fin 3} (hc : ColProper c es)
    {i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j)
    (h : Near (edges n es) (wire n i) (wire n j)) : c i ≠ c j := by
  simp only [Near, wire] at h
  rcases h with h | h | h | h | ⟨g, hg, h⟩ <;> try omega
  rcases mem_edges.mp hg with hg | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · obtain ⟨h₁, h₂⟩ := hb _ hg
    rcases h with h | h
    · rw [show i = g.1 by omega, show j = g.2 by omega]; exact hc g hg
    · rw [show i = g.2 by omega, show j = g.1 by omega]; exact (hc g hg).symm
  all_goals simp only [wire, spoke] at h; omega

private theorem extend_coloring {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hlen : es.length ≤ n)
    (hd : (edges n es).Nodup) {c : ℕ → Fin 3} (hc : ColProper c es) :
    StrongEdgeColoringFeasible (augment n es) := by
  let paint (e : ℕ × ℕ) := if e.1 = 3 * n then e.2 - n
    else if e.2 < n then n + es.idxOf e else 2 * n + (c e.1).val
  have old (e) (he : e ∈ es) : paint e = n + es.idxOf e := by
    obtain ⟨h₁, h₂⟩ := hb e he
    simp [paint, show e.1 ≠ 3 * n by omega, h₂]
  have hw (i) (hi : i < n) : paint (wire n i) = 2 * n + (c i).val := by
    simp [paint, wire, show i ≠ 3 * n by omega]
  have hs (i) : paint (spoke n i) = i := by simp [paint, spoke]
  have old_lt (e) (he : e ∈ es) : paint e < 2 * n := by
    rw [old e he]; have := List.idxOf_lt_length_of_mem he; omega
  refine (feasible_iff hd).mpr ⟨paint, fun e he => ?_, fun e he f hf hne h eq => ?_⟩
  · rcases mem_edges.mp he with he | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · have := old_lt _ he; omega
    · rw [hw _ hi]; omega
    · rw [hs]; omega
  · rcases mem_edges.mp he with he | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
      rcases mem_edges.mp hf with hf | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · rw [old _ he, old _ hf] at eq
      exact hne ((List.idxOf_inj he).mp (Nat.add_left_cancel eq))
    · rw [hw _ hj] at eq; have := old_lt _ he; omega
    · rw [hs, old _ he] at eq; exact far_spoke hb he (by omega) h
    · rw [hw _ hi] at eq; have := old_lt _ hf; omega
    · rw [hw _ hi, hw _ hj] at eq
      exact wire_colors hb hc hi hj (fun hij => hne (hij ▸ rfl)) h
        (Fin.ext (Nat.add_left_cancel eq))
    · rw [hw _ hi, hs] at eq; omega
    · rw [hs, old _ hf] at eq; exact far_spoke hb hf (by omega) (near_symm h)
    · rw [hs, hw _ hj] at eq; omega
    · rw [hs, hs] at eq; exact hne (congrArg _ eq)

private theorem restrict_coloring {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (hd : (edges n es).Nodup)
    (h : StrongEdgeColoringFeasible (augment n es)) : ∃ c, ColProper c es := by
  obtain ⟨paint, hlt, hdiff⟩ := (feasible_iff hd).mp h
  have hs (i) (hi : i < 2 * n) : spoke n i ∈ edges n es :=
    mem_edges.mpr (.inr (.inr ⟨i, hi, rfl⟩))
  have hw (i) (hi : i < n) : wire n i ∈ edges n es :=
    mem_edges.mpr (.inr (.inl ⟨i, hi, rfl⟩))
  let star := fun i : Fin (2 * n) => paint (spoke n i)
  have hinj : Function.Injective star := by
    intro i j eq
    by_contra hne
    exact hdiff _ (hs _ i.isLt) _ (hs _ j.isLt)
      (fun h => hne (Fin.ext (Nat.add_left_cancel (congrArg Prod.snd h)))) (.inl rfl) eq
  let free := Finset.range (2 * n + 3) \ Finset.univ.image star
  have hcard : free.card = 3 := by
    have sub : Finset.univ.image star ⊆ Finset.range (2 * n + 3) := by
      intro k hk
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (hlt _ (hs _ i.isLt))
    rw [Finset.card_sdiff_of_subset sub, Finset.card_range,
      Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    omega
  have avail (i) (hi : i < n) : paint (wire n i) ∈ free := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hlt _ (hw i hi)), fun h => ?_⟩
    obtain ⟨j, _, eq⟩ := Finset.mem_image.mp h
    refine hdiff _ (hs _ j.isLt) _ (hw i hi) (by simp [wire, spoke]; omega) ?_ eq
    exact .inr (.inr (.inr (.inr ⟨spoke n i, hs i (by omega),
      .inl ⟨.inl rfl, .inr rfl⟩⟩)))
  let renumber := Finset.equivFinOfCardEq hcard
  refine ⟨fun i => if hi : i < n then renumber ⟨_, avail i hi⟩ else 0, fun e he => ?_⟩
  obtain ⟨hi, hj, hne⟩ := hb e he
  simp only [dite_eq_left hi, dite_eq_left hj]
  intro eq
  refine hdiff _ (hw _ hi) _ (hw _ hj) (fun h => hne (congrArg Prod.fst h)) ?_
    (congrArg Subtype.val (renumber.injective eq))
  exact .inr (.inr (.inr (.inr ⟨e, mem_edges.mpr (.inl he), .inl ⟨.inl rfl, .inl rfl⟩⟩)))

/-! ### Writing an indexed family of edges in polynomial time

The loop has two unary fields: an offset `n` and a countdown `k`. Each step prepends one
encoded edge to the answer. A third field of `10 (n + k)²` zero bits shrinks by more than
that edge's length. A length check also makes the step nonexpanding on arbitrary strings,
as required by `IsPolyTime.iterate`.
-/

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polySize polyConst polyLengthLe)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open GraphColoring.Transducer (convF isPolyTime_convF)
open GraphColoring.Hardness (convF_encodeE gad gadget reduceCol_range)

-- The first field output by the graph transducer on an edgeless graph is its vertex count.
private theorem poly_count {x : Bits → Bits} (hx : IsPolyTime x) :
    IsPolyTime (fun s => bitEncode (x s).length) := by
  let st := fun (_ : Unit) (_ : Bool) => ((), [true])
  have he (s : Bits) : scan st (fun _ => [false]) () s = encodeE s.length [] := by
    rw [encodeE_eq]
    induction s with
    | nil => rfl
    | cons b s ih => simp only [scan, st, List.length_cons, List.replicate_succ, ih]; rfl
  convert ((hx.comp (polyScan st (fun _ => [false]) ())).comp isPolyTime_convF).comp
    polyFirstFrame using 2 with s
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, he, convF_encodeE]
  change _ = firstFrame (delimit (bitEncode ((x s).length + 3 * (0 : ℕ))) ++ _)
  rw [firstFrame_delimit, Nat.mul_zero, Nat.add_zero]

private def state (n k acc : Bits) : Bits :=
  delimit n ++ (delimit k ++ (delimit (List.replicate (10 * (n ++ k).length ^ 2) false) ++ acc))

private def output (s : Bits) := afterFrame (afterFrame (afterFrame s))

private def advance (p : ℕ → ℕ → ℕ × ℕ) (s : Bits) :=
  let n := firstFrame s
  let k := (firstFrame (afterFrame s)).tail
  state n k (delimit (bitEncode (p n.length k.length)) ++ output s)

private def step (p : ℕ → ℕ → ℕ × ℕ) (s : Bits) :=
  if (firstFrame (afterFrame s)).isEmpty then s
  else if decide ((advance p s).length ≤ s.length) then advance p s else s

private theorem poly_state {n k a : Bits → Bits} (hn : IsPolyTime n) (hk : IsPolyTime k)
    (ha : IsPolyTime a) : IsPolyTime (fun s => state (n s) (k s) (a s)) := by
  have hp := (polyAppend hn hk).comp (polySize (Polynomial.C 10 * Polynomial.X ^ 2))
  simp only [Function.comp_def, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X] at hp
  exact polyPack hn (polyPack hk (polyPack hp ha))

private theorem advance_length {p : ℕ → ℕ → ℕ × ℕ}
    (hb : ∀ n i, (p n i).1 ≤ 3 * (n + i) ∧ (p n i).2 ≤ 3 * (n + i))
    (n k a : Bits) (b : Bool) :
    (state n k (delimit (bitEncode (p n.length k.length)) ++ a)).length ≤
      (state n (b :: k) a).length := by
  obtain ⟨h₁, h₂⟩ := hb n.length k.length
  have he : (delimit (bitEncode (p n.length k.length))).length ≤
      18 * (n.length + k.length) + 3 := by
    apply (GraphColoring.Transducer.pairBits_length_le _ _).trans
    omega
  simp only [state, List.length_append, length_delimit, List.length_replicate,
    List.length_cons] at he ⊢
  nlinarith

private theorem emit_range {p : ℕ → ℕ → ℕ × ℕ}
    (hb : ∀ n i, (p n i).1 ≤ 3 * (n + i) ∧ (p n i).2 ≤ 3 * (n + i))
    (n k a : Bits) (t : ℕ) (ht : k.length ≤ t) :
    output ((step p)^[t] (state n k a)) =
      bitEncode ((List.range k.length).map (p n.length)) ++ a := by
  induction k generalizing t a with
  | nil =>
    have h : step p (state n [] a) = state n [] a := by simp [step, state]
    rw [Function.iterate_fixed h]
    simp only [output, state, afterFrame_delimit]
    rfl
  | cons b k ih =>
    cases t with
    | zero => simp at ht
    | succ t =>
      have h : step p (state n (b :: k) a) =
          state n k (delimit (bitEncode (p n.length k.length)) ++ a) := by
        have hlen := advance_length hb n k a b
        simp only [step, advance, output, state, firstFrame_delimit, afterFrame_delimit,
          List.isEmpty_cons, Bool.false_eq_true, ite_false, List.tail_cons, decide_eq_true_eq]
        exact ite_eq_left hlen
      rw [Function.iterate_succ_apply, h, ih _ t (by simpa using ht), List.length_cons,
        List.range_succ, List.map_append, bitEncode_eq_flatMap, bitEncode_eq_flatMap,
        List.flatMap_append]
      simp [List.append_assoc]

private theorem poly_range (p : ℕ → ℕ → ℕ × ℕ)
    (hb : ∀ n i, (p n i).1 ≤ 3 * (n + i) ∧ (p n i).2 ≤ 3 * (n + i))
    (hp : ∀ {x y : Bits → Bits}, IsPolyTime x → IsPolyTime y →
      IsPolyTime (fun s => bitEncode (p (x s).length (y s).length)))
    {n k : Bits → Bits} (hn : IsPolyTime n) (hk : IsPolyTime k) :
    IsPolyTime (fun s => bitEncode ((List.range (k s).length).map (p (n s).length))) := by
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hc := polyAfterFrame.comp polyFirstFrame
  have ho : IsPolyTime output := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have ha : IsPolyTime (advance p) := poly_state polyFirstFrame (hc.comp polyTail)
    (polyPack (hp polyFirstFrame (hc.comp polyTail)) ho)
  have hs : IsPolyTime (step p) := polyIte (hc.comp polyIsEmpty) hid
    (polyIte ((polyPair hid ha).comp polyLengthLe) ha hid)
  have hiter := hs.iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    simp only [step, decide_eq_true_eq]
    split_ifs <;> omega)
  convert ((poly_state hn hk (polyConst [])).comp hiter).comp ho using 2 with s
  simp only [Function.comp_apply, length_bitEncode_bits]
  rw [emit_range hb, List.append_nil]
  simp only [state, List.length_append, length_delimit]
  omega

/-! ### The reduction on bit strings -/

-- Three times the unary source length bounds both the number of vertices and the number
-- of edges after the six-edge replacement that makes the input simple.
private def width (s : Bits) := s ++ s ++ s

private def reduce (s : Bits) : Bits :=
  let n := (width s).length
  let old := firstFrame (afterFrame (convF s))
  delimit (bitEncode (3 * n + 1)) ++
    (delimit (old ++ (bitEncode ((List.range n).map (wire n)) ++
      bitEncode ((List.range (2 * n)).map (spoke n)))) ++ bitEncode (2 * n + 3))

private theorem poly_reduce : IsPolyTime reduce := by
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hn : IsPolyTime width := polyAppend (polyAppend hid hid) hid
  have triple (t : ℕ) : 3 * t = t + t + t := by omega
  have h₃ {x : Bits → Bits} (hx : IsPolyTime x) :
      IsPolyTime (fun s => bitEncode (3 * (x s).length)) := by
    simpa only [List.length_append, triple] using poly_count (polyAppend (polyAppend hx hx) hx)
  have hw := poly_range wire (by intro n i; simp only [wire]; omega)
    (fun hx hy => polyPack (poly_count hy) (by
      simpa only [List.length_append, wire] using poly_count (polyAppend hx hy))) hn hn
  have hs := poly_range spoke (by intro n i; simp only [spoke]; omega)
    (fun hx hy => polyPack (h₃ hx) (by
      simpa only [List.length_append, spoke] using poly_count (polyAppend hx hy))) hn
    (polyAppend hn hn)
  simp only [List.length_append, ← two_mul] at hs
  have hv : IsPolyTime (fun s => bitEncode (3 * (width s).length + 1)) := by
    simpa only [List.length_append, triple, List.length_cons, List.length_nil] using
      poly_count (polyAppend (polyAppend (polyAppend hn hn) hn) (polyConst [false]))
  have hk : IsPolyTime (fun s => bitEncode (2 * (width s).length + 3)) := by
    simpa only [List.length_append, two_mul, List.length_cons, List.length_nil] using
      poly_count (polyAppend (polyAppend hn hn) (polyConst [false, false, false]))
  exact polyPack hv (polyPack (polyAppend ((isPolyTime_convF.comp polyAfterFrame).comp
    polyFirstFrame) (polyAppend hw hs)) hk)

private theorem reduce_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    reduce (encodeE n es) = bitEncode (augment (width (encodeE n es)).length (gad n es)) := by
  simp only [reduce, convF_encodeE]
  let m := (width (encodeE n es)).length
  have h : firstFrame (afterFrame (bitEncode (GraphColoring.Hardness.target n es))) =
      bitEncode (gad n es) := by
    change firstFrame (afterFrame (delimit (bitEncode (n + 3 * es.length)) ++
      (delimit (bitEncode (gad n es)) ++ bitEncode (3 : ℕ)))) = _
    rw [afterFrame_delimit, firstFrame_delimit]
  rw [h]
  change _ = delimit (bitEncode (3 * m + 1)) ++ (delimit (bitEncode (edges m (gad n es))) ++
    bitEncode (2 * m + 3))
  simp only [edges, bitEncode_eq_flatMap, List.flatMap_append, m]

private theorem reduce_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = strongEdgeColoringDec (reduce (encodeE n es)) := by
  let m := (width (encodeE n es)).length
  have hs := GraphColoring.Hardness.wellFormed_target
    (n := n) (es := es) (fun e he => ⟨(hb _ he).1, (hb _ he).2.1⟩)
  simp only [GraphColoring.WellFormed, GraphColoring.Hardness.target] at hs
  have hsize : n + 3 * es.length ≤ m ∧ (gad n es).length ≤ m := by
    have bound (l : List (ℕ × ℕ)) (c : ℕ) :
        2 * l.length ≤ (edgeBits l).length ∧ (gad c l).length = 6 * l.length := by
      induction l generalizing c with
      | nil => simp [edgeBits, gad]
      | cons e l ih =>
        have := ih (c + 3)
        simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons,
          List.length_replicate, List.length_nil, gad, gadget] at this ⊢
        omega
    have := bound es n
    simp only [m, width, encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
    omega
  have good : WellFormed (m, gad n es, 3) := by
    refine ⟨hs.1, fun e he => ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hs.2 e he
    exact ⟨h₁.trans_le hsize.1, h₂.trans_le hsize.1, h₃, h₄⟩
  have hgood := wellFormed_augment good
  have hr : ∀ e ∈ gad n es, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2 := fun e he =>
    ⟨(good.2 e he).1, (good.2 e he).2.1, (good.2 e he).2.2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, reduce_encodeE]
  simp only [strongEdgeColoringDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [← GraphColoring.Hardness.colorable_target_iff hb]
  change _ ∧ (edgeGraph (n + 3 * es.length) (gad n es)).Colorable 3 ↔
    WellFormed (augment m (gad n es)) ∧ StrongEdgeColoringFeasible (augment m (gad n es))
  rw [colorable_iff_exists_colProper (fun e he =>
    ⟨(hs.2 e he).1, (hs.2 e he).2.1, (hs.2 e he).2.2.1⟩)]
  constructor
  · rintro ⟨-, c, hc⟩
    exact ⟨hgood, extend_coloring (fun e he => ⟨(hr _ he).1, (hr _ he).2.1⟩)
      hsize.2 hgood.1 hc⟩
  · exact fun h => ⟨fun e he => ⟨(hb _ he).1, (hb _ he).2.1⟩, restrict_coloring hr hgood.1 h.2⟩

/-- **SAT reduces to STRONG EDGE COLORING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Mahdian (2002); Hocquard, Ochem and Valicov (2013). -/
public theorem satDec_polyManyOneRed_strongEdgeColoring :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec strongEdgeColoringDec := by
  refine ⟨reduce ∘ reduceCol, isPolyTime_reduceCol.comp poly_reduce, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx]
  exact reduce_correct hb

end MetaMathlibExt.Complexity.NPComplete.StrongEdgeColoring
