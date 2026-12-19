/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackArcSetDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.SubsetSumCorrect
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.List.Sort

/-!
# SAT reduces to FEEDBACK ARC SET

The reductions in `Cslib.Complexity.Karp` take SAT to VERTEX-COVER. Split each vertex into
an input and an output, with an arc from input to output. An edge joins each endpoint's output
to the other's input. Together with the two split arcs this gives a directed four-cycle. In the
other direction, a cover gives a four-layer ordering whose only backward arcs are the split
arcs of the cover.

To generate the arc list, add a first row of ones to the adjacency bits. This lets the
polynomial-time `cliqueToDensest` converter enumerate vertices as well as edges: the extra
row lists one pair per vertex, including isolated vertices. The two labels corresponding to
the added vertex are unused.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackArcSet

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private def entry (i : ℕ) := 2 * (i + 1)
private def exit (i : ℕ) := 2 * (i + 1) + 1
private def splitArc (i : ℕ) := (entry i, exit i)
private def links (e : ℕ × ℕ) := [(exit e.1, entry e.2), (exit e.2, entry e.1)]

private def target (k n : ℕ) (es : List (ℕ × ℕ)) : FeedbackArcSetInstance :=
  (2 * (n + 1), (List.range n).reverse.map splitArc ++ es.flatMap links, k)

private theorem target_wellFormed {k n : ℕ} {es : List (ℕ × ℕ)} (hd : es.Nodup)
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) : WellFormed (target k n es) := by
  unfold WellFormed target
  dsimp only
  constructor
  · rw [List.nodup_append, List.nodup_flatMap]
    refine ⟨List.Nodup.map (by intro a b h; simp [splitArc, entry] at h; omega)
      (List.nodup_reverse.mpr List.nodup_range), ⟨?_, List.Pairwise.imp_of_mem ?_ hd⟩, ?_⟩
    · intro e h
      have := he e h
      simp [links, exit]
      omega
    · intro a b ha hb hab
      have := he a ha
      have := he b hb
      change (links a).Disjoint (links b)
      rw [List.disjoint_left]
      intro p hp hp'
      simp only [links, List.mem_cons, List.not_mem_nil, or_false] at hp hp'
      rcases hp with rfl | rfl <;> simp [entry, exit, Prod.ext_iff] at hp' hab <;> omega
    · intro a ha b hb
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨e, _, h⟩ := List.mem_flatMap.mp hb
      simp only [links, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp [splitArc, entry, exit] <;> omega
  · intro a ha
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      simp at hi
      simp only [splitArc, entry, exit]
      omega
    · obtain ⟨e, he', h⟩ := List.mem_flatMap.mp h
      have := he e he'
      simp only [links, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp only [entry, exit] <;> omega

-- Put selected outputs first and selected inputs last. Unselected inputs precede
-- unselected outputs; two unselected vertices are never joined by an edge.
private def layer (S : Finset ℕ) (v : ℕ) : ℕ :=
  if v / 2 - 1 ∈ S then if v % 2 = 0 then 3 else 0
  else if v % 2 = 0 then 1 else 2

private theorem feasible_of_cover {k n : ℕ} {es : List (ℕ × ℕ)}
    (hw : WellFormed (target k n es)) (S : Finset ℕ) (hs : S.card ≤ k)
    (hc : ∀ e ∈ es, e.1 ∈ S ∨ e.2 ∈ S) : FeedbackArcSetFeasible (target k n es) := by
  let le := fun a b => decide (layer S a ≤ layer S b)
  let ord := (List.range (2 * (n + 1))).mergeSort le
  have hp : ord.Perm (List.range (2 * (n + 1))) := List.mergeSort_perm _ _
  have ho : ord.Pairwise (fun a b => layer S a ≤ layer S b) := by
    simpa only [le, decide_eq_true_eq] using List.pairwise_mergeSort (le := le)
      (by simp only [le, decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [le, Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => le_total _ _)
      (List.range (2 * (n + 1)))
  refine ⟨ord, hp, ?_⟩
  rw [← List.toFinset_card_of_nodup (hw.1.filter _)]
  refine le_trans (Finset.card_le_card (t := S.image splitArc) ?_)
    (Finset.card_image_le.trans hs)
  intro a ha
  obtain ⟨hm, hb⟩ := List.mem_filter.mp (List.mem_toFinset.mp ha)
  obtain ⟨hu, hv, _⟩ := hw.2 a hm
  have h := List.pairwise_iff_getElem.mp ho _ _
    (List.idxOf_lt_length_of_mem (hp.mem_iff.mpr (List.mem_range.mpr hv)))
    (List.idxOf_lt_length_of_mem (hp.mem_iff.mpr (List.mem_range.mpr hu))) (of_decide_eq_true hb)
  rw [List.getElem_idxOf, List.getElem_idxOf] at h
  have hi (i : ℕ) : layer S (entry i) = if i ∈ S then 3 else 1 := by
    simp [layer, entry, Nat.mul_comm]
  have hu' (i : ℕ) : layer S (exit i) = if i ∈ S then 0 else 2 := by
    rw [layer, show exit i / 2 - 1 = i by unfold exit; omega,
      show exit i % 2 = 1 by unfold exit; omega]
    simp
  rcases List.mem_append.mp hm with h₁ | h₂
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h₁
    refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
    by_contra hn
    simp [splitArc, hi, hu', hn] at h
  · obtain ⟨e, he, ha'⟩ := List.mem_flatMap.mp h₂
    simp only [links, List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl <;> simp only [hi, hu'] at h <;>
      rcases hc e he with h' | h' <;> simp [h'] at h <;> split at h <;> omega

-- Charge each backward arc to the original vertex at its tail. The four-cycle
-- of every edge forces one of its endpoints to be charged.
private theorem cover_of_feasible {k n : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (h : FeedbackArcSetFeasible (target k n es)) :
    ∃ S : Finset ℕ, S.card ≤ k ∧ ∀ e ∈ es, e.1 ∈ S ∨ e.2 ∈ S := by
  obtain ⟨ord, hp, hb⟩ := h
  let bad := (target k n es).2.1.filter fun e => decide (ord.idxOf e.2 < ord.idxOf e.1)
  let S := bad.toFinset.image fun e => e.1 / 2 - 1
  refine ⟨S, Finset.card_image_le.trans ((List.toFinset_card_le bad).trans hb), ?_⟩
  have forward {u v : ℕ} (hm : (u, v) ∈ (target k n es).2.1) (hn : u / 2 - 1 ∉ S) :
      ord.idxOf u ≤ ord.idxOf v := by
    by_contra! hlt
    exact hn (Finset.mem_image.mpr ⟨(u, v), List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨hm, decide_eq_true hlt⟩), rfl⟩)
  have split (i : ℕ) (hi : i < n) (hn : i ∉ S) : ord.idxOf (entry i) ≤ ord.idxOf (exit i) :=
    forward (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i, by simp [hi], rfl⟩)))
      (by rwa [show entry i / 2 - 1 = i by unfold entry; omega])
  intro e hmem
  obtain ⟨h₁, h₂⟩ := he e hmem
  by_contra! hn
  have h₃ := split e.1 (h₁.trans h₂) hn.1
  have h₄ := split e.2 h₂ hn.2
  have link (u v : ℕ) (hl : (exit u, entry v) ∈ links e) (hu : u ∉ S) :=
    forward (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨e, hmem, hl⟩)))
      (by rwa [show exit u / 2 - 1 = u by unfold exit; omega])
  have h₅ := link e.1 e.2 (by simp [links]) hn.1
  have h₆ := link e.2 e.1 (by simp [links]) hn.2
  have hm : entry e.1 ∈ ord := hp.mem_iff.mpr (List.mem_range.mpr (by
    change entry e.1 < 2 * (n + 1)
    unfold entry
    omega))
  have := (List.idxOf_inj hm).mp (h₃.antisymm (h₅.trans (h₄.trans h₆)))
  unfold entry exit at this
  omega

-- View the converter's filterMap as a projection of the selected pairs, to use
-- the nodup and indexed-cover theorems on the original pair list.
private theorem selected (n : ℕ) (bits : List Bool) :
    edgesOfBits n bits = (((pairs n).zip bits).filter Prod.snd).map Prod.fst := by
  rw [edgesOfBits, markedEdges, ← List.filterMap_eq_filter, List.map_filterMap]
  congr 1
  funext p
  rcases p with ⟨p, _ | _⟩ <;> rfl

private theorem accepts_target {k n : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (hk : k ≤ n) :
    vertexCoverDec (encodeKG k n bits) =
      feedbackArcSetDec (bitEncode (target k n (edgesOfBits n bits))) := by
  classical
  have hsub : (edgesOfBits n bits).Sublist (pairs n) := by
    rw [selected]
    conv_rhs => rw [← List.map_fst_zip (l₂ := bits) hb.ge]
    exact List.filter_sublist.map _
  have he (e : ℕ × ℕ) (h : e ∈ edgesOfBits n bits) : e.1 < e.2 ∧ e.2 < n :=
    mem_pairs.mp (hsub.subset h)
  have hw := target_wellFormed (k := k) ((pairs_nodup n).sublist hsub) he
  have cover {s : Finset (Fin n)} {S : Finset ℕ} (hs : ∀ i : Fin n, i ∈ s ↔ i.val ∈ S) :
      (toGraph n bits).IsVertexCover (s : Set (Fin n)) ↔
        ∀ e ∈ edgesOfBits n bits, e.1 ∈ S ∨ e.2 ∈ S := by
    rw [isVertexCover_toGraph_iff hb hs, selected, List.forall_mem_map,
      List.forall_mem_filter, List.forall_mem_iff_getElem]
    simp only [List.length_zip, hb, min_self, List.getElem_zip]
    exact forall_congr' fun q => forall_congr' fun hq => by
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show q < bits.length by omega), Option.getD_some]
  rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hb]
  simp only [feedbackArcSetDec, bitDecode_bitEncode, decide_eq_true_eq, and_iff_right hw]
  constructor
  · rintro ⟨s, rfl, h⟩
    exact feasible_of_cover hw (s.image Fin.val) Finset.card_image_le
      ((cover (by simp [Fin.val_inj])).mp h)
  · intro h
    obtain ⟨S, hS, hcov⟩ := cover_of_feasible he h
    let s := S.preimage (Fin.val : Fin n → ℕ) Fin.val_injective.injOn
    have hs : s.card ≤ k := by
      rw [Finset.card_preimage]
      exact (Finset.card_filter_le _ _).trans hS
    obtain ⟨t, hst, _, ht⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hs
      (by simpa using hk)
    have hc := (cover (s := s) (S := S) (fun _ => Finset.mem_preimage)).mpr hcov
    exact ⟨t, ht, fun _ _ hadj => (hc hadj).imp (@hst _) (@hst _)⟩

/-! ### Turning the extra row and the original rows into arcs -/

private def wires (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  if p.1 = 0 then [splitArc (p.2 - 1)] else links (p.1 - 1, p.2 - 1)

private theorem wires_edges (n : ℕ) (bits : List Bool) :
    (edgesOfBits (n + 1) (List.replicate n true ++ bits)).flatMap wires =
      (target 0 n (edgesOfBits n bits)).2.1 := by
  rw [selected, KGVerify.pairs_succ, List.zip_append (by simp), List.filter_append,
    List.map_append, List.flatMap_append, selected]
  have hr : List.replicate n true = (List.range n).reverse.map (fun _ => true) := by simp
  rw [hr, List.zip_map', List.zip_map_left, List.filter_map, List.filter_map]
  simpa [target, List.flatMap_map, Function.comp_def, Prod.map, wires, -List.map_reverse] using
    (List.map_eq_flatMap (f := splitArc) (l := (List.range n).reverse)).symm

private abbrev Bits := List Bool

-- On binary payloads, the low bit selects the input (false) or output (true).
private def emit (p : Bits) : Bits :=
  let a := firstFrame p
  let b := afterFrame p
  if a.isEmpty then delimit (delimit (false :: b) ++ true :: b)
  else delimit (delimit (true :: a) ++ false :: b) ++ delimit (delimit (true :: b) ++ false :: a)

private theorem poly_emit : IsPolyTime emit := by
  have pref (b : Bool) {f : Bits → Bits} (h : IsPolyTime f) : IsPolyTime (fun x => b :: f x) :=
    polyAppend (polyConst [b]) h
  have arc (b : Bool) {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :=
    (polyPack (pref b hf) (pref (!b) hg)).comp polyDelimit
  exact polyIte (polyFirstFrame.comp polyIsEmpty) (arc false polyAfterFrame polyAfterFrame)
    (polyAppend (arc true polyFirstFrame polyAfterFrame) (arc true polyAfterFrame polyFirstFrame))

private theorem emit_correct (p : ℕ × ℕ) (hp : 0 < p.2) (es : List (ℕ × ℕ)) :
    emit (bitEncode p) ++ bitEncode es = bitEncode (wires p ++ es) := by
  obtain ⟨a, b⟩ := p
  change 0 < b at hp
  change emit (delimit (encodeNat a) ++ encodeNat b) ++ _ = _
  have code (i j : ℕ) : bitEncode (i, j) = delimit (encodeNat i) ++ encodeNat j := rfl
  cases a with
  | zero =>
    simp [emit, wires, splitArc, entry, exit, bitEncode_cons, code, Nat.sub_add_cancel hp,
      Emit3.encodeNat_bit0 b hp, Emit3.encodeNat_bit1, show encodeNat 0 = [] from rfl]
  | succ a =>
    have hn : encodeNat (a + 1) ≠ [] := by simp [Emit3.encodeNat_eq_nil]
    simp [emit, wires, links, entry, exit, bitEncode_cons, code, Nat.sub_add_cancel hp,
      Emit3.encodeNat_bit0 b hp, Emit3.encodeNat_bit0 (a + 1) (by omega), Emit3.encodeNat_bit1,
      List.isEmpty_iff, hn, List.append_assoc]

-- Double framing pays for duplicating the endpoints: deleting a pair frees
-- four times its encoded length. Only constant growth per step is left, even
-- when the starting string is not a valid loop state.
private def state (remaining acc : Bits) := delimit (delimit remaining) ++ acc

private def step (s : Bits) : Bits :=
  let r := firstFrame (firstFrame s)
  state (afterFrame r) (afterFrame s ++ if r.isEmpty then [] else emit (firstFrame r))

private theorem poly_step : IsPolyTime step := by
  have hr := polyFirstFrame.comp polyFirstFrame
  exact polyPack ((hr.comp polyAfterFrame).comp polyDelimit)
    (polyAppend polyAfterFrame (polyIte (hr.comp polyIsEmpty) (polyConst [])
      ((hr.comp polyFirstFrame).comp poly_emit)))

private theorem step_bound (s : Bits) : (step s).length ≤ s.length + 21 := by
  let r := firstFrame (firstFrame s)
  have hr : 4 * r.length + (afterFrame s).length ≤ s.length := by
    have := length_frames s
    have := length_frames (firstFrame s)
    unfold r
    omega
  have he (p : Bits) : (emit p).length ≤ 6 * p.length + 18 := by
    have := length_frames p
    unfold emit
    dsimp only
    split <;> simp only [List.length_append, length_delimit, List.length_cons] <;> omega
  have := he (firstFrame r)
  have := length_frames r
  change (state (afterFrame r)
    (afterFrame s ++ if r.isEmpty then [] else emit (firstFrame r))).length ≤ _
  unfold state
  split <;> simp only [List.length_append, length_delimit, List.length_nil] <;> omega

private def translate (x : Bits) : Bits :=
  let s := state x []
  afterFrame (step^[(bitEncode s).length + 1] s)

private theorem poly_translate : IsPolyTime translate := by
  have hi : IsPolyTime (fun x => state x []) :=
    polyPack polyDelimit (polyConst [])
  have ht := poly_step.iterate 63 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := step_bound s
    omega)
  exact (hi.comp ht).comp polyAfterFrame

private theorem translate_correct (es : List (ℕ × ℕ)) (h : ∀ e ∈ es, 0 < e.2) :
    translate (bitEncode es) = bitEncode (es.flatMap wires) := by
  have nil : bitEncode ([] : List (ℕ × ℕ)) = [] := rfl
  have first (x : Bits) : firstFrame (delimit x) = x := by
    simpa using firstFrame_delimit x []
  have run (ps : List (ℕ × ℕ)) (hp : ∀ e ∈ ps, 0 < e.2) (acc : Bits) (t : ℕ)
      (ht : (bitEncode ps).length ≤ t) :
      step^[t] (state (bitEncode ps) acc) = state [] (acc ++ bitEncode (ps.flatMap wires)) := by
    induction ps generalizing acc t with
    | nil =>
      have fix : step (state [] acc) = state [] acc := by simp [step, state, first]
      simp only [List.flatMap_nil, nil, List.append_nil]
      exact Function.iterate_fixed fix t
    | cons p ps ih =>
      rw [bitEncode_cons, List.length_append, length_delimit] at ht
      obtain _ | t := t
      · omega
      have hs : step (state (bitEncode (p :: ps)) acc) =
          state (bitEncode ps) (acc ++ emit (bitEncode p)) := by
        simp [step, state, first, bitEncode_cons, List.isEmpty_iff, SSVerify.delimit_ne_nil]
      rw [Function.iterate_succ_apply, hs, ih (fun e he => hp e (by simp [he])) _ t (by omega),
        List.append_assoc, emit_correct p (hp p (by simp)), List.flatMap_cons]
  unfold translate
  dsimp only
  rw [run es h _ _ (by
    simp only [state, length_bitEncode_bits, List.length_append, length_delimit]
    omega)]
  simp [state]

/-! ### The reduction on bit strings -/

-- Two scans emit the header with n increased by one, then the new row and the old bits.
-- The states record whether we are reading k, n, or the adjacency bits.
private def rowStep (header : Bool) : Option Bool → Bool → Option Bool × Bits
  | some false, true => (some false, if header then [true] else [])
  | some false, false => (some true, if header then [false, true] else [])
  | some true, true => (some true, [true])
  | some true, false => (none, if header then [false] else [])
  | none, b => (none, if header then [] else [b])

private def augment (x : Bits) :=
  scan (rowStep true) (fun _ => []) (some false) x ++
    scan (rowStep false) (fun _ => []) (some false) x

private theorem augment_encode (k n : ℕ) (bits : Bits) :
    augment (encodeKG k n bits) = encodeKG k (n + 1) (List.replicate n true ++ bits) := by
  have tail (b : Bool) : scan (rowStep b) (fun _ => []) none bits = if b then [] else bits := by
    induction bits with
    | nil => simp [scan]
    | cons x xs ih => cases b <;> simp_all [scan, rowStep]
  have row (b : Bool) : scan (rowStep b) (fun _ => []) (some true)
      (List.replicate n true ++ false :: bits) = List.replicate n true ++
        (if b then [false] else bits) := by
    induction n with
    | zero => cases b <;> simp [scan, rowStep, tail]
    | succ n ih => simp [List.replicate_succ, scan, rowStep, ih]
  induction k with
  | zero => simp [augment, encodeKG, scan, rowStep, row, List.replicate_succ]
  | succ k ih =>
    unfold augment encodeKG at ih ⊢
    rw [List.replicate_succ (n := k)]
    exact congrArg (true :: ·) ih

-- The converter returns (n + 1, pairs, k, choose k 2), or [] for a malformed matrix.
-- Discard its last field and require k < n + 1, since VERTEX-COVER asks for *exactly* k.
private def project (s : Bits) : Bits :=
  let m := firstFrame s
  let ps := firstFrame (afterFrame s)
  let k := firstFrame (afterFrame (afterFrame s))
  if decide (decodeNat k < decodeNat m) then delimit (false :: m) ++ (delimit (translate ps) ++ k)
  else []

private def reduce := project ∘ cliqueToDensest ∘ augment

private theorem poly_reduce : IsPolyTime reduce := by
  have ha : IsPolyTime augment := polyAppend (polyScan _ _ _) (polyScan _ _ _)
  have hk := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hp : IsPolyTime project :=
    polyIte (polyNatLt hk polyFirstFrame)
      (polyPack (polyAppend (polyConst [false]) polyFirstFrame)
        (polyPack ((polyAfterFrame.comp polyFirstFrame).comp poly_translate) hk)) (polyConst [])
  exact (ha.comp CliqueReduction.isPolyTime_cliqueToDensest).comp hp

private theorem reduce_correct (k n : ℕ) (bits : Bits) :
    vertexCoverDec (encodeKG k n bits) = feedbackArcSetDec (reduce (encodeKG k n bits)) := by
  simp only [reduce, Function.comp_apply, augment_encode, cliqueToDensest, decodeKG_encodeKG,
    List.length_append, List.length_replicate, length_pairs_succ]
  by_cases hb : bits.length = (pairs n).length
  · rw [ite_eq_left (by omega)]
    let ps := edgesOfBits (n + 1) (List.replicate n true ++ bits)
    change _ = feedbackArcSetDec (project (delimit (encodeNat (n + 1)) ++
      (delimit (bitEncode ps) ++ (delimit (encodeNat k) ++ encodeNat (k.choose 2)))))
    simp only [project, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
      decide_eq_true_eq, Nat.lt_succ_iff]
    by_cases hk : k ≤ n
    · have hpos : ∀ e ∈ ps, 0 < e.2 := by
        intro e he
        rw [show ps = _ from selected (n + 1) (List.replicate n true ++ bits)] at he
        obtain ⟨⟨p, b⟩, hm, rfl⟩ := List.mem_map.mp he
        exact Nat.zero_lt_of_lt (mem_pairs.mp (List.of_mem_zip (List.mem_filter.mp hm).1).1).1
      rw [ite_eq_left hk, translate_correct ps hpos, wires_edges,
        ← Emit3.encodeNat_bit0 _ (by omega)]
      exact accepts_target hb hk
    · rw [ite_eq_right hk, show feedbackArcSetDec [] = false from rfl, Bool.eq_false_iff, ne_eq,
        vertexCoverDec, kgDec_encodeKG_eq_true]
      rintro ⟨_, s, rfl, _⟩
      exact hk (by simpa using Finset.card_le_univ s)
  · rw [ite_eq_right (by omega), show project [] = [] from rfl,
      show feedbackArcSetDec [] = false from rfl, Bool.eq_false_iff, ne_eq, vertexCoverDec,
      kgDec_encodeKG_eq_true]
    exact fun h => hb h.1

/-- **SAT reduces to FEEDBACK ARC SET.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), FEEDBACK ARC SET; R. M. Karp, "Reducibility among combinatorial problems"
(1972). -/
public theorem satDec_polyManyOneRed_feedbackArcSet :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec feedbackArcSetDec := by
  refine ⟨reduce ∘ isToVc ∘ flipKG ∘ reduceClique, isPolyTime_reduceClique.comp
    (isPolyTime_flipKG.comp (isPolyTime_isToVc.comp poly_reduce)), fun x => ?_⟩
  simp only [Function.comp_apply, satDec_eq_cliqueDec_reduceClique, cliqueDec_eq_indSetDec_flipKG,
    indSetDec_eq_vertexCoverDec_isToVc]
  -- Even a failed parse in the previous reduction gives an encoded instance (noKG).
  unfold isToVc
  split
  · split <;> exact reduce_correct _ _ _
  · exact reduce_correct 1 0 []

end MetaMathlibExt.Complexity.NPComplete.FeedbackArcSet
