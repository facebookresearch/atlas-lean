/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.AllKSimplicialRecognitionDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to all-k-simplicial graph recognition

`satDec_polyManyOneRed_allKSimplicialRecognition` uses the complement of a graph
together with a universal vertex. Additional leaves at that vertex reserve all
but three labels in its neighborhood.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.AllKSimplicialRecognition

section Helpers

open Cslib.Complexity Cslib.Complexity.Karp MetaMathlibExt.ComplexityTheory
open BitstringEncoding Computability Function
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)
open GraphColoring.Hardness GraphColoring.Transducer

private abbrev Bits := List Bool

private lemma polySelf : IsPolyTime (fun x : Bits => x) :=
  isPolyTime_dup.comp isPolyTime_fst

private def shrink (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s else delimit (firstFrame s).tail ++ (afterFrame s).tail

private lemma shrink_run (x y : Bits) (t : ℕ) (ht : x.length ≤ t) :
    afterFrame (shrink^[t] (delimit x ++ y)) = y.drop x.length := by
  induction x generalizing y t with
  | nil =>
    have h : shrink (delimit [] ++ y) = delimit [] ++ y := by simp [shrink]
    rw [iterate_fixed h]
    simp
  | cons b x ih =>
    cases t with
    | zero => simp at ht
    | succ t =>
      rw [iterate_succ_apply]
      simp only [shrink, firstFrame_delimit, afterFrame_delimit, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.length_cons] at *
      rw [ih _ t (by omega), ← List.drop_one, List.drop_drop, Nat.add_comm]

private lemma polyDrop {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime (fun s => (y s).drop (x s).length) := by
  have hs : IsPolyTime shrink := polyIte (polyFirstFrame.comp polyIsEmpty) polySelf
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := hs.iterate 3 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold shrink
    split
    · omega
    · have := length_frames s
      rw [List.length_append, length_delimit, List.length_tail, List.length_tail]
      omega)
  convert ((polyPack hx hy).comp hi).comp polyAfterFrame using 2 with s
  refine (shrink_run _ _ _ ?_).symm
  rw [length_bitEncode_bits, List.length_append, length_delimit]
  omega

-- The counter descends while the accumulator grows at its front. Two padding
-- bits pay for each new bit in the framed accumulator.
private def state (c i a p : Bits) := delimit c ++ (delimit i ++ (delimit a ++ p))

private def advance (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  let c := firstFrame s
  let i := firstFrame (afterFrame s)
  let r := afterFrame (afterFrame s)
  let b := f c i.tail.length
  state c i.tail (b ++ firstFrame r) ((afterFrame r).drop (b ++ b).length)

private def step (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  if (firstFrame (afterFrame s)).isEmpty then s
  else if decide ((advance f s).length ≤ s.length) then advance f s else s

private lemma polyStep {f : Bits → ℕ → Bits}
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s).length) :
    IsPolyTime (step f) := by
  have hi := polyAfterFrame.comp polyFirstFrame
  have hr := polyAfterFrame.comp polyAfterFrame
  have hb : IsPolyTime fun s => f (firstFrame s) (firstFrame (afterFrame s)).tail.length := by
    simpa only [comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack polyFirstFrame (hi.comp polyTail)).comp hf
  have ha : IsPolyTime (advance f) :=
    polyPack polyFirstFrame (polyPack (hi.comp polyTail)
      (polyPack (polyAppend hb (hr.comp polyFirstFrame))
        (polyDrop (polyAppend hb hb) (hr.comp polyAfterFrame))))
  exact polyIte (hi.comp polyIsEmpty) polySelf
    (polyIte ((polyPair polySelf ha).comp polyLengthLe) ha polySelf)

private def emit (f : Bits → ℕ → Bits) (c : Bits) (n : ℕ) :=
  (List.range n).flatMap (f c)

private def output (s : Bits) := firstFrame (afterFrame (afterFrame s))

private lemma loop_run (f : Bits → ℕ → Bits) (c : Bits) (M : ℕ)
    (i a p : Bits) (t : ℕ) (ht : i.length ≤ t)
    (hb : ∀ j < i.length, (f c j).length ≤ M) (hp : i.length * (M + M) ≤ p.length) :
    output ((step f)^[t] (state c i a p)) = emit f c i.length ++ a := by
  induction i generalizing a p t with
  | nil =>
    have h : step f (state c [] a p) = state c [] a p := by
      simp only [step, state, afterFrame_delimit, firstFrame_delimit, List.isEmpty_nil, ite_true]
    rw [iterate_fixed h]
    simp only [output, state, afterFrame_delimit, firstFrame_delimit, emit,
      List.length_nil, List.range_zero, List.flatMap_nil, List.nil_append]
  | cons b i ih =>
    cases t with
    | zero => simp at ht
    | succ t =>
      let z := f c i.length
      have hz : z.length ≤ M := hb _ (by simp)
      rw [List.length_cons, Nat.succ_mul] at hp
      have he : advance f (state c (b :: i) a p) =
          state c i (z ++ a) (p.drop (z ++ z).length) := by
        simp only [advance, state, afterFrame_delimit, firstFrame_delimit, List.tail_cons, z]
      have hl : (advance f (state c (b :: i) a p)).length ≤ (state c (b :: i) a p).length := by
        rw [he]
        simp only [state, List.length_append, length_delimit, List.length_cons, List.length_drop]
        omega
      have hs : step f (state c (b :: i) a p) = state c i (z ++ a) (p.drop (z ++ z).length) := by
        unfold step
        rw [ite_eq_right (by simp only [state, afterFrame_delimit, firstFrame_delimit,
          List.isEmpty_cons, Bool.false_eq_true, not_false_eq_true]),
          ite_eq_left (decide_eq_true hl), he]
      rw [iterate_succ_apply, hs, ih _ _ t (by simpa using ht)
        (fun j hj => hb j (by simp; omega)) (by rw [List.length_drop, List.length_append]; omega)]
      simp [emit, List.range_succ, z]

private lemma polyEmit {f : Bits → ℕ → Bits}
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s).length)
    {c i : Bits → Bits} (hc : IsPolyTime c) (hi : IsPolyTime i) :
    IsPolyTime fun s => emit f (c s) (i s).length := by
  obtain ⟨q, hq⟩ := hf.length_bound
  let pad (x : Bits) := List.replicate ((Polynomial.X * (q + q)).eval x.length) false
  let start (s : Bits) := state (c s) (i s) [] (pad (delimit (c s) ++ i s))
  have hstart : IsPolyTime start := polyPack hc (polyPack hi
    (polyPack (polyConst []) ((polyPack hc hi).comp (polySize _))))
  have hit := (polyStep hf).iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold step
    simp only [decide_eq_true_eq]
    split_ifs <;> omega)
  have ho : IsPolyTime output := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  convert (hstart.comp hit).comp ho using 2 with s
  let x := delimit (c s) ++ i s
  have hb : ∀ j < (i s).length, (f (c s) j).length ≤ q.eval x.length := by
    intro j hj
    have h := hq (delimit (c s) ++ List.replicate j false)
    simp only [firstFrame_delimit, afterFrame_delimit, List.length_append,
      List.length_replicate] at h
    exact h.trans (TM2Composition.eval_mono q (by unfold x; rw [List.length_append]; omega))
  symm
  apply (loop_run f (c s) (q.eval x.length) (i s) [] (pad x)
    ((bitEncode (start s)).length + 1) ?_ hb ?_).trans (List.append_nil _)
  · rw [length_bitEncode_bits]
    simp only [start, state, List.length_append, length_delimit]
    omega
  · simp only [pad, List.length_replicate, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_add]
    exact Nat.mul_le_mul_right _ (by unfold x; rw [List.length_append]; omega)

open Turing TM2Program in
private lemma polyBinary : IsPolyTime (fun x : Bits => encodeNat x.length) := by
  let c := PolynomialEncoding.UnaryNat.component false
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨w, U, hr, ho, _⟩ := PolynomialEncoding.UnaryNat.run_raw x.length [] false S
    (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨w, U, by simpa [c, S, PolynomialEncoding.UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

private abbrev Edges := List (ℕ × ℕ)

private def samePair (u v : Bits) :=
  decide (decodeNat (firstFrame u) = decodeNat (firstFrame v)) &&
    decide (decodeNat (afterFrame u) = decodeNat (afterFrame v))

private lemma polyMember {a b e : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (he : IsPolyTime e) :
    IsPolyTime fun s => anyF samePair (delimit (a s) ++ b s) (e s) :=
  polyAnyF (P := samePair) (IsPolyTime.combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame)))
    (polyPack ha hb) he

private lemma member_eq (i j : ℕ) (es : Edges) :
    anyF samePair (delimit (encodeNat i) ++ encodeNat j) (bitEncode es) =
      decide ((i, j) ∈ es) := by
  change anyF _ _ ((es.map bitEncode |>.map delimit).flatten) = _
  rw [anyF, undelimitBlocks_flatten_delimit]
  have h (u v : ℕ) : samePair (delimit (encodeNat i) ++ encodeNat j)
      (bitEncode (u, v)) = true ↔ i = u ∧ j = v := by
    change samePair _ (delimit (encodeNat u) ++ encodeNat v) = true ↔ _
    simp only [samePair, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
      Bool.and_eq_true, decide_eq_true_eq]
  apply Bool.eq_iff_iff.2
  simp only [List.any_map, List.any_eq_true, Function.comp_apply, decide_eq_true_eq,
    Prod.exists, h]
  constructor
  · rintro ⟨u, v, hm, rfl, rfl⟩
    exact hm
  · intro hm
    exact ⟨i, j, hm, rfl, rfl⟩

private def entry (c : Bits) (j : ℕ) : Bits :=
  let a := encodeNat j
  let b := firstFrame c
  let es := afterFrame c
  if anyF samePair (delimit a ++ b) es || anyF samePair (delimit b ++ a) es then []
  else delimit (delimit a ++ b)

private def row (es : Bits) (i : ℕ) :=
  emit entry (delimit (encodeNat i) ++ es) i

private lemma polyRow : IsPolyTime (fun s => row (firstFrame s) (afterFrame s).length) := by
  have hj := polyAfterFrame.comp polyBinary
  have hi := polyFirstFrame.comp polyFirstFrame
  have he := polyFirstFrame.comp polyAfterFrame
  have h : IsPolyTime fun s => entry (firstFrame s) (afterFrame s).length :=
    polyIte (IsPolyTime.combine Bool.or (polyMember hj hi he) (polyMember hi hj he))
      (polyConst []) ((polyPack hj hi).comp polyDelimit)
  exact polyEmit h (polyPack hj polyFirstFrame) polyAfterFrame

private def spoke (b : Bits) (j : ℕ) := delimit (delimit (encodeNat j) ++ b)

private def transform (d : ℕ) (x : Bits) : Bits :=
  let m := 4 * x.length
  let es := firstFrame (afterFrame (convF x))
  delimit (encodeNat (m + d + 1)) ++
    (emit row es m ++ emit spoke (encodeNat (m + d)) (m + d))

private lemma polyTransform (d : ℕ) : IsPolyTime (transform d) := by
  have e : transform d = fun x => delimit (encodeNat (4 * x.length + d + 1)) ++
      (emit row (firstFrame (afterFrame (convF x))) (4 * x.length) ++
        emit spoke (encodeNat (4 * x.length + d)) (4 * x.length + d)) := rfl
  rw [e]
  have hm := polySize (Polynomial.C 4 * Polynomial.X)
  have hn := polySize (Polynomial.C 4 * Polynomial.X + Polynomial.C d)
  have hs := polySize (Polynomial.C 4 * Polynomial.X + Polynomial.C d + 1)
  have he := (isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame
  have hsp : IsPolyTime fun s => spoke (firstFrame s) (afterFrame s).length :=
    (polyPack (polyAfterFrame.comp polyBinary) polyFirstFrame).comp polyDelimit
  simpa only [transform, comp_def, List.length_replicate, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one] using
    polyPack (hs.comp polyBinary) (polyAppend (polyEmit polyRow he hm)
      (polyEmit hsp (hn.comp polyBinary) hn))

private def pairBlock (p : ℕ × ℕ) : Bits := delimit (delimit (encodeNat p.1) ++ encodeNat p.2)

private lemma bitEncode_edges (l : Edges) : bitEncode l = l.flatMap pairBlock := by
  change ((l.map bitEncode).map delimit).flatten = _
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, ih]
    rfl

private def compE (m : ℕ) (es : Edges) : Edges :=
  (List.range m).flatMap fun i => (List.range i).flatMap fun j =>
    if (j, i) ∈ es ∨ (i, j) ∈ es then [] else [(j, i)]

private def spokeE (h : ℕ) : Edges := (List.range h).map fun j => (j, h)

private def inst (m d : ℕ) (es : Edges) : AllKSimplicialRecognitionInstance :=
  (m + d + 1, compE m es ++ spokeE (m + d))

private lemma mem_compE {m : ℕ} {es : Edges} {a b : ℕ} :
    (a, b) ∈ compE m es ↔ b < m ∧ a < b ∧ (a, b) ∉ es ∧ (b, a) ∉ es := by
  simp only [compE, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, h⟩
    split_ifs at h with hc
    · simp at h
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hi, hj, fun h => hc (Or.inl h), fun h => hc (Or.inr h)⟩
  · rintro ⟨hb, ha, h1, h2⟩
    refine ⟨b, hb, a, ha, ?_⟩
    rw [ite_eq_right (by tauto)]
    simp

private lemma mem_inst {m d : ℕ} {es : Edges} {a b : ℕ} :
    (a, b) ∈ (inst m d es).2 ↔
      (b < m ∧ a < b ∧ (a, b) ∉ es ∧ (b, a) ∉ es) ∨ (b = m + d ∧ a < m + d) := by
  simp only [inst, List.mem_append, mem_compE, spokeE, List.mem_map, List.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro (h | ⟨j, hj, rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨rfl, hj⟩
  · rintro (h | ⟨rfl, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a, h, rfl, rfl⟩

private lemma lt_of_mem_inst {m d : ℕ} {es : Edges} {e : ℕ × ℕ} (he : e ∈ (inst m d es).2) :
    e.1 < e.2 ∧ e.2 < m + d + 1 := by
  rcases mem_inst.1 he with h | h <;> omega

private lemma nodup_inst (m d : ℕ) (es : Edges) : (inst m d es).2.Nodup := by
  have hsnd : ∀ i, ∀ e ∈ ((List.range i).flatMap fun j =>
      if (j, i) ∈ es ∨ (i, j) ∈ es then [] else [(j, i)]), e.2 = i := by
    intro i e he
    simp only [List.mem_flatMap] at he
    obtain ⟨j, -, he⟩ := he
    split_ifs at he
    · simp at he
    · simp only [List.mem_singleton] at he
      rw [he]
  have hc : (compE m es).Nodup := by
    refine List.nodup_flatMap.2 ⟨fun i _ => List.nodup_flatMap.2 ⟨fun j _ => ?_, ?_⟩, ?_⟩
    · split_ifs <;> simp
    · refine (List.nodup_range).imp fun {j j'} hjj => ?_
      rw [Function.onFun, List.disjoint_left]
      intro e h1 h2
      split_ifs at h1 h2 <;> simp_all
    · refine (List.nodup_range).imp fun {i i'} hii => ?_
      rw [Function.onFun, List.disjoint_left]
      intro e h1 h2
      exact hii ((hsnd i e h1).symm.trans (hsnd i' e h2))
  have hs : (spokeE (m + d)).Nodup :=
    List.nodup_range.map fun j j' h => (Prod.mk.inj h).1
  refine List.nodup_append.2 ⟨hc, hs, fun e h1 e' h2 => ?_⟩
  obtain ⟨a, b⟩ := e
  obtain ⟨a', b'⟩ := e'
  have := mem_compE.1 h1
  simp only [spokeE, List.mem_map, List.mem_range, Prod.mk.injEq] at h2
  rintro ⟨⟩
  omega

private lemma wellFormed_inst (m d : ℕ) (es : Edges) : WellFormed (inst m d es) := by
  refine ⟨nodup_inst m d es, fun e he => ?_⟩
  have h := lt_of_mem_inst he
  refine ⟨by simp only [inst]; omega, by simp only [inst]; omega, by omega, fun hr => ?_⟩
  have := lt_of_mem_inst hr
  omega

private lemma adj_inst {m d : ℕ} {es : Edges} (x y : Fin (m + d + 1)) :
    (Graph (inst m d es)).Adj x y ↔
      (x.val < m ∧ y.val < m ∧ x.val ≠ y.val ∧ (x.val, y.val) ∉ es ∧ (y.val, x.val) ∉ es) ∨
        (x.val = m + d ∧ y.val < m + d) ∨ (y.val = m + d ∧ x.val < m + d) := by
  change (edgeGraph (m + d + 1) (inst m d es).2).Adj x y ↔ _
  rw [edgeGraph, SimpleGraph.fromRel_adj, mem_inst, mem_inst, ne_eq, Fin.ext_iff]
  constructor
  · rintro ⟨hne, (⟨h1, h2, h3, h4⟩ | h) | (⟨h1, h2, h3, h4⟩ | h)⟩
    · exact Or.inl ⟨by omega, h1, hne, h3, h4⟩
    · omega
    · exact Or.inl ⟨h1, by omega, hne, h4, h3⟩
    · omega
  · rintro (⟨h1, h2, hne, h3, h4⟩ | h | h)
    · refine ⟨hne, ?_⟩
      rcases Nat.lt_or_gt_of_ne hne with hl | hl
      · exact Or.inl (Or.inl ⟨h2, hl, h3, h4⟩)
      · exact Or.inr (Or.inl ⟨h1, hl, h4, h3⟩)
    · exact ⟨by omega, Or.inr (Or.inr h)⟩
    · exact ⟨by omega, Or.inl (Or.inr h)⟩

private lemma simplicial_of_col {k m : ℕ} (hk : 3 ≤ k) {es : Edges} {col : ℕ → Fin 3}
    (hc : ColProper col es) : IsAllKSimplicial k (Graph (inst m (k - 3) es)) := by
  let lv : ℕ → ℕ := fun a => if a < m then (col a : ℕ) else if a < m + (k - 3) then a - m + 3
    else 0
  have hlv : ∀ a, a < m + (k - 3) + 1 → lv a < k := by
    intro a ha
    have := (col a).isLt
    simp only [lv]
    split_ifs <;> omega
  have key : ∀ x y : Fin (m + (k - 3) + 1), x ≠ y → lv x = lv y →
      (Graph (inst m (k - 3) es)).Adj x y := by
    intro x y hxy hl
    have hne : x.val ≠ y.val := Fin.val_injective.ne hxy
    have hx := x.isLt
    have hy := y.isLt
    have hcx := (col x).isLt
    have hcy := (col y).isLt
    rw [adj_inst]
    simp only [lv] at hl
    by_cases h1 : x.val < m <;> by_cases h2 : y.val < m
    · simp only [h1, h2, ↓reduceIte] at hl
      have hcol : col x = col y := Fin.ext hl
      exact Or.inl ⟨h1, h2, hne, fun he => hc _ he hcol, fun he => hc _ he hcol.symm⟩
    all_goals simp only [h1, h2, ↓reduceIte] at hl
    all_goals split_ifs at hl <;> omega
  intro v
  refine ⟨fun a => ⟨lv a.1, hlv _ a.1.isLt⟩, fun a b hab h => key _ _ ?_ ?_⟩
  · exact fun h => hab (Subtype.ext h)
  · exact congrArg Fin.val h

private lemma col_of_simplicial {k m : ℕ} (hk : 3 ≤ k) {es : Edges}
    (hb : ∀ e ∈ es, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2)
    (hs : IsAllKSimplicial k (Graph (inst m (k - 3) es))) : ∃ col, ColProper col es := by
  set d := k - 3 with hd
  let G := Graph (inst m d es)
  let hub : Fin (inst m d es).1 := ⟨m + d, show m + d < m + d + 1 by omega⟩
  obtain ⟨c, hc⟩ := hs hub
  let nb (a : ℕ) (ha : a < m + d) : {x // G.Adj hub x} :=
    ⟨⟨a, show a < m + d + 1 by omega⟩, (adj_inst _ _).2 (Or.inr (Or.inl ⟨rfl, ha⟩))⟩
  have hnb : ∀ a b (ha : a < m + d) (hb : b < m + d), a ≠ b → c (nb a ha) = c (nb b hb) →
      G.Adj ⟨a, show a < m + d + 1 by omega⟩ ⟨b, show b < m + d + 1 by omega⟩ :=
    fun a b ha hb hne h =>
    hc (nb a ha) (nb b hb) (fun h' => hne (congrArg (fun x => x.1.val) h')) h
  let lab : Fin d → Fin k := fun i => c (nb (m + i) (by omega))
  have hinj : Function.Injective lab := by
    intro i j h
    by_contra hij
    have hne : m + i.val ≠ m + j.val := fun h' => hij (Fin.ext (by omega))
    have := (adj_inst _ _).1 (hnb (m + i) (m + j) (by omega) (by omega) hne h)
    simp only at this
    omega
  let T := Finset.univ.image lab
  have hT : Tᶜ.card = 3 := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    omega
  let e := Finset.equivFinOfCardEq hT
  have hmem : ∀ a (ha : a < m), c (nb a (by omega)) ∈ Tᶜ := by
    intro a ha
    rw [Finset.mem_compl, Finset.mem_image]
    rintro ⟨i, -, hi⟩
    have := (adj_inst _ _).1 (hnb a (m + i) (by omega) (by omega) (by omega) hi.symm)
    simp only at this
    omega
  refine ⟨fun a => if ha : a < m then e ⟨_, hmem a ha⟩ else 0, fun p hp hcol => ?_⟩
  obtain ⟨h1, h2, hne⟩ := hb p hp
  simp only [h1, h2, dite_true] at hcol
  have := (adj_inst _ _).1
    (hnb p.1 p.2 (by omega) (by omega) hne (congrArg Subtype.val (e.injective hcol)))
  simp only at this
  rcases this with ⟨-, -, -, h, -⟩ | h | h
  · exact h hp
  all_goals omega

private lemma simplicial_iff {k m : ℕ} (hk : 3 ≤ k) {es : Edges}
    (hb : ∀ e ∈ es, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2) :
    IsAllKSimplicial k (Graph (inst m (k - 3) es)) ↔ ∃ col, ColProper col es :=
  ⟨col_of_simplicial hk hb, fun ⟨_, hc⟩ => simplicial_of_col hk hc⟩

private lemma transform_eq (d : ℕ) (x : Bits) (es : Edges)
    (hx : firstFrame (afterFrame (convF x)) = bitEncode es) :
    transform d x = bitEncode (inst (4 * x.length) d es) := by
  change _ = delimit (encodeNat _) ++ bitEncode (compE _ es ++ spokeE _)
  rw [bitEncode_edges, List.flatMap_append]
  simp only [transform, hx]
  congr 1
  congr 1
  · simp only [emit, compE, List.flatMap_assoc]
    refine List.flatMap_congr fun i _ => ?_
    simp only [row, emit]
    refine List.flatMap_congr fun j _ => ?_
    simp only [entry, firstFrame_delimit, afterFrame_delimit, member_eq, Bool.or_eq_true,
      decide_eq_true_eq]
    split_ifs <;> simp [pairBlock]
  · simp only [emit, spokeE, List.flatMap_map]
    rfl

private lemma length_encodeE (n : ℕ) (es : Edges) :
    n + 3 * es.length ≤ 4 * (encodeE n es).length := by
  have h : 2 * es.length ≤ (es.flatMap fun e : ℕ × ℕ =>
      List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      omega
  simp only [encodeE, List.length_append, List.length_replicate, List.length_cons]
  omega

private lemma conv_frame (n : ℕ) (es : Edges) :
    firstFrame (afterFrame (convF (encodeE n es))) = bitEncode (gad n es) := by
  rw [convF_encodeE]
  change firstFrame (afterFrame (delimit (bitEncode (n + 3 * es.length)) ++
    (delimit (bitEncode (gad n es)) ++ bitEncode (3 : ℕ)))) = _
  rw [afterFrame_delimit, firstFrame_delimit]

private lemma polyRed (d : ℕ) : IsPolyTime (transform d ∘ reduceCol) :=
  isPolyTime_reduceCol.comp (polyTransform d)

private lemma reduce_correct {k : ℕ} (hk : 3 ≤ k) (x : Bits) :
    Cslib.CookLevin.satDec x =
      allKSimplicialRecognitionDec k ((transform (k - 3) ∘ reduceCol) x) := by
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply]
  obtain ⟨n, es, h, hb⟩ := reduceCol_range x
  rw [h]
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  obtain ⟨-, hm⟩ := gad_good n es n le_rfl hb'
  have hlen := length_encodeE n es
  have ht : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hm e he).2.1, (hm e he).2.2.1, (hm e he).2.2.2.1⟩
  have ht' : ∀ e ∈ gad n es, e.1 < 4 * (encodeE n es).length ∧
      e.2 < 4 * (encodeE n es).length ∧ e.1 ≠ e.2 :=
    fun e he => ⟨by have := ht e he; omega, by have := ht e he; omega, (ht e he).2.2⟩
  rw [transform_eq _ _ _ (conv_frame n es), allKSimplicialRecognitionDec, bitDecode_bitEncode]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [col3Dec_encodeE_eq_true]
  change _ ↔ WellFormed _ ∧ IsAllKSimplicial k (Graph (inst _ (k - 3) _))
  rw [simplicial_iff hk ht', ← colorable_iff_exists_colProper ht]
  change _ ∧ _ ↔ _ ∧ (GraphColoring.Graph (target n es)).Colorable 3
  rw [colorable_target_iff hb]
  exact ⟨fun h => ⟨wellFormed_inst _ _ _, h.2⟩, fun h => ⟨hb', h.2⟩⟩

end Helpers

/-- **SAT reduces to ALL-K-SIMPLICIAL GRAPH RECOGNITION for every fixed `K ≥ 3`.** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Gambette and Vialette (2007), Theorem 3. -/
public theorem satDec_polyManyOneRed_allKSimplicialRecognition (k : ℕ) (_hk : 3 ≤ k) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (allKSimplicialRecognitionDec k)
    := by
  exact ⟨_, polyRed (k - 3), reduce_correct _hk⟩

end MetaMathlibExt.Complexity.NPComplete.AllKSimplicialRecognition
