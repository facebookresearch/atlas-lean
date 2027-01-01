/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetLineGraphsDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to DOMINATING SET on line graphs

Apply the existing SAT to 3-COLOR map. Replace each vertex by a triangle of color choices,
joining equal colors across each original edge. Add one isolated triangle to keep the budget
positive. The output graph is the line graph of this conflict graph, with a budget of one
edge per triangle. From a coloring, take each triangle edge opposite its chosen color.
Conversely, at most two endpoints per selected edge are covered, and no two uncovered
vertices can conflict. Thus exactly one corner remains uncovered per triangle.

Both graphs are built by filtering the list of all ordered pairs with smaller endpoint first.
This handles repeated or reversed input edges and gives the output vertices consecutive names.
The polynomial-time proof below uses bounded iteration on padded bit strings to emit the lists.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetLineGraphs

open DominatingSet (DominatingSetInstance Graph DominatingSetFeasible)
open Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding

private abbrev Edge := ℕ × ℕ

private def meets (e f : Edge) : Prop :=
  e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2

private instance instDecidableMeets (e f : Edge) : Decidable (meets e f) := by
  unfold meets
  infer_instance

private def line (es : List Edge) (k : ℕ) : DominatingSetInstance :=
  (es.length, (pairs es.length).filter (fun p =>
    decide (meets (es.getD p.1 (0, 0)) (es.getD p.2 (0, 0)))), k)

private theorem line_adj (es : List Edge) (k : ℕ) (i j : Fin es.length) :
    (Graph (line es k)).Adj i j ↔ i ≠ j ∧ meets (es.get i) (es.get j) := by
  simp only [Graph, line, edgeGraph, SimpleGraph.fromRel_adj, List.mem_filter, mem_pairs,
    List.getD_eq_get, decide_eq_true_eq]
  refine and_congr_right fun h => ?_
  rcases lt_or_gt_of_ne h with h | h
  · simp [h, j.isLt, not_lt.mpr h.le]
  · unfold meets
    grind

private theorem line_wellFormed {es : List Edge} {k n : ℕ} (hnd : es.Nodup)
    (hb : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (hk : 0 < k) (hle : k ≤ es.length) :
    WellFormed (line es k) := by
  refine ⟨⟨(pairs_nodup _).filter _, ?_⟩, hk, hle, ?_⟩
  · rintro ⟨u, v⟩ huv
    obtain ⟨hlt, hv⟩ := mem_pairs.mp (List.mem_filter.mp huv).1
    exact ⟨hlt.trans hv, hv, hlt.ne, fun h =>
      hlt.not_gt (mem_pairs.mp (List.mem_filter.mp h).1).1⟩
  · have b (i : Fin es.length) := hb _ (es.get_mem i)
    let u (i : Fin es.length) : Fin n := ⟨(es.get i).1, (b i).1.trans (b i).2⟩
    let v (i : Fin es.length) : Fin n := ⟨(es.get i).2, (b i).2⟩
    let f (i : Fin es.length) := s(u i, v i)
    have inj : Function.Injective f := by
      intro i j h
      rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact hnd.injective_get (Prod.ext (congrArg Fin.val h₁) (congrArg Fin.val h₂))
      · have hi : u i < v i := (b i).1
        have hj : u j < v j := (b j).1
        rw [h₁, h₂] at hi
        exact (hj.not_gt hi).elim
    let H := SimpleGraph.fromEdgeSet (Set.range f)
    have hf (i : Fin es.length) : f i ∈ H.edgeSet := by
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      exact ⟨⟨i, rfl⟩, fun h => (b i).1.ne (congrArg Fin.val (Sym2.mk_isDiag_iff.mp h))⟩
    let g (i : Fin es.length) : H.edgeSet := ⟨f i, hf i⟩
    have bij : Function.Bijective g := by
      refine ⟨fun _ _ h => inj (congrArg Subtype.val h), ?_⟩
      rintro ⟨e, he⟩
      rw [SimpleGraph.edgeSet_fromEdgeSet] at he
      obtain ⟨i, rfl⟩ := he.1
      exact ⟨i, rfl⟩
    refine ⟨n, H, ⟨⟨Equiv.ofBijective g bij, ?_⟩⟩⟩
    intro i j
    change Fin es.length at i j
    change H.lineGraph.Adj (g i) (g j) ↔ (Graph (line es k)).Adj i j
    rw [line_adj es k i j, SimpleGraph.lineGraph_adj_iff_exists, bij.1.ne_iff]
    simp only [g, f, Sym2.mem_iff, meets, u, v, Fin.ext_iff]
    grind

/-! ### The conflict graph -/

private def conflict (es : List Edge) (a b : ℕ) : Prop :=
  a / 3 = b / 3 ∨ a % 3 = b % 3 ∧ ((a / 3, b / 3) ∈ es ∨ (b / 3, a / 3) ∈ es)

private instance instDecidableConflict (es : List Edge) (a b : ℕ) :
    Decidable (conflict es a b) := by
  unfold conflict
  infer_instance

private def edges (m : ℕ) (es : List Edge) : List Edge :=
  (pairs (3 * m)).filter fun p => decide (conflict es p.1 p.2)

private theorem mem_edges {m a b : ℕ} {es : List Edge} :
    (a, b) ∈ edges m es ↔ (a < b ∧ b < 3 * m) ∧ conflict es a b := by
  simp [edges]

private theorem wellFormed_target (n : ℕ) (es : List Edge) :
    WellFormed (line (edges (n + 1) es) (n + 1)) := by
  apply line_wellFormed (n := 3 * (n + 1)) ((pairs_nodup _).filter _) _ (by omega)
  · let e (i : Fin (n + 1)) : Edge := (3 * i.val, 3 * i.val + 1)
    have he (i : Fin (n + 1)) : e i ∈ edges (n + 1) es :=
      mem_edges.mpr ⟨⟨by omega, by omega⟩, Or.inl (by omega)⟩
    choose f hf using fun i => List.mem_iff_get.mp (he i)
    have hi : Function.Injective f := by
      intro i j h
      have heq := (hf i).symm.trans ((congrArg _ h).trans (hf j))
      simp only [e, Prod.mk.injEq] at heq
      omega
    have h := Fintype.card_le_of_injective f hi
    rw [Fintype.card_fin, Fintype.card_fin] at h
    exact h
  · rintro ⟨a, b⟩ h
    exact (mem_edges.mp h).1

-- The side opposite the color c in triangle i.
private def side (i : ℕ) (c : Fin 3) : Edge :=
  (3 * i + (if c.val = 0 then 1 else 0), 3 * i + (if c.val = 2 then 1 else 2))

private theorem side_mem {m i : ℕ} (es : List Edge) (hi : i < m) (c : Fin 3) :
    side i c ∈ edges m es := by
  unfold side
  apply mem_edges.mpr
  refine ⟨⟨?_, ?_⟩, Or.inl ?_⟩ <;> split_ifs <;> omega

private theorem side_covers (a : ℕ) (c : Fin 3) (h : a % 3 ≠ c.val) :
    (side (a / 3) c).1 = a ∨ (side (a / 3) c).2 = a := by
  unfold side
  split_ifs <;> dsimp <;> omega

private theorem feasible_of_proper {m : ℕ} {es : List Edge} {c : ℕ → Fin 3}
    (hc : ColProper c es) : DominatingSetFeasible (line (edges m es) m) := by
  choose f hf using fun i : Fin m => List.mem_iff_get.mp (side_mem es i.isLt (c i))
  refine ⟨Finset.univ.image f, Finset.card_image_le.trans (by simp [line]), ?_⟩
  intro j
  change Fin (edges m es).length at j
  suffices ∃ i : Fin m, meets (side i.val (c i.val)) ((edges m es).get j) by
    obtain ⟨i, hi⟩ := this
    by_cases he : f i = j
    · exact Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he⟩)
    · exact Or.inr ⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        (line_adj _ _ _ _).mpr ⟨he, by rw [hf]; exact hi⟩⟩
  have hj := (edges m es).get_mem j
  generalize (edges m es).get j = e at hj ⊢
  obtain ⟨a, b⟩ := e
  obtain ⟨⟨hab, hb⟩, h⟩ := mem_edges.mp hj
  by_cases ha : a % 3 = (c (a / 3)).val
  · have hne : b % 3 ≠ (c (b / 3)).val := by
      intro he
      rcases h with h | ⟨h, h' | h'⟩
      · rw [h] at ha
        omega
      · exact hc _ h' (Fin.ext (ha.symm.trans (h.trans he)))
      · exact hc _ h' (Fin.ext (he.symm.trans (h.symm.trans ha)))
    refine ⟨⟨b / 3, by omega⟩, ?_⟩
    exact (side_covers b _ hne).elim (fun e => .inr (.inl e)) (fun e => .inr (.inr (.inr e)))
  · refine ⟨⟨a / 3, by omega⟩, ?_⟩
    exact (side_covers a _ ha).elim Or.inl (fun e => .inr (.inr (.inl e)))

-- Endpoints of a dominating family cover every conflict. Its complement therefore
-- projects injectively to the triangles, and the budget makes the projection onto.
private theorem proper_of_feasible {m : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2)
    (h : DominatingSetFeasible (line (edges m es) m)) : ∃ c, ColProper c es := by
  obtain ⟨S, hs, hd⟩ := h
  let E := edges m es
  change Finset (Fin E.length) at S
  change S.card ≤ m at hs
  let C := S.image (fun i => (E.get i).1) ∪ S.image (fun i => (E.get i).2)
  let U := Finset.range (3 * m) \ C
  have independent (a b : ℕ) (ha : a ∈ U) (hb : b ∈ U) (hlt : a < b) : ¬ conflict es a b := by
    intro hc
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp (mem_edges.mpr
      ⟨⟨hlt, Finset.mem_range.mp (Finset.mem_sdiff.mp hb).1⟩, hc⟩)
    have hit : ∃ i ∈ S, meets (E.get i) (a, b) := by
      rcases hd j with hj' | ⟨i, hi, hij⟩
      · exact ⟨j, hj', by rw [show E.get j = (a, b) from hj]; exact Or.inl rfl⟩
      · exact ⟨i, hi, hj ▸ (line_adj E m i j).mp hij |>.2⟩
    obtain ⟨i, hi, hmeet⟩ := hit
    have h₁ : (E.get i).1 ∈ C := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
    have h₂ : (E.get i).2 ∈ C := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
    have hna := (Finset.mem_sdiff.mp ha).2
    have hnb := (Finset.mem_sdiff.mp hb).2
    rcases hmeet with e | e | e | e <;> grind
  have inj : Set.InjOn (fun a => a / 3) (↑U : Set ℕ) := by
    intro a ha b hb he
    rcases lt_trichotomy a b with h | h | h
    · exact (independent a b ha hb h (Or.inl he)).elim
    · exact h
    · exact (independent b a hb ha h (Or.inl he.symm)).elim
  have onto : U.image (fun a => a / 3) = Finset.range m := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
      have := Finset.mem_range.mp (Finset.mem_sdiff.mp ha).1
      exact Finset.mem_range.mpr (by omega)
    · rw [Finset.card_range, Finset.card_image_of_injOn inj]
      have hC : C.card ≤ m + m := (Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_image_le.trans hs) (Finset.card_image_le.trans hs))
      have hu := Finset.le_card_sdiff C (Finset.range (3 * m))
      rw [Finset.card_range] at hu
      exact (show m ≤ 3 * m - C.card by omega).trans hu
  have pick (i : ℕ) : ∃ a : ℕ, i < m → a ∈ U ∧ a / 3 = i := by
    by_cases hi : i < m
    · have hi' := Finset.mem_range.mpr hi
      rw [← onto, Finset.mem_image] at hi'
      obtain ⟨a, ha⟩ := hi'
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose f hf using pick
  refine ⟨fun i => ⟨f i % 3, by omega⟩, ?_⟩
  rintro ⟨u, v⟩ huv he
  obtain ⟨hu, hv, hne⟩ := hb _ huv
  obtain ⟨ha, hau⟩ := hf u hu
  obtain ⟨hb', hbv⟩ := hf v hv
  have heq : f u % 3 = f v % 3 := congrArg Fin.val he
  rcases lt_trichotomy (f u) (f v) with hlt | he | hgt
  · exact independent _ _ ha hb' hlt (Or.inr ⟨heq, Or.inl (by rwa [hau, hbv])⟩)
  · rw [he, hbv] at hau
    exact hne hau.symm
  · exact independent _ _ hb' ha hgt (Or.inr ⟨heq.symm, Or.inr (by rwa [hau, hbv])⟩)

private theorem target_correct {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) =
      dominatingSetLineGraphsDec (bitEncode (line (edges (n + 1) es) (n + 1))) := by
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr, colorable_iff_exists_colProper hb]
  simp only [dominatingSetLineGraphsDec, bitDecode_bitEncode, decide_eq_true_eq,
    wellFormed_target, true_and]
  refine ⟨fun ⟨_, h⟩ => feasible_of_proper h, proper_of_feasible ?_⟩
  exact fun e he => ⟨Nat.lt_succ_of_lt (hb e he).1, Nat.lt_succ_of_lt (hb e he).2.1,
    (hb e he).2.2⟩

/-! ### Emitting polynomially many blocks

`IsPolyTime.iterate` permits only constant growth per step. Instead of appending a
variable-size block to an unbounded state, reserve space for the entire result up front.
A step writes the next state in the same space, truncating even on malformed inputs.
-/

open MetaMathlibExt.ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polySize polyConst)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private abbrev Word := List Bool

private def zeros (n : ℕ) : Word := List.replicate n false

private theorem polyZeros : IsPolyTime (fun s : Word => zeros s.length) := by
  simpa [zeros] using polySize Polynomial.X

private theorem polyUnframe {f : Word → Word} (hf : IsPolyTime (fun s => delimit (f s))) :
    IsPolyTime f := by
  convert hf.comp polyFirstFrame using 1
  funext x
  simpa using (firstFrame_delimit (f x) []).symm

private theorem polyBinary : IsPolyTime (fun s : Word => encodeNat s.length) :=
  polyUnframe CardinalitySubsetSum.polyFramedLength

private def reserve (s t : Word) : Word := (delimit t ++ s).take s.length

private theorem polyReserve {f : Word → Word} (hf : IsPolyTime f) :
    IsPolyTime (fun s => reserve s (f s)) := by
  have hid : IsPolyTime (fun s : Word => s) := polyUnframe polyDelimit
  have h := (polyPair polyZeros (polyPack hf hid)).comp
    Cslib.Complexity.PolynomialEncoding.ZipXor.isPolyTime_zipWith_xor
  convert h using 1
  funext s
  change (delimit (f s) ++ s).take s.length = List.zipWith xor (zeros s.length) (delimit (f s) ++ s)
  apply List.ext_getElem
  · simp [zeros]
  · intro i hi hj
    simp [zeros]

private theorem first_reserve (s t : Word) (h : (delimit t).length ≤ s.length) :
    firstFrame (reserve s t) = t := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  rw [reserve, hk, List.take_length_add_append, firstFrame_delimit]

private def advance (rev : Bool) (F : Word → ℕ → Word) (s : Word) : Word :=
  let u := firstFrame s
  let x := firstFrame u
  let r := (afterFrame u).tail
  let out := afterFrame s
  let block := F x r.length
  delimit (delimit x ++ r) ++ (if rev then out ++ block else block ++ out)

private def emitStep (rev : Bool) (F : Word → ℕ → Word) (s : Word) : Word :=
  let t := firstFrame s
  if (afterFrame (firstFrame t)).isEmpty then s else reserve s (advance rev F t)

private theorem polyEmitStep (rev : Bool) {F : Word → ℕ → Word}
    (hF : IsPolyTime fun s => F (firstFrame s) (afterFrame s).length) :
    IsPolyTime (emitStep rev F) := by
  have hA := polyFirstFrame.comp polyFirstFrame
  have hX := hA.comp polyFirstFrame
  have hR := hA.comp polyAfterFrame
  have hO := polyFirstFrame.comp polyAfterFrame
  have hT := polyPack hX (hR.comp polyTail)
  have hB : IsPolyTime (fun s => F (firstFrame (firstFrame (firstFrame s)))
      (afterFrame (firstFrame (firstFrame s))).tail.length) := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using hT.comp hF
  have hN : IsPolyTime (fun s => advance rev F (firstFrame s)) := by
    cases rev
    · exact polyPack hT (polyAppend hB hO)
    · exact polyPack hT (polyAppend hO hB)
  have hid : IsPolyTime (fun s : Word => s) := polyUnframe polyDelimit
  exact polyIte (hR.comp polyIsEmpty) hid (polyReserve hN)

private def indices (rev : Bool) (n : ℕ) : List ℕ :=
  if rev then (List.range n).reverse else List.range n

private def state (x : Word) (n : ℕ) (out : Word) : Word :=
  delimit (delimit x ++ zeros n) ++ out

private theorem emit_run (rev : Bool) (F : Word → ℕ → Word) (x : Word) (B : ℕ)
    (n : ℕ) (hB : ∀ i < n, (F x i).length ≤ B) (s out : Word)
    (hs : firstFrame s = state x n out)
    (hspace : (delimit (state x n out)).length + 2 * (n * B) ≤ s.length)
    (k : ℕ) (hk : n ≤ k) :
    afterFrame (firstFrame ((emitStep rev F)^[k] s)) =
      if rev then out ++ (indices rev n).flatMap (F x)
      else (indices rev n).flatMap (F x) ++ out := by
  induction n generalizing s out k with
  | zero =>
    have stop : emitStep rev F s = s := by
      simp only [emitStep, hs, state, firstFrame_delimit, afterFrame_delimit]
      rfl
    simp [Function.iterate_fixed stop, hs, state, indices]
  | succ n ih =>
    let o := if rev then out ++ F x n else F x n ++ out
    have step : emitStep rev F s = reserve s (state x n o) := by
      simp [emitStep, advance, hs, state, zeros, List.replicate_succ, o]
    have hlen : o.length = out.length + (F x n).length := by
      cases rev <;> simp [o, add_comm]
    have hnext : (delimit (state x n o)).length + 2 * (n * B) ≤ s.length := by
      have := hB n (by omega)
      simp only [state, zeros, length_delimit, List.length_append, List.length_replicate,
        Nat.succ_mul, hlen] at hspace ⊢
      omega
    cases k with
    | zero => omega
    | succ k =>
      rw [Function.iterate_succ_apply, step, ih (fun i hi => hB i (by omega)) _ o
        (first_reserve _ _ (by omega)) (by simpa [reserve] using hnext) k (by omega)]
      cases rev <;> simp [indices, List.range_succ, o, List.append_assoc]

-- The context is a raw string, the loop index is supplied as the length of a second field.
private theorem polyRange (rev : Bool) {F : Word → ℕ → Word} {N : Word → Word}
    (hN : IsPolyTime N) (hF : IsPolyTime (fun s => F (firstFrame s) (afterFrame s).length)) :
    IsPolyTime (fun x => (indices rev (N x).length).flatMap (F x)) := by
  obtain ⟨q, hq⟩ := hF.length_bound
  let t (x : Word) := delimit x ++ zeros (N x).length
  let p := Polynomial.C 2 * (Polynomial.X * q)
  let start (x : Word) := delimit (state x (N x).length []) ++ zeros (p.eval (t x).length)
  have hid : IsPolyTime (fun s : Word => s) := polyUnframe polyDelimit
  have ht : IsPolyTime t := polyPack hid (hN.comp polyZeros)
  have hs : IsPolyTime start := polyPack (polyPack ht (polyConst [])) (ht.comp (polySize p))
  have hit := (polyEmitStep rev hF).iterate 0 (fun s => by
    simp only [length_bitEncode_bits, emitStep, reserve]
    split <;> simp)
  convert ((hs.comp hit).comp polyFirstFrame).comp polyAfterFrame using 1
  funext x
  have hB (i : ℕ) (hi : i < (N x).length) : (F x i).length ≤ q.eval (t x).length := by
    have h := hq (delimit x ++ zeros i)
    simp only [firstFrame_delimit, afterFrame_delimit, zeros, List.length_replicate] at h
    exact h.trans (MetaMathlibExt.TM2Composition.eval_mono q (by simp [t, zeros, hi.le]))
  have hn : (N x).length ≤ (t x).length := by simp [t, zeros]
  have space : (delimit (state x (N x).length [])).length +
      2 * ((N x).length * q.eval (t x).length) ≤ (start x).length := by
    simp only [start, zeros, List.length_append, List.length_replicate, p,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hn)) _
  have fuel : (N x).length ≤ (bitEncode (start x)).length + 1 := by
    rw [length_bitEncode_bits]
    simp only [state, zeros, length_delimit, List.length_append, List.length_replicate] at space
    omega
  have run := emit_run rev F x _ _ hB (start x) [] (firstFrame_delimit _ _) space _ fuel
  simpa only [Function.comp_apply, List.nil_append, List.append_nil, ite_self] using run.symm

-- Traverse i upwards and j downwards, matching `Karp.pairs`. A retained pair contributes
-- one frame containing a framed binary i followed by a binary j.
private theorem polyPairs {N : Word → Word} (hN : IsPolyTime N) (P : Word → Edge → Bool)
    (hP : IsPolyTime fun s => P (firstFrame (firstFrame s))
      ((afterFrame (firstFrame s)).length, (afterFrame s).length)) :
    IsPolyTime (fun x => bitEncode ((pairs (N x).length).filter (P x))) := by
  let block (x : Word) (i j : ℕ) : Word :=
    if decide (i < j) && P x (i, j) then delimit (bitEncode (i, j)) else []
  have hi := (polyFirstFrame.comp polyAfterFrame).comp polyBinary
  have hj := polyAfterFrame.comp polyBinary
  have hlt : IsPolyTime (fun s => decide ((afterFrame (firstFrame s)).length <
      (afterFrame s).length)) := by
    simpa only [Function.comp_def, decode_encodeNat] using polyNatLt hi hj
  have hb : IsPolyTime (fun s => block (firstFrame (firstFrame s))
      (afterFrame (firstFrame s)).length (afterFrame s).length) :=
    polyIte (hlt.combine Bool.and hP) ((polyPack hi hj).comp polyDelimit) (polyConst [])
  have hr := polyRange true (F := fun t => block (firstFrame t) (afterFrame t).length)
    (polyFirstFrame.comp hN) hb
  have ha := polyRange false (F := fun x i =>
    (indices true (N x).length).flatMap (block x i)) hN hr
  convert ha using 1
  funext x
  rw [bitEncode_eq_flatMap, pairs, List.filter_flatMap, List.flatMap_assoc]
  apply List.flatMap_congr
  intro i _
  change _ = (List.range (N x).length).reverse.flatMap (block x i)
  generalize (List.range (N x).length).reverse = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    by_cases hij : i < j
    · cases h : P x (i, j) <;> simp [hij, h, ih, block]
    · simp [hij, ih, block]

/-! ### Computing the line graph on an encoded list of edges -/

private def hits (a b : Word) : Bool :=
  let eq (x y : Word) := decide (decodeNat x = decodeNat y)
  eq (firstFrame a) (firstFrame b) || eq (firstFrame a) (afterFrame b) ||
    eq (afterFrame a) (firstFrame b) || eq (afterFrame a) (afterFrame b)

private theorem polyHits {a b : Word → Word} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => hits (a s) (b s)) := by
  have ha₁ := ha.comp polyFirstFrame
  have ha₂ := ha.comp polyAfterFrame
  have hb₁ := hb.comp polyFirstFrame
  have hb₂ := hb.comp polyAfterFrame
  exact (((polyNatEq ha₁ hb₁).combine Bool.or (polyNatEq ha₁ hb₂)).combine Bool.or
    (polyNatEq ha₂ hb₁)).combine Bool.or (polyNatEq ha₂ hb₂)

private def countEdges := marks [false]

private def emitLine (x : Word) : Word :=
  bitEncode ((pairs (countEdges x).length).filter fun p =>
    hits (frameAt (encodeNat p.1) x) (frameAt (encodeNat p.2) x))

private theorem polyCountEdges : IsPolyTime countEdges := polyBlocks _ _ _

private theorem polyEmitLine : IsPolyTime emitLine := by
  apply polyPairs polyCountEdges
  have hx := polyFirstFrame.comp polyFirstFrame
  exact polyHits (polyFrameAt ((polyFirstFrame.comp polyAfterFrame).comp polyBinary) hx)
    (polyFrameAt (polyAfterFrame.comp polyBinary) hx)

private theorem countEdges_length (es : List Edge) :
    (countEdges (bitEncode es)).length = es.length := by
  change (marks [false] ((es.map bitEncode).map delimit).flatten).length = _
  rw [marks_frames, List.flatten_replicate_singleton, List.length_replicate, List.length_map]

private theorem emitLine_eq (es : List Edge) (k : ℕ) :
    emitLine (bitEncode es) = bitEncode (line es k).2.1 := by
  have readEdge (i : ℕ) (hi : i < es.length) :
      frameAt (encodeNat i) (bitEncode es) = bitEncode (es.getD i (0, 0)) := by
    change frameAt (encodeNat i) ((es.map bitEncode).map delimit).flatten = _
    rw [frameAt, undelimitBlocks_flatten_delimit]
    simp [decode_encodeNat, hi]
  have test (a b : Edge) : hits (bitEncode a) (bitEncode b) = decide (meets a b) := by
    change hits (delimit (encodeNat a.1) ++ encodeNat a.2)
      (delimit (encodeNat b.1) ++ encodeNat b.2) = _
    simp [hits, decode_encodeNat, meets, Bool.or_assoc]
  rw [emitLine, countEdges_length]
  apply congrArg bitEncode
  apply List.filter_congr
  rintro ⟨i, j⟩ h
  obtain ⟨hij, hj⟩ := mem_pairs.mp h
  dsimp only
  rw [readEdge _ (hij.trans hj), readEdge _ hj, test]

/-! ### Computing the conflict graph

The input scan frames the unary vertex count and each pair of unary endpoints. Within a
pair the first endpoint is itself framed. These counts are used only through their lengths.
-/

private def parseStep : Option Bool → Bool → Option Bool × Word
  | none, true => (none, [true, false])
  | none, false => (some false, [false])
  | some false, true => (some false, [true, true, true, false])
  | some false, false => (some true, [true, false])
  | some true, true => (some true, [true, false])
  | some true, false => (some false, [false])

private def unaryEdge (e : Edge) : Word := delimit (zeros e.1) ++ zeros e.2

private def parse := scan parseStep (fun _ => []) none

private theorem parse_encodeE (n : ℕ) (es : List Edge) :
    parse (encodeE n es) = delimit (zeros n) ++ ((es.map unaryEdge).map delimit).flatten := by
  let read := scan parseStep (fun _ => [])
  have snd (b : ℕ) (r : Word) :
      read (some true) (List.replicate b true ++ false :: r) =
        delimit (zeros b) ++ read (some false) r := by
    induction b with
    | zero => rfl
    | succ b ih =>
      change true :: false :: read (some true) (List.replicate b true ++ false :: r) = _
      rw [ih]
      rfl
  have pair (a b : ℕ) (r : Word) :
      read (some false) (List.replicate a true ++ false :: (List.replicate b true ++ false :: r)) =
        delimit (unaryEdge (a, b)) ++ read (some false) r := by
    induction a with
    | zero =>
      change true :: false :: read (some true) (List.replicate b true ++ false :: r) = _
      rw [snd]
      rfl
    | succ a ih =>
      change true :: true :: true :: false :: read (some false)
        (List.replicate a true ++ false :: (List.replicate b true ++ false :: r)) = _
      rw [ih]
      rfl
  have rest : read (some false) (edgeBits es) = ((es.map unaryEdge).map delimit).flatten := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨a, b⟩ := e
      have h : edgeBits ((a, b) :: es) = List.replicate a true ++
          false :: (List.replicate b true ++ false :: edgeBits es) := by
        simp [edgeBits, List.append_assoc]
      rw [h, pair, ih]
      rfl
  rw [encodeE_eq]
  induction n with
  | zero => exact congrArg (false :: ·) rest
  | succ n ih => exact congrArg (fun s => true :: false :: s) ih

-- A three-state scan produces either one bit per complete triple or the final residue.
private def byThree (rem : Bool) (n : ℕ) : Word := zeros (if rem then n % 3 else n / 3)

private theorem polyByThree (rem : Bool) : IsPolyTime (fun s : Word => byThree rem s.length) := by
  let step (q : Fin 3) (_ : Bool) : Fin 3 × Word :=
    (q + 1, if !rem && q == 2 then [false] else [])
  let finish (q : Fin 3) := if rem then zeros q.val else []
  convert polyScan step finish 0 using 1
  funext s
  induction s using WellFounded.induction (measure (List.length (α := Bool))).wf with
  | h s ih =>
    match s with
    | [] | [_] | [_, _] => cases rem <;> simp [scan, step, finish, byThree, zeros]
    | _ :: _ :: _ :: l =>
      have h := ih l (by change l.length < l.length + 3; omega)
      cases rem
      · change zeros ((l.length + 3) / 3) = false :: scan step finish 0 l
        rw [← h, show (l.length + 3) / 3 = l.length / 3 + 1 by omega]
        rfl
      · change zeros ((l.length + 3) % 3) = scan step finish 0 l
        rw [← h, show (l.length + 3) % 3 = l.length % 3 by omega]
        rfl

private theorem polySameLength {a b : Word → Word} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => decide ((a s).length = (b s).length)) := by
  simpa only [Function.comp_def, decode_encodeNat] using
    polyNatEq (ha.comp polyBinary) (hb.comp polyBinary)

private def sameEdge (a b : Word) : Bool :=
  let eq (x y : Word) := decide (x.length = y.length)
  (eq (firstFrame a) (firstFrame b) && eq (afterFrame a) (afterFrame b)) ||
    (eq (firstFrame a) (afterFrame b) && eq (afterFrame a) (firstFrame b))

private theorem polySameEdge : IsPolyTime fun s => sameEdge (firstFrame s) (afterFrame s) := by
  have h₁ := polyFirstFrame.comp polyFirstFrame
  have h₂ := polyFirstFrame.comp polyAfterFrame
  have h₃ := polyAfterFrame.comp polyFirstFrame
  have h₄ := polyAfterFrame.comp polyAfterFrame
  exact ((polySameLength h₁ h₃).combine Bool.and (polySameLength h₂ h₄)).combine Bool.or
    ((polySameLength h₁ h₄).combine Bool.and (polySameLength h₂ h₃))

private def testConflict (x : Word) (p : Edge) : Bool :=
  decide (p.1 / 3 = p.2 / 3) || (decide (p.1 % 3 = p.2 % 3) &&
    anyF sameEdge (unaryEdge (p.1 / 3, p.2 / 3)) (afterFrame x))

private theorem polyTestConflict : IsPolyTime fun s => testConflict (firstFrame (firstFrame s))
    ((afterFrame (firstFrame s)).length, (afterFrame s).length) := by
  have hi := polyFirstFrame.comp polyAfterFrame
  have hj := polyAfterFrame
  have hu := hi.comp (polyByThree false)
  have hv := hj.comp (polyByThree false)
  have he := polyAnyF polySameEdge (polyPack hu hv)
    ((polyFirstFrame.comp polyFirstFrame).comp polyAfterFrame)
  have hq := polySameLength hu hv
  have hr := polySameLength (hi.comp (polyByThree true)) (hj.comp (polyByThree true))
  simp only [Function.comp_def, byThree, Bool.false_eq_true, ↓reduceIte, zeros,
    List.length_replicate] at hq hr
  exact hq.combine Bool.or (hr.combine Bool.and he)

private theorem testConflict_eq (n : ℕ) (es : List Edge) (p : Edge) :
    testConflict (parse (encodeE n es)) p = decide (conflict es p.1 p.2) := by
  rw [parse_encodeE, testConflict, afterFrame_delimit, anyF, undelimitBlocks_flatten_delimit]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_map, exists_exists_and_eq_and, sameEdge, unaryEdge, firstFrame_delimit,
    afterFrame_delimit, zeros, List.length_replicate, conflict]
  grind

private def budget (x : Word) := false :: firstFrame x

private def slots (x : Word) := budget x ++ (budget x ++ budget x)

private def emitEdges (x : Word) := bitEncode ((pairs (slots x).length).filter (testConflict x))

private theorem polyBudget : IsPolyTime budget := polyAppend (polyConst [false]) polyFirstFrame

private theorem polyEmitEdges : IsPolyTime emitEdges :=
  polyPairs (polyAppend polyBudget (polyAppend polyBudget polyBudget)) testConflict polyTestConflict

private theorem budget_eq (n : ℕ) (es : List Edge) :
    (budget (parse (encodeE n es))).length = n + 1 := by
  rw [budget, parse_encodeE, firstFrame_delimit]
  simp [zeros]

private theorem emitEdges_eq (n : ℕ) (es : List Edge) :
    emitEdges (parse (encodeE n es)) = bitEncode (edges (n + 1) es) := by
  have h : (slots (parse (encodeE n es))).length = 3 * (n + 1) := by
    simp only [slots, List.length_append, budget_eq]
    omega
  rw [emitEdges, h, edges]
  exact congrArg bitEncode (List.filter_congr fun p _ => testConflict_eq n es p)

private def output (x : Word) : Word :=
  let es := emitEdges x
  delimit (encodeNat (countEdges es).length) ++
    (delimit (emitLine es) ++ encodeNat (budget x).length)

private theorem polyOutput : IsPolyTime output :=
  polyPack ((polyEmitEdges.comp polyCountEdges).comp polyBinary)
    (polyPack (polyEmitEdges.comp polyEmitLine) (polyBudget.comp polyBinary))

private theorem output_eq (n : ℕ) (es : List Edge) :
    output (parse (encodeE n es)) = bitEncode (line (edges (n + 1) es) (n + 1)) := by
  simp only [output, emitEdges_eq, budget_eq, countEdges_length, emitLine_eq _ (n + 1)]
  rfl

/-- **SAT reduces to DOMINATING SET for line graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT2], comment; Johnson,
NP-completeness column (1985), Table 1 (not read; unverified); Yannakakis and Gavril (1980). -/
public theorem satDec_polyManyOneRed_dominatingSetLineGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dominatingSetLineGraphsDec := by
  have hp : IsPolyTime parse := polyScan _ _ _
  refine ⟨output ∘ parse ∘ reduceCol, (isPolyTime_reduceCol.comp hp).comp polyOutput, ?_⟩
  intro x
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, he, output_eq]
  exact target_correct hb

end MetaMathlibExt.Complexity.NPComplete.DominatingSetLineGraphs
