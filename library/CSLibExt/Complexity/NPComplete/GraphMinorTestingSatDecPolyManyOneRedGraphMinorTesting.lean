/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GraphMinorTestingDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import MathlibExt.Combinatorics.Graph.MinorBranchSets
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Finset.Sort

/-!
# SAT reduces to GRAPH MINOR TESTING

* `satDec_polyManyOneRed_graphMinorTesting` proves the polynomial-time reduction from SAT.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphMinorTesting

section Helpers

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding

private theorem minor_iff_spanning {n : ℕ} (A G : SimpleGraph (Fin n)) :
    IsMinor ⟨Fin n, A⟩ ⟨Fin n, G⟩ ↔
      ∃ e : Equiv.Perm (Fin n), ∀ u v, A.Adj u v → G.Adj (e u) (e v) := by
  classical
  rw [isMinor_iff_exists_branchSetModel]
  constructor
  · rintro ⟨B, hB⟩
    have hn (i : Fin n) : ∃ x, x ∈ B i := by
      obtain ⟨x⟩ := (hB.connected i).nonempty
      exact ⟨x.val, x.property⟩
    choose f hf using hn
    have hinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      exact Set.disjoint_left.mp (hB.disjoint hne) (hf i) (hij.symm ▸ hf j)
    let e := Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩
    have hunique {i x} (hx : x ∈ B i) : x = e i := by
      obtain ⟨j, rfl⟩ := e.surjective x
      by_contra h
      have hne : j ≠ i := fun hji => h (congrArg e hji)
      exact Set.disjoint_left.mp (hB.disjoint hne) (hf j) hx
    refine ⟨e, fun u v h => ?_⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hB.edge h
    rwa [hunique hx, hunique hy] at hxy
  · rintro ⟨e, he⟩
    refine ⟨fun i => {e i}, ⟨fun i => SimpleGraph.Connected.of_subsingleton, ?_, ?_⟩⟩
    · intro i j hij
      exact Set.disjoint_singleton.2 (fun h => hij (e.injective h))
    · intro i j hij
      exact ⟨e i, rfl, e j, rfl, he i j hij⟩

private def bitmapEdges (n : ℕ) (bits : List Bool) : List (ℕ × ℕ) :=
  ((pairs n).zip bits).filterMap fun (p, b) => if b then some p else none

private theorem mem_bitmapEdges {n : ℕ} {bits : List Bool} {p : ℕ × ℕ} :
    p ∈ bitmapEdges n bits ↔ (p, true) ∈ (pairs n).zip bits := by
  rw [bitmapEdges, List.mem_filterMap]
  constructor
  · rintro ⟨⟨q, b⟩, h, hq⟩
    cases b <;> simp_all
  · intro h
    exact ⟨(p, true), h, rfl⟩

private theorem mem_zip_key {α β : Type} {xs : List α} {ys : List β} {x : α} {y : β}
    (h : (x, y) ∈ xs.zip ys) : x ∈ xs := by
  induction xs generalizing ys with
  | nil => simp at h
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      exact h.elim (fun hx => List.mem_cons.2 (.inl hx.1))
        (fun hx => List.mem_cons.2 (.inr (ih hx)))

private theorem zip_lookup_true {α : Type} [BEq α] [LawfulBEq α] {xs : List α}
    {bs : List Bool} {a : α} (hn : xs.Nodup) :
    ((xs.zip bs).lookup a).getD false = true ↔ (a, true) ∈ xs.zip bs := by
  induction xs generalizing bs with
  | nil => simp
  | cons x xs ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      rw [List.nodup_cons] at hn
      by_cases ha : a = x
      · subst a
        have hnot : (x, true) ∉ xs.zip bs := fun h => hn.1 (mem_zip_key h)
        simp [hnot]
      · have hbeq : (a == x) = false := beq_eq_false_iff_ne.2 ha
        simp [List.lookup_cons, hbeq, ha, ih hn.2]

private theorem bitmap_graph (n : ℕ) (bits : List Bool) :
    edgeGraph n (bitmapEdges n bits) = toGraph n bits := by
  ext u v
  wlog h : (u : ℕ) ≤ (v : ℕ) generalizing u v
  · exact (SimpleGraph.adj_comm _ _ _).trans
      ((this v u (by omega)).trans (SimpleGraph.adj_comm _ _ _))
  have hreverse : (((v : ℕ), (u : ℕ)), true) ∉ (pairs n).zip bits := by
    intro hr
    have := (mem_pairs.1 (mem_zip_key hr)).1
    omega
  simp [edgeGraph, SimpleGraph.fromRel, toGraph, hreverse, adjBits, min_eq_left h,
    max_eq_right h, zip_lookup_true (pairs_nodup n), mem_bitmapEdges]

private theorem bitmap_sublist (n : ℕ) (bits : List Bool) :
    (bitmapEdges n bits).Sublist (pairs n) := by
  unfold bitmapEdges
  generalize pairs n = ps
  induction ps generalizing bits with
  | nil => simp
  | cons p ps ih =>
    cases bits with
    | nil => simp
    | cons b bs =>
      cases b
      · exact (ih (bits := bs)).cons _
      · exact (ih (bits := bs)).cons_cons _

private theorem pairs_wellFormed {n k : ℕ} (hkn : k ≤ n) {es : List (ℕ × ℕ)}
    (hs : es.Sublist (pairs k)) :
    es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es := by
  refine ⟨(pairs_nodup k).sublist hs, ?_⟩
  rintro ⟨u, v⟩ he
  obtain ⟨huv, hv⟩ := mem_pairs.1 (hs.subset he)
  exact ⟨by omega, by omega, huv.ne, fun h => (mem_pairs.1 (hs.subset h)).1.not_gt huv⟩

private theorem pattern_adj {n k : ℕ} (u v : Fin n) :
    (edgeGraph n (pairs k)).Adj u v ↔ u ≠ v ∧ (u : ℕ) < k ∧ (v : ℕ) < k := by
  simp only [edgeGraph, SimpleGraph.fromRel, mem_pairs]
  constructor
  · rintro ⟨hne, h | h⟩ <;> exact ⟨hne, by omega, by omega⟩
  · rintro ⟨hne, hu, hv⟩
    have hvu : (u : ℕ) ≠ (v : ℕ) := fun h => hne (Fin.ext h)
    exact ⟨hne, by omega⟩

private theorem clique_iff_spanning {n k : ℕ} (hk : k ≤ n) (G : SimpleGraph (Fin n)) :
    (∃ s, G.IsNClique k s) ↔
      IsMinor ⟨Fin n, edgeGraph n (pairs k)⟩ ⟨Fin n, G⟩ := by
  classical
  rw [minor_iff_spanning]
  let domain : Finset (Fin n) := Finset.univ.filter fun i => (i : ℕ) < k
  let de : Fin k ≃ (↑domain : Type) :=
    { toFun := fun i => ⟨Fin.castLE hk i, by simp [domain, i.isLt]⟩
      invFun := fun i => ⟨i.val.val, (Finset.mem_filter.1 i.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hd : domain.card = k := by
    simpa using (Fintype.card_congr de).symm
  constructor
  · rintro ⟨s, hs⟩
    let se := (s.orderIsoOfFin hs.card_eq).toEquiv
    let e := Equiv.extendSubtype (de.symm.trans se)
    refine ⟨e, fun u v huv => ?_⟩
    obtain ⟨hne, hu, hv⟩ := (pattern_adj u v).1 huv
    have hdu : u ∈ domain := by simp [domain, hu]
    have hdv : v ∈ domain := by simp [domain, hv]
    have hsu : e u ∈ s := by
      rw [Equiv.extendSubtype_apply_of_mem _ u hdu]
      exact ((de.symm.trans se) ⟨u, hdu⟩).property
    have hsv : e v ∈ s := by
      rw [Equiv.extendSubtype_apply_of_mem _ v hdv]
      exact ((de.symm.trans se) ⟨v, hdv⟩).property
    exact hs.isClique hsu hsv (fun h => hne (e.injective h))
  · rintro ⟨e, he⟩
    refine ⟨domain.map e.toEmbedding, (SimpleGraph.isNClique_iff G).2 ⟨?_, by simpa using hd⟩⟩
    intro a ha b hb hab
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hb
    exact he u v ((pattern_adj u v).2
      ⟨fun h => hab (congrArg e h), (Finset.mem_filter.1 hu).2, (Finset.mem_filter.1 hv).2⟩)

private theorem clique_instance (n k : ℕ) (hk : k ≤ n) (bits : List Bool) :
    graphMinorTestingDec
      (bitEncode ((n, bitmapEdges n bits, n, pairs k) : GraphMinorTestingInstance)) = true ↔
      ∃ s, (toGraph n bits).IsNClique k s := by
  have hw : WellFormed (n, bitmapEdges n bits, n, pairs k) :=
    ⟨pairs_wellFormed le_rfl (bitmap_sublist n bits), pairs_wellFormed hk (List.Sublist.refl _)⟩
  simp only [graphMinorTestingDec, bitDecode_bitEncode, decide_eq_true_eq, hw, true_and]
  change IsMinor ⟨Fin n, edgeGraph n (pairs k)⟩ ⟨Fin n, edgeGraph n (bitmapEdges n bits)⟩ ↔ _
  rw [bitmap_graph, ← clique_iff_spanning hk]

open Cslib.Complexity Cslib.CookLevin
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe)
open MetaMathlibExt.TM2Program

private abbrev Bits := List Bool

private theorem polyId : IsPolyTime (id : Bits → Bits) := by
  let f (_ : Unit) (b : Bool) := ((), [b])
  have h : scan f (fun _ => []) () = id := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, f, ih]
  rw [← h]
  exact polyScan _ _ _

private def beforeZero (xs : Bits) : Bits :=
  scan (fun active b => (active && b, if active && b then [true] else []))
    (fun _ => []) true xs

private def afterZero (xs : Bits) : Bits :=
  scan (fun active b => (active && b, if active then [] else [b]))
    (fun _ => []) true xs

private theorem beforeZero_unary (n : ℕ) (xs : Bits) :
    beforeZero (List.replicate n true ++ false :: xs) = List.replicate n true := by
  have aux (ys : Bits) :
      scan (fun active b => (active && b, if active && b then [true] else []))
        (fun _ => []) false ys = [] := by
    induction ys with
    | nil => rfl
    | cons b ys ih => cases b <;> exact ih
  induction n with
  | zero => exact aux xs
  | succ n ih => simpa [beforeZero, List.replicate_succ, scan] using congrArg (true :: ·) ih

private theorem afterZero_unary (n : ℕ) (xs : Bits) :
    afterZero (List.replicate n true ++ false :: xs) = xs := by
  have aux (ys : Bits) :
      scan (fun active b => (active && b, if active then [] else [b]))
        (fun _ => []) false ys = ys := by
    induction ys with
    | nil => rfl
    | cons b ys ih => simp [scan, ih]
  induction n with
  | zero => exact aux xs
  | succ n ih => simpa [afterZero, List.replicate_succ, scan] using ih

private theorem polyBeforeZero : IsPolyTime beforeZero := polyScan _ _ _
private theorem polyAfterZero : IsPolyTime afterZero := polyScan _ _ _

private theorem polyFramedLength :
    IsPolyTime (fun x : Bits => delimit (Computability.encodeNat x.length)) := by
  let c := Cslib.Complexity.PolynomialEncoding.UnaryNat.component true
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 708 * Polynomial.X + Polynomial.C 304) rfl
  intro x
  let S := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k)))
    .A (x.map fun _ => EmitSS.U)
  obtain ⟨U, hr, ho, _⟩ := Cslib.Complexity.PolynomialEncoding.UnaryNat.run_framed
    x.length [] false S (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨false, U, by simpa [c, S, Cslib.Complexity.PolynomialEncoding.UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

private def dropStep (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s
  else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem polyDropStep : IsPolyTime dropStep :=
  polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))

private theorem dropStep_length (s : Bits) : (dropStep s).length ≤ s.length + 1 := by
  have h := length_frames s
  unfold dropStep
  split
  · omega
  · simp only [List.length_append, length_delimit, List.length_tail]
    omega

private theorem dropStep_run (a b : Bits) (k : ℕ) (hk : a.length ≤ k) :
    dropStep^[k] (delimit a ++ b) = delimit [] ++ b.drop a.length := by
  induction k generalizing a b with
  | zero =>
    have : a = [] := List.length_eq_zero_iff.1 (by omega)
    simp [this]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases a with
    | nil =>
      simpa [dropStep, firstFrame_delimit] using ih [] b (by simp)
    | cons c a =>
      simp only [dropStep, firstFrame_delimit, afterFrame_delimit, List.isEmpty_cons,
        Bool.false_eq_true, ite_false, List.tail_cons]
      rw [ih a b.tail (by simp at hk; omega)]
      cases b <;> simp

private theorem polyDrop {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (g x).drop (f x).length) := by
  have hiter := MetaMathlibExt.ComplexityTheory.IsPolyTime.iterate polyDropStep 3 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := dropStep_length s
    omega)
  have h := ((polyPack hf hg).comp hiter).comp polyAfterFrame
  convert h using 2 with x
  simp only [Function.comp_def]
  rw [dropStep_run _ _ _ (by simp [length_bitEncode_bits, length_delimit]; omega),
    afterFrame_delimit]

-- Store a framed state at the start of a fixed-capacity word.
private def capacityStep (f : Bits → Bits) (s : Bits) : Bits :=
  let t := delimit (f (firstFrame s))
  if t.length ≤ s.length then t ++ s.drop t.length else s

private theorem capacityStep_length (f : Bits → Bits) (s : Bits) :
    (capacityStep f s).length = s.length := by
  unfold capacityStep
  dsimp only
  split
  · simp only [List.length_append, List.length_drop]
    omega
  · rfl

private theorem polyCapacityStep {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (capacityStep f) := by
  have ht := (polyFirstFrame.comp hf).comp polyDelimit
  have h := polyIte ((polyPair polyId ht).comp polyLengthLe)
    (polyAppend ht (polyDrop ht polyId)) polyId
  unfold capacityStep
  simpa only [Function.comp_apply, id_eq, decide_eq_true_eq] using h

private def paddingFormula (m : ℕ) : Cslib.Logic.LegacyPL.CNF :=
  List.replicate (m + 16) [(0, true)]

private theorem polyPaddingFormula :
    IsPolyTime (fun xs : Bits => encodeCNF (paddingFormula xs.length)) := by
  let C : Cslib.Logic.LegacyPL.CNFClause := [(0, true)]
  let f (_ : Unit) (_ : Bool) := ((), [true])
  let g (_ : Unit) (_ : Bool) := ((), encodeClause C)
  have hf (xs : Bits) :
      scan f (fun _ => List.replicate 16 true ++ [false]) () xs =
        List.replicate (xs.length + 16) true ++ [false] := by
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      change true :: scan f (fun _ => List.replicate 16 true ++ [false]) () xs =
        List.replicate (xs.length + 16 + 1) true ++ [false]
      exact congrArg (true :: ·) ih
  have hg (xs : Bits) :
      scan g (fun _ => (List.replicate 16 C).flatMap encodeClause) () xs =
        (List.replicate (xs.length + 16) C).flatMap encodeClause := by
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      change encodeClause C ++ scan g (fun _ => (List.replicate 16 C).flatMap encodeClause) () xs =
        (List.replicate (xs.length + 16 + 1) C).flatMap encodeClause
      exact congrArg (encodeClause C ++ ·) ih
  have h := polyAppend (polyScan f (fun _ => List.replicate 16 true ++ [false]) ())
    (polyScan g (fun _ => (List.replicate 16 C).flatMap encodeClause) ())
  convert h using 2 with xs
  rw [hf, hg]
  simp only [encodeCNF, paddingFormula, List.length_replicate, List.append_assoc,
    List.singleton_append, C]

-- Singleton clauses give a CLIQUE bitmap with quadratic length.
private def padding (xs : Bits) : Bits :=
  let p := reduceClique (encodeCNF (paddingFormula xs.length))
  p ++ p

private theorem polyPadding : IsPolyTime padding :=
  polyAppend (polyPaddingFormula.comp isPolyTime_reduceClique)
    (polyPaddingFormula.comp isPolyTime_reduceClique)

private theorem padding_length (xs : Bits) :
    (xs.length + 15) ^ 2 ≤ (padding xs).length := by
  simp only [padding, reduceClique_encodeCNF]
  have ho : (occs (paddingFormula xs.length)).length = xs.length + 16 := by
    have h := congrArg List.length (EmitClique.occs_snd (paddingFormula xs.length))
    simpa only [List.length_map, paddingFormula, List.flatten_replicate_singleton,
      List.length_replicate] using h
  simp only [toClique, encodeKG, List.length_append, List.length_replicate, List.length_cons,
    cliqueBits, List.length_map, ho]
  have h := two_mul_length_pairs (xs.length + 16)
  have h' : (xs.length + 16) - 1 = xs.length + 15 := by omega
  rw [h'] at h
  nlinarith

private def skipFrames : ℕ → Bits → Bits
  | 0 => id
  | j + 1 => afterFrame ∘ skipFrames j

private theorem polySkipFrames (j : ℕ) : IsPolyTime (skipFrames j) := by
  induction j with
  | zero => exact polyId
  | succ j ih => exact ih.comp polyAfterFrame

private def slot (j : ℕ) := firstFrame ∘ skipFrames j

private theorem polySlot (j : ℕ) : IsPolyTime (slot j) := (polySkipFrames j).comp polyFirstFrame

private def unary (n : ℕ) : Bits := List.replicate n true

private def packState (n i j b o : Bits) : Bits :=
  delimit n ++ (delimit i ++ (delimit j ++ (delimit b ++ o)))

private theorem polyPackState {n i j b o : Bits → Bits}
    (hn : IsPolyTime n) (hi : IsPolyTime i) (hj : IsPolyTime j)
    (hb : IsPolyTime b) (ho : IsPolyTime o) :
    IsPolyTime (fun s => packState (n s) (i s) (j s) (b s) (o s)) :=
  polyPack hn (polyPack hi (polyPack hj (polyPack hb ho)))

private def state (N i j : ℕ) (b o : Bits) : Bits :=
  packState (unary N) (unary i) (unary j) b o

private theorem state_length (N i j : ℕ) (b o : Bits) :
    (state N i j b o).length = 2 * (N + i + j + b.length) + o.length + 4 := by
  simp only [state, packState, unary, List.length_append, length_delimit, List.length_replicate]
  omega

private def edgeCode (i j : Bits) : Bits :=
  delimit (delimit (Computability.encodeNat i.length) ++ Computability.encodeNat j.length)

private theorem polyEdgeCode {i j : Bits → Bits} (hi : IsPolyTime i) (hj : IsPolyTime j) :
    IsPolyTime (fun s => edgeCode (i s) (j s)) := by
  have hn : IsPolyTime (fun x : Bits => Computability.encodeNat x.length) := by
    simpa only [Function.comp_def, show ∀ v : Bits, firstFrame (delimit v) = v from
      fun v => by simpa using firstFrame_delimit v []] using polyFramedLength.comp polyFirstFrame
  exact (polyAppend (hi.comp polyFramedLength) (hj.comp hn)).comp polyDelimit

private theorem edgeCode_unary (i j : ℕ) :
    edgeCode (unary i) (unary j) = delimit (bitEncode ((i, j) : ℕ × ℕ)) := by
  simp only [edgeCode, unary, List.length_replicate]
  rfl

private theorem edgeCode_length {N i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    (edgeCode (unary i) (unary j)).length ≤ 6 * N + 3 := by
  rw [edgeCode_unary, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
  change 2 * (2 * i.size + j.size + 1) + 1 ≤ 6 * N + 3
  have hi' : i.size ≤ i := Nat.size_le.2 Nat.lt_two_pow_self
  have hj' : j.size ≤ j := Nat.size_le.2 Nat.lt_two_pow_self
  omega

private def edgeStep (fill : Bool) (s : Bits) : Bits :=
  let n := slot 0 s
  let i := slot 1 s
  let j := slot 2 s
  let b := slot 3 s
  let o := skipFrames 4 s
  if n.length ≤ i.length then s
  else if j.length ≤ i.length then packState n (true :: i) n b o
  else packState n i j.tail b.tail
    (o ++ if fill || b.headD false then edgeCode i j else [])

private theorem polyEdgeStep (fill : Bool) : IsPolyTime (edgeStep fill) := by
  have hone : IsPolyTime (fun s => true :: slot 1 s) := polyAppend (polyConst [true]) (polySlot 1)
  have hh : IsPolyTime (fun s => fill || (slot 3 s).headD false) := by
    cases fill
    · simpa using polyHead (polySlot 3)
    · simpa using polyHead (polyConst [true])
  have h := polyIte ((polyPair (polySlot 1) (polySlot 0)).comp polyLengthLe) polyId
    (polyIte ((polyPair (polySlot 1) (polySlot 2)).comp polyLengthLe)
      (polyPackState (polySlot 0) hone (polySlot 0) (polySlot 3) (polySkipFrames 4))
      (polyPackState (polySlot 0) (polySlot 1) ((polySlot 2).comp polyTail)
        ((polySlot 3).comp polyTail) (polyAppend (polySkipFrames 4)
          (polyIte hh (polyEdgeCode (polySlot 1) (polySlot 2)) (polyConst [])))))
  unfold edgeStep
  simpa only [Function.comp_apply, id_eq, decide_eq_true_eq] using h

private theorem skip_output (N i j : ℕ) (b o : Bits) :
    skipFrames 4 (state N i j b o) = o := by
  simp [skipFrames, state, packState, Function.comp_def, afterFrame_delimit]

private theorem edgeStep_state (fill : Bool) (N i j : ℕ) (b o : Bits) :
    edgeStep fill (state N i j b o) =
      if N ≤ i then state N i j b o
      else if j ≤ i then state N (i + 1) N b o
      else state N i (j - 1) b.tail
        (o ++ if fill || b.headD false then delimit (bitEncode ((i, j) : ℕ × ℕ)) else []) := by
  have htail : (unary j).tail = unary (j - 1) := by cases j <;> rfl
  have hsucc : true :: unary i = unary (i + 1) := rfl
  simp only [edgeStep, slot, Function.comp_apply, skipFrames, id_eq, state, packState,
    firstFrame_delimit, afterFrame_delimit, show ∀ n, (unary n).length = n from
      fun n => List.length_replicate, edgeCode_unary, htail, hsucc]

private def row (i j : ℕ) : List (ℕ × ℕ) :=
  ((List.range (j + 1)).reverse.filter (i < ·)).map (i, ·)

private theorem row_step {i j : ℕ} (h : i < j) :
    row i j = (i, j) :: row i (j - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simp [row, List.range_succ, h]

private theorem row_empty {i j : ℕ} (h : j ≤ i) : row i j = [] := by
  apply List.eq_nil_iff_forall_not_mem.2
  rintro ⟨u, v⟩ hm
  simp only [row, List.mem_map, List.mem_filter, List.mem_reverse, List.mem_range,
    decide_eq_true_eq, Prod.mk.injEq] at hm
  obtain ⟨w, ⟨hw, hi⟩, -, -⟩ := hm
  omega

private def remaining (N i j : ℕ) : List (ℕ × ℕ) :=
  row i j ++ (((List.range (N + 1)).drop (i + 1)).flatMap fun u => row u N)

private theorem remaining_start (n : ℕ) :
    remaining (n - 1) 0 (n - 1) = pairs n := by
  cases n with
  | zero => rfl
  | succ n =>
    have h : List.range (n + 1) = 0 :: (List.range (n + 1)).drop 1 := by
      rw [List.range_succ_eq_map]
      rfl
    exact (congrArg (fun xs => xs.flatMap fun i => row i n) h).symm

private theorem remaining_row {N i j : ℕ} (h : i < j) :
    remaining N i j = (i, j) :: remaining N i (j - 1) := by
  simp [remaining, row_step h]

private theorem remaining_shift {N i j : ℕ} (hi : i < N) (hj : j ≤ i) :
    remaining N i j = remaining N (i + 1) N := by
  rw [remaining, row_empty hj, List.nil_append, remaining]
  have hh : (List.range (N + 1)).drop (i + 1) =
      (i + 1) :: (List.range (N + 1)).drop (i + 2) := by
    rw [List.drop_eq_getElem_cons (by simp; omega), List.getElem_range]
  rw [hh, List.flatMap_cons]

private theorem remaining_done {N j : ℕ} (hj : j ≤ N) : remaining N N j = [] := by
  simp [remaining, row_empty hj, List.drop_eq_nil_of_le]

private def chosen (fill : Bool) : List (ℕ × ℕ) → Bits → List (ℕ × ℕ)
  | [], _ => []
  | p :: ps, b =>
    if fill || b.headD false then p :: chosen fill ps b.tail else chosen fill ps b.tail

private theorem chosen_true (ps : List (ℕ × ℕ)) (bs : Bits) : chosen true ps bs = ps := by
  induction ps generalizing bs with
  | nil => rfl
  | cons p ps ih => simp [chosen, ih]

private theorem chosen_false (ps : List (ℕ × ℕ)) (bs : Bits) :
    chosen false ps bs = (ps.zip bs).filterMap fun (p, b) => if b then some p else none := by
  induction ps generalizing bs with
  | nil => rfl
  | cons p ps ih =>
    cases bs with
    | nil => simpa [chosen] using ih []
    | cons b bs => cases b <;> simp [chosen, ih]

private theorem bitEncode_edge_cons (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) :
    bitEncode (p :: ps) = delimit (bitEncode p) ++ bitEncode ps := rfl

private theorem capacityStep_apply {f : Bits → Bits} {s t p : Bits}
    (h : f s = t) (hl : (delimit t).length ≤ (delimit s ++ p).length) :
    capacityStep f (delimit s ++ p) =
      delimit t ++ (delimit s ++ p).drop (delimit t).length := by
  simp only [capacityStep, firstFrame_delimit, h, hl, ite_true]

private def rank (N i j : ℕ) : ℕ := (N - i) * (N + 1) + j

private def cost (N : ℕ) : ℕ := 16 * N + 12

private theorem capacity_edge_run (fill : Bool) (fuel N i j : ℕ) (b o p : Bits)
    (hi : i ≤ N) (hj : j ≤ N) (hsteps : rank N i j ≤ fuel)
    (hcap : (delimit (state N i j b o)).length + rank N i j * cost N ≤
      (delimit (state N i j b o) ++ p).length) :
    skipFrames 4 (firstFrame
      ((capacityStep (edgeStep fill))^[fuel] (delimit (state N i j b o) ++ p))) =
      o ++ bitEncode (chosen fill (remaining N i j) b) := by
  by_cases hed : i = N
  · subst i
    have hfix : capacityStep (edgeStep fill) (delimit (state N N j b o) ++ p) =
        delimit (state N N j b o) ++ p := by
      have hs : edgeStep fill (state N N j b o) = state N N j b o := by simp [edgeStep_state]
      have hl : (delimit (state N N j b o)).length ≤ (delimit (state N N j b o) ++ p).length := by
        simp only [List.length_append]
        omega
      rw [capacityStep_apply hs hl]
      simp
    clear hsteps
    have hiter : (capacityStep (edgeStep fill))^[fuel] (delimit (state N N j b o) ++ p) =
        delimit (state N N j b o) ++ p := by
      induction fuel with
      | zero => rfl
      | succ fuel ih => rw [Function.iterate_succ_apply, hfix, ih]
    rw [hiter, firstFrame_delimit, skip_output, remaining_done hj]
    simp [chosen, show bitEncode ([] : List (ℕ × ℕ)) = [] from rfl]
  have hi' : i < N := lt_of_le_of_ne hi hed
  have hrpos : 0 < rank N i j := by
    unfold rank
    have : 0 < (N - i) * (N + 1) := Nat.mul_pos (by omega) (by omega)
    omega
  cases fuel with
  | zero => omega
  | succ fuel =>
    let s := delimit (state N i j b o) ++ p
    change (delimit (state N i j b o)).length + rank N i j * cost N ≤ s.length at hcap
    have advance {i' j' : ℕ} {b' o' : Bits}
        (hi' : i' ≤ N) (hj' : j' ≤ N) (hr : rank N i' j' < rank N i j)
        (hcode : (delimit (state N i' j' b' o')).length ≤
          (delimit (state N i j b o)).length + cost N)
        (hstep : edgeStep fill (state N i j b o) = state N i' j' b' o') :
        skipFrames 4 (firstFrame
          ((capacityStep (edgeStep fill))^[fuel + 1] s)) =
          o' ++ bitEncode (chosen fill (remaining N i' j') b') := by
      have hmul := Nat.mul_le_mul_right (cost N) (Nat.succ_le_of_lt hr)
      rw [Nat.succ_mul] at hmul
      have hl : (delimit (state N i' j' b' o')).length ≤ s.length := by omega
      have hc : (delimit (state N i' j' b' o')).length + rank N i' j' * cost N ≤ s.length :=
        by omega
      have hlen := capacityStep_length (edgeStep fill) s
      have hs := capacityStep_apply (p := p) hstep hl
      rw [Function.iterate_succ_apply, hs]
      refine capacity_edge_run fill fuel N i' j' b' o' _ hi' hj' (by omega) ?_
      rw [← hs, hlen]
      exact hc
    by_cases hji : j ≤ i
    · rw [remaining_shift hi' hji]
      apply advance (i' := i + 1) (j' := N) (b' := b) (o' := o) (by omega) le_rfl
      · unfold rank
        have he : N - i = (N - (i + 1)) + 1 := by omega
        rw [he, Nat.add_mul, Nat.one_mul]
        omega
      · simp only [length_delimit, state_length, cost]
        omega
      · simp [edgeStep_state, hi'.not_ge, hji]
    · have hij : i < j := by omega
      let add := if fill || b.headD false then delimit (bitEncode ((i, j) : ℕ × ℕ)) else []
      have hadd : add.length ≤ 6 * N + 3 := by
        unfold add
        split
        · rw [← edgeCode_unary]; exact edgeCode_length hi hj
        · simp
      have hrun := advance (i' := i) (j' := j - 1) (b' := b.tail) (o' := o ++ add)
        hi (by omega)
        (by unfold rank; omega)
        (by simp only [length_delimit, state_length, cost, List.length_tail, List.length_append];
            omega)
        (by simp [edgeStep_state, hi'.not_ge, hji, add])
      rw [hrun, remaining_row hij]
      unfold add
      simp only [chosen]
      split <;> simp [bitEncode_edge_cons, List.append_assoc]
termination_by fuel

private def produceStart (s : Bits) : Bits :=
  delimit (packState (firstFrame s).tail [] (firstFrame s).tail (afterFrame s) []) ++
    padding (padding s)

private theorem polyProduceStart : IsPolyTime produceStart := by
  have hs := polyPackState (polyFirstFrame.comp polyTail) (polyConst [])
    (polyFirstFrame.comp polyTail) polyAfterFrame (polyConst [])
  have hp := polyPack hs (polyPadding.comp polyPadding)
  have he : (fun s => delimit
      (packState ((List.tail ∘ firstFrame) s) [] ((List.tail ∘ firstFrame) s)
        (afterFrame s) []) ++ (padding ∘ padding) s) = produceStart := rfl
  exact he ▸ hp

private def produce (fill : Bool) (s : Bits) : Bits :=
  let t := produceStart s
  skipFrames 4 (firstFrame ((capacityStep (edgeStep fill))^[(bitEncode t).length + 1] t))

private theorem polyProduce (fill : Bool) : IsPolyTime (produce fill) := by
  have hstep : IsPolyTime (capacityStep (edgeStep fill)) := polyCapacityStep (polyEdgeStep fill)
  have hl (s : Bits) : (bitEncode (capacityStep (edgeStep fill) s)).length ≤
      (bitEncode s).length + 0 := by
    simp only [length_bitEncode_bits, capacityStep_length, Nat.add_zero, le_refl]
  have hiter := MetaMathlibExt.ComplexityTheory.IsPolyTime.iterate hstep 0 hl
  have h := (polyProduceStart.comp hiter).comp (polyFirstFrame.comp (polySkipFrames 4))
  have he : ((skipFrames 4 ∘ firstFrame) ∘
      (fun s => (capacityStep (edgeStep fill))^[(bitEncode s).length + 1] s) ∘ produceStart) =
        produce fill := rfl
  exact he ▸ h

private theorem produce_spec (fill : Bool) (n : ℕ) (b : Bits) :
    produce fill (delimit (unary n) ++ b) = bitEncode (chosen fill (pairs n) b) := by
  let s := delimit (unary n) ++ b
  let N := n - 1
  have htail : (unary n).tail = unary N := by
    cases n <;> rfl
  have hs : produceStart s = delimit (state N 0 N b []) ++ padding (padding s) := by
    unfold produceStart s state
    rw [firstFrame_delimit, afterFrame_delimit, htail]
    rfl
  have hn : N ≤ s.length := by
    simp only [N, s, unary, length_delimit, List.length_append, List.length_replicate]
    omega
  have hb : b.length ≤ s.length := by simp [s]
  have hr : rank N 0 N ≤ (s.length + 1) ^ 2 := by
    have hm := Nat.mul_le_mul (show N ≤ s.length from hn)
      (show N + 1 ≤ s.length + 1 by omega)
    simp only [rank, Nat.sub_zero]
    nlinarith
  have hm := Nat.mul_le_mul hr (show cost N ≤ 16 * (s.length + 1) by unfold cost; omega)
  have hpad₁ := padding_length s
  have hpad₂ := padding_length (padding s)
  have hpow : ((s.length + 15) ^ 2) ^ 2 ≤ (padding (padding s)).length :=
    (Nat.pow_le_pow_left (show (s.length + 15) ^ 2 ≤ (padding s).length + 15 by omega) 2).trans
      hpad₂
  have hcap : (delimit (state N 0 N b [])).length + rank N 0 N * cost N ≤
      (padding (padding s)).length := by
    simp only [length_delimit, state_length, List.length_nil, Nat.add_zero] at ⊢
    have hbig : 12 * s.length + 9 + (s.length + 1) ^ 2 * (16 * (s.length + 1)) ≤
        ((s.length + 15) ^ 2) ^ 2 := by
      nlinarith [Nat.zero_le (s.length ^ 2), Nat.zero_le (s.length ^ 3),
        Nat.zero_le (s.length ^ 4)]
    exact le_trans (by omega) (hbig.trans hpow)
  have hrs : rank N 0 N ≤ (bitEncode (produceStart s)).length + 1 := by
    rw [hs, length_bitEncode_bits, List.length_append]
    have := Nat.le_mul_of_pos_right (rank N 0 N) (show 0 < cost N by simp [cost])
    omega
  change produce fill s = _
  rw [produce, hs, capacity_edge_run fill _ _ _ _ _ _ _ (by omega) le_rfl
    (by rwa [← hs]) (by simp only [List.length_append]; omega)]
  simp [N, remaining_start]

private def convertInstance (s : Bits) : Bits :=
  let k := beforeZero s
  let n := beforeZero (afterZero s)
  let b := afterZero (afterZero s)
  if k.length ≤ n.length then
    delimit (Computability.encodeNat n.length) ++
      (delimit (produce false (delimit n ++ b)) ++
        (delimit (Computability.encodeNat n.length) ++ produce true (delimit k)))
  else [true]

private theorem polyConvertInstance : IsPolyTime convertInstance := by
  have hn := polyAfterZero.comp polyBeforeZero
  have hb := polyAfterZero.comp polyAfterZero
  have hc := hn.comp polyFramedLength
  have hp := ((polyBeforeZero.comp polyDelimit).comp (polyProduce true))
  have hg := (polyPack hn hb).comp (polyProduce false)
  have h := polyIte ((polyPair hn polyBeforeZero).comp polyLengthLe)
    (polyAppend hc (polyPack hg (polyAppend hc hp))) (polyConst [true])
  unfold convertInstance
  simpa only [Function.comp_apply, decide_eq_true_eq] using h

private theorem convertInstance_correct (k n : ℕ) (b : Bits)
    (hb : b.length = (pairs n).length) :
    cliqueDec (encodeKG k n b) = graphMinorTestingDec (convertInstance (encodeKG k n b)) := by
  rw [Bool.eq_iff_iff, cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hb]
  simp only [convertInstance, encodeKG, beforeZero_unary, afterZero_unary, List.length_replicate]
  split
  next hk =>
    have hp : produce true (unary k |> delimit) = bitEncode (pairs k) := by
      simpa [chosen_true] using produce_spec true k []
    change (∃ s, (toGraph n b).IsNClique k s) ↔
      graphMinorTestingDec (delimit (Computability.encodeNat n) ++
        (delimit (produce false (delimit (unary n) ++ b)) ++
          (delimit (Computability.encodeNat n) ++ produce true (delimit (unary k))))) = true
    rw [produce_spec, chosen_false, hp]
    exact (clique_instance n k hk b).symm
  next hk =>
    have hnone : bitDecode (α := GraphMinorTestingInstance) [true] = none := rfl
    simp only [graphMinorTestingDec, hnone, Bool.false_eq_true, iff_false]
    rintro ⟨s, hs⟩
    have hcard : s.card ≤ n := by
      simpa using Finset.card_le_univ s
    exact hk (hs.card_eq ▸ hcard)

end Helpers

/-- **SAT reduces to GRAPH MINOR TESTING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Matoušek and Thomas (1992); Gima, Kumabe, Kurita, Okada and
Otachi (2024), Section 1.2. -/
public theorem satDec_polyManyOneRed_graphMinorTesting :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec graphMinorTestingDec
    := by
  refine ⟨convertInstance ∘ Cslib.Complexity.Karp.reduceClique,
    Cslib.Complexity.Karp.isPolyTime_reduceClique.comp polyConvertInstance, ?_⟩
  intro x
  apply (Cslib.Complexity.Karp.satDec_eq_cliqueDec_reduceClique x).trans
  simp only [Function.comp_apply]
  unfold Cslib.Complexity.Karp.reduceClique
  split
  · apply convertInstance_correct
    simp [Cslib.Complexity.Karp.cliqueBits]
  · exact convertInstance_correct 1 0 [] rfl

end MetaMathlibExt.Complexity.NPComplete.GraphMinorTesting
