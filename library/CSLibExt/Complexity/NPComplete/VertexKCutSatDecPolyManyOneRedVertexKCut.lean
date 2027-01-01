/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.VertexKCutDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.SubsetSumCorrect
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Finset.Preimage

/-!
# SAT reduces to VERTEX K-CUT

The theorem `satDec_polyManyOneRed_vertexKCut` composes the Karp reductions to VERTEX-COVER
with a leaf construction. Each original vertex gets a leaf, and each original edge specifies
a pair of leaves to separate. A vertex cover leaves only isolated vertices and disjoint spokes.
Conversely, any original edge whose endpoints survive gives a three-edge walk between its leaves.
Every vertex has weight two and the cut budget is `2 * k + 1`.

For the encoding, an extra row of true bits lets the existing adjacency-matrix converter
enumerate every vertex, including isolated vertices. The reduction reads the resulting binary
edge list to write the graph and the pairs. Two labels reserved for the extra vertex are unused.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.VertexKCut

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp

private abbrev Edge := ℕ × ℕ

private def core (u : ℕ) := 2 * (u + 1)

private def leaf (u : ℕ) := core u + 1

private def spoke (u : ℕ) : Edge := (core u, leaf u)

private def wire (e : Edge) : Edge := (core e.1, core e.2)

private def request (e : Edge) : Edge := (leaf e.1, leaf e.2)

private def gadget (k n : ℕ) (es : List Edge) : VertexKCutInstance :=
  (2 * (n + 1), (List.range n).reverse.map spoke ++ es.map wire,
    es.map request, List.replicate (2 * (n + 1)) 2, 2 * k + 1)

private theorem core_injective : Function.Injective core := by
  intro a b h
  unfold core at h
  omega

private theorem wire_injective : Function.Injective wire := by
  intro a b h
  exact Prod.ext (core_injective (congrArg Prod.fst h)) (core_injective (congrArg Prod.snd h))

private theorem gadget_wellFormed {k n : ℕ} {es : List Edge} (hd : es.Nodup)
    (hb : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) : WellFormed (gadget k n es) := by
  have ord (e : Edge) (he : e ∈ (gadget k n es).2.1) :
      e.1 < e.2 ∧ e.2 < 2 * (n + 1) := by
    rcases List.mem_append.mp he with h | h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      simp only [List.mem_reverse, List.mem_range] at hi
      simp only [spoke, leaf, core]
      omega
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      obtain ⟨h₁, h₂⟩ := hb p hp
      simp only [wire, core]
      omega
  refine ⟨⟨List.nodup_append.mpr ⟨?_, hd.map wire_injective, ?_⟩, ?_⟩, ?_, by simp [gadget]⟩
  · exact (List.nodup_reverse.mpr List.nodup_range).map fun _ _ h =>
      core_injective (congrArg Prod.fst h)
  · intro e he f hf hef
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp he
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hf
    have hh := congrArg Prod.snd hef
    simp only [spoke, wire, leaf, core] at hh
    omega
  · intro e he
    obtain ⟨hlt, hn⟩ := ord e he
    exact ⟨hlt.trans hn, hn, hlt.ne, fun hr => hlt.not_gt (ord _ hr).1⟩
  · intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    obtain ⟨h₁, h₂⟩ := hb e he
    simp only [request, leaf, core, gadget]
    omega

private theorem weight_eq {k n : ℕ} {es : List Edge} (C : Finset (Fin (gadget k n es).1)) :
    (∑ v ∈ C, (gadget k n es).2.2.2.1.getD v 0) = 2 * C.card := by
  have h (v : Fin (gadget k n es).1) : (gadget k n es).2.2.2.1.getD v 0 = 2 := by
    exact List.getD_replicate _ v.isLt
  simp only [h, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]

private theorem reachable_preserves {V : Type} {G : SimpleGraph V} {f : V → ℕ}
    (h : ∀ ⦃a b⦄, G.Adj a b → f a = f b) {a b : V} (hr : G.Reachable a b) :
    f a = f b := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (h hadj).trans ih

private theorem induced_adj_iff {i : VertexKCutInstance} {S : Set (Fin i.1)} (a b : S) :
    ((Graph i).induce S).Adj a b ↔
      a.val ≠ b.val ∧
        (((a.val : ℕ), (b.val : ℕ)) ∈ i.2.1 ∨ ((b.val : ℕ), (a.val : ℕ)) ∈ i.2.1) :=
  Iff.rfl

private theorem feasible_of_cover {k n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (s : Finset (Fin n))
    (hs : s.card ≤ k)
    (hc : ∀ e ∈ es, ∃ u ∈ s, (u : ℕ) = e.1 ∨ (u : ℕ) = e.2) :
    VertexKCutFeasible (gadget k n es) := by
  let emb : Fin n ↪ Fin (gadget k n es).1 :=
    ⟨fun u => ⟨core u, by have := u.isLt; change core u < 2 * (n + 1); unfold core; omega⟩,
      fun _ _ h => Fin.ext (core_injective (congrArg Fin.val h))⟩
  let C := s.map emb
  refine ⟨C, ?_, ?_, ?_⟩
  · intro v hv p hp
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hp
    change leaf e.1 ≠ core u ∧ leaf e.2 ≠ core u
    unfold leaf core
    omega
  · rw [weight_eq, Finset.card_map]
    change 2 * s.card ≤ 2 * k + 1
    omega
  · intro p hp hp₁ hp₂ haC hbC hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    let label (v : ((C : Set (Fin (gadget k n es).1))ᶜ : Set _)) := (v.val : ℕ) / 2
    have same ⦃a b : ((C : Set (Fin (gadget k n es).1))ᶜ : Set _)⦄
        (h : ((Graph (gadget k n es)).induce ((C : Set _)ᶜ)).Adj a b) :
        label a = label b := by
      have h' := (induced_adj_iff a b).mp h
      have go (a b : ((C : Set (Fin (gadget k n es).1))ᶜ : Set _))
          (hm : ((a.val : ℕ), (b.val : ℕ)) ∈ (gadget k n es).2.1) :
          label a = label b := by
        rcases List.mem_append.mp hm with hsp | hw
        · obtain ⟨u, -, h⟩ := List.mem_map.mp hsp
          simp only [Prod.ext_iff, spoke, leaf, core] at h
          change (a.val : ℕ) / 2 = (b.val : ℕ) / 2
          omega
        · obtain ⟨f, hf, h⟩ := List.mem_map.mp hw
          obtain ⟨u, hu, hu'⟩ := hc f hf
          simp only [Prod.ext_iff, wire] at h
          have gone (v : Fin (gadget k n es).1) (hv : core u = v.val) : v ∈ C :=
            Finset.mem_map.mpr ⟨u, hu, Fin.ext hv⟩
          rcases hu' with hu' | hu'
          · exact (a.property (gone a.val (by rw [hu', h.1]))).elim
          · exact (b.property (gone b.val (by rw [hu', h.2]))).elim
      exact h'.2.elim (go a b) (fun hm => (go b a hm).symm)
    have eq := reachable_preserves (f := label) same hr
    change leaf e.1 / 2 = leaf e.2 / 2 at eq
    have hlt := (hb e he).1
    unfold leaf core at eq
    omega

private theorem cover_of_feasible {k n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n)
    (h : VertexKCutFeasible (gadget k n es)) :
    ∃ s : Finset (Fin n), s.card ≤ k ∧
      ∀ e ∈ es, ∃ u ∈ s, (u : ℕ) = e.1 ∨ (u : ℕ) = e.2 := by
  obtain ⟨C, hspecial, hweight, hsep⟩ := h
  let f (u : Fin n) : Fin (gadget k n es).1 :=
    ⟨core u, by have := u.isLt; change core u < 2 * (n + 1); unfold core; omega⟩
  have hf : Function.Injective f := fun _ _ he => Fin.ext (core_injective (congrArg Fin.val he))
  let s := C.preimage f hf.injOn
  refine ⟨s, ?_, ?_⟩
  · have hcard : s.card ≤ C.card := by
      let emb : Fin n ↪ Fin (gadget k n es).1 := ⟨f, hf⟩
      rw [← Finset.card_map (f := emb)]
      apply Finset.card_le_card
      intro a ha
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
      exact Finset.mem_preimage.mp hu
    rw [weight_eq] at hweight
    change 2 * C.card ≤ 2 * k + 1 at hweight
    omega
  · intro e he
    obtain ⟨hlt, hv⟩ := hb e he
    let u : Fin n := ⟨e.1, hlt.trans hv⟩
    let v : Fin n := ⟨e.2, hv⟩
    by_contra! hn
    have huC : f u ∈ ((C : Set _)ᶜ : Set _) := fun hu =>
      (hn u (Finset.mem_preimage.mpr hu)).1 rfl
    have hvC : f v ∈ ((C : Set _)ᶜ : Set _) := fun hv' =>
      (hn v (Finset.mem_preimage.mpr hv')).2 rfl
    have hm : request e ∈ (gadget k n es).2.2.1 := List.mem_map.mpr ⟨e, he, rfl⟩
    have hL (a : Fin n) : leaf a < (gadget k n es).1 := by
      have := a.isLt
      change leaf a < 2 * (n + 1)
      unfold leaf core
      omega
    have hpC : (⟨leaf u, hL u⟩ : Fin (gadget k n es).1) ∈ ((C : Set _)ᶜ : Set _) :=
      fun hmem => (hspecial _ hmem _ hm).1 rfl
    have hqC : (⟨leaf v, hL v⟩ : Fin (gadget k n es).1) ∈ ((C : Set _)ᶜ : Set _) :=
      fun hmem => (hspecial _ hmem _ hm).2 rfl
    let H := (Graph (gadget k n es)).induce ((C : Set _)ᶜ)
    have sp (a : Fin n) (hfC : f a ∈ ((C : Set _)ᶜ : Set _))
        (haC : (⟨leaf a, hL a⟩ : Fin (gadget k n es).1) ∈ ((C : Set _)ᶜ : Set _)) :
        H.Adj ⟨f a, hfC⟩ ⟨⟨leaf a, hL a⟩, haC⟩ := by
      apply (induced_adj_iff (i := gadget k n es) _ _).mpr
      refine ⟨?_, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨a, by simp, rfl⟩))⟩
      intro heq
      have hval := congrArg Fin.val heq
      change core a = leaf a at hval
      unfold leaf at hval
      omega
    have mid : H.Adj ⟨f u, huC⟩ ⟨f v, hvC⟩ := by
      apply (induced_adj_iff (i := gadget k n es) _ _).mpr
      exact ⟨fun heq => hlt.ne (congrArg Fin.val (hf heq)),
        .inl (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))⟩
    exact hsep _ hm (hL u) (hL v) hpC hqC
      ((sp u huC hpC).symm.reachable.trans (mid.reachable.trans (sp v hvC hqC).reachable))

/-! ### Extracting the edges from the adjacency matrix -/

open Cslib.Complexity.DensestKSubgraph.Internal (markedEdges)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (edgesOfBits cliqueToDensest)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan polyAppend polyDelimit)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open Computability (encodeNat decodeNat decode_encodeNat)

private theorem edgeList_sublist (n : ℕ) (bs : List Bool) (h : bs.length = (pairs n).length) :
    (edgesOfBits n bs).Sublist (pairs n) := by
  have hx : (pairs n) = ((pairs n).zip bs).map Prod.fst := (List.map_fst_zip h.ge).symm
  conv_rhs => rw [hx]
  have he : edgesOfBits n bs = (((pairs n).zip bs).filter Prod.snd).map Prod.fst := by
    simp only [edgesOfBits, markedEdges, ← List.filterMap_eq_filter, List.map_filterMap]
    congr 1
    funext a
    cases a with
    | mk p b => cases b <;> rfl
  rw [he]
  exact List.filter_sublist.map _

private theorem edgeList_mem {n : ℕ} {bs : List Bool} {e : Edge}
    (h : bs.length = (pairs n).length) :
    e ∈ edgesOfBits n bs ↔
      ∃ j, ∃ hj : j < (pairs n).length, (pairs n)[j] = e ∧ bs.getD j false = true := by
  simp only [edgesOfBits, markedEdges, List.mem_filterMap]
  constructor
  · rintro ⟨⟨p, b⟩, hm, hb⟩
    cases b
    · simp at hb
    · obtain ⟨j, hj, hj'⟩ := List.mem_iff_getElem.mp hm
      have hp : j < (pairs n).length := by simpa [h] using hj
      have hq : j < bs.length := by omega
      simp only [List.getElem_zip, Prod.mk.injEq] at hj'
      exact ⟨j, hp, hj'.1.trans (Option.some.inj hb),
        (List.getD_eq_getElem _ _ hq).trans hj'.2⟩
  · rintro ⟨j, hj, rfl, hbit⟩
    have hq : j < bs.length := by omega
    rw [List.getD_eq_getElem _ _ hq] at hbit
    refine ⟨((pairs n)[j], true), List.mem_iff_getElem.mpr ⟨j, by simp [h, hj], ?_⟩, rfl⟩
    simp [List.getElem_zip, hbit]

private theorem edgeList_cover {n : ℕ} {bs : List Bool} (h : bs.length = (pairs n).length)
    (s : Finset (Fin n)) :
    (toGraph n bs).IsVertexCover (s : Set (Fin n)) ↔
      ∀ e ∈ edgesOfBits n bs, ∃ u ∈ s, (u : ℕ) = e.1 ∨ (u : ℕ) = e.2 := by
  rw [isVertexCover_toGraph_iff h (S := s.image Fin.val) (by simp [Fin.val_inj])]
  constructor
  · intro hc e he
    obtain ⟨j, hj, rfl, hbit⟩ := (edgeList_mem h).mp he
    rcases hc j hj hbit with h₁ | h₂
    · obtain ⟨v, hv, he⟩ := Finset.mem_image.mp h₁
      exact ⟨v, hv, .inl he⟩
    · obtain ⟨v, hv, he⟩ := Finset.mem_image.mp h₂
      exact ⟨v, hv, .inr he⟩
  · intro hc j hj hbit
    obtain ⟨u, hu, huv | huv⟩ := hc _ ((edgeList_mem h).mpr ⟨j, hj, rfl, hbit⟩)
    · exact .inl (Finset.mem_image.mpr ⟨u, hu, huv⟩)
    · exact .inr (Finset.mem_image.mpr ⟨u, hu, huv⟩)

private theorem edges_with_extra_row (n : ℕ) (bs : List Bool) :
    edgesOfBits (n + 1) (List.replicate n true ++ bs) =
      ((List.range n).reverse.map fun j => (0, j + 1)) ++
        (edgesOfBits n bs).map (fun e => (e.1 + 1, e.2 + 1)) := by
  rw [edgesOfBits, KGVerify.pairs_succ, markedEdges, List.zip_append (by simp)]
  simp only [List.filterMap_append]
  congr 1
  · have h : List.replicate n true = ((List.range n).reverse.map fun _ => true) := by simp
    rw [h, List.zip_map', List.filterMap_map]
    simp
  · rw [edgesOfBits, markedEdges, List.zip_map_left, List.filterMap_map, List.map_filterMap]
    congr 1
    funext a
    cases a with
    | mk p b => cases b <;> rfl

/-! ### Polynomial-time encoding of the graph and the terminal pairs -/

private abbrev Word := List Bool

private def unaryPrefix : Word → Word :=
  scan (fun q b => (q && b, if q && b then [true] else [])) (fun _ => []) true

private def unaryRest : Word → Word :=
  scan (fun q b => (q && b, if q then [] else [b])) (fun _ => []) true

private theorem unaryPrefix_spec (n : ℕ) (r : Word) :
    unaryPrefix (List.replicate n true ++ false :: r) = List.replicate n true := by
  have h (w : Word) : scan (fun q b => (q && b, if q && b then [true] else []))
      (fun _ => []) false w = [] := by
    induction w with
    | nil => rfl
    | cons b w ih => simpa [scan] using ih
  induction n with
  | zero => exact h r
  | succ n ih => simpa [unaryPrefix, List.replicate_succ, scan] using congrArg (true :: ·) ih

private theorem unaryRest_spec (n : ℕ) (r : Word) :
    unaryRest (List.replicate n true ++ false :: r) = r := by
  have h (w : Word) : scan (fun q b => (q && b, if q then [] else [b]))
      (fun _ => []) false w = w := by
    induction w with
    | nil => rfl
    | cons b w ih => simp [scan, ih]
  induction n with
  | zero => simp [unaryRest, scan, h]
  | succ n ih => simpa [unaryRest, List.replicate_succ, scan] using ih

private def extraRow (x : Word) : Word :=
  let r := unaryRest x
  let row := unaryPrefix r
  unaryPrefix x ++ [false, true] ++ row ++ [false] ++ row ++ unaryRest r

private theorem poly_extraRow : IsPolyTime extraRow := by
  have hp : IsPolyTime unaryPrefix := polyScan _ _ _
  have hr : IsPolyTime unaryRest := polyScan _ _ _
  exact polyAppend (polyAppend (polyAppend (polyAppend (polyAppend hp (polyConst [false, true]))
    (hr.comp hp)) (polyConst [false])) (hr.comp hp)) (hr.comp hr)

private theorem extraRow_spec (k n : ℕ) (bs : Word) :
    extraRow (encodeKG k n bs) = encodeKG k (n + 1) (List.replicate n true ++ bs) := by
  simp only [extraRow, encodeKG, unaryPrefix_spec, unaryRest_spec, List.replicate_succ]
  simp [List.append_assoc]

private def writeWeights (x : Word) : Word :=
  bitEncode ([2, 2] : List ℕ) ++
    scan (fun (_ : Unit) _ => ((), bitEncode ([2, 2] : List ℕ))) (fun _ => []) ()
      (unaryPrefix (unaryRest x))

private theorem poly_writeWeights : IsPolyTime writeWeights :=
  polyAppend (polyConst _) (((polyScan _ _ _ : IsPolyTime unaryRest).comp
    (polyScan _ _ _ : IsPolyTime unaryPrefix)).comp (polyScan _ _ _))

private theorem writeWeights_spec (k n : ℕ) (bs : Word) :
    writeWeights (encodeKG k n bs) = bitEncode (List.replicate (2 * (n + 1)) (2 : ℕ)) := by
  have run (w : Word) :
      scan (fun (_ : Unit) _ => ((), bitEncode ([2, 2] : List ℕ))) (fun _ => []) () w =
        bitEncode (List.replicate (2 * w.length) (2 : ℕ)) := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      simp only [scan, ih, List.length_cons, Nat.mul_succ]
      rw [Nat.add_comm (2 * w.length) 2, List.replicate_add]
      simp [bitEncode_eq_flatMap]
  simp only [writeWeights, encodeKG, unaryRest_spec, unaryPrefix_spec, run,
    List.length_replicate, Nat.mul_succ]
  rw [Nat.add_comm (2 * n) 2, List.replicate_add]
  simp [bitEncode_eq_flatMap]

private def emitPair (demands : Bool) (p : Word) : Word :=
  let a := firstFrame p
  let b := afterFrame p
  if a.isEmpty then
    if demands then [] else delimit (delimit (false :: b) ++ true :: b)
  else delimit (delimit (demands :: a) ++ demands :: b)

private theorem poly_emitPair (demands : Bool) : IsPolyTime (emitPair demands) := by
  have write (low hi : Bool) {f g : Word → Word} (hf : IsPolyTime f) (hg : IsPolyTime g) :
      IsPolyTime (fun x => delimit (delimit (low :: f x) ++ hi :: g x)) :=
    (polyPack (polyAppend (polyConst [low]) hf) (polyAppend (polyConst [hi]) hg)).comp
      polyDelimit
  apply polyIte (polyFirstFrame.comp polyIsEmpty) _ (write demands demands polyFirstFrame
    polyAfterFrame)
  cases demands
  · exact write false true polyAfterFrame polyAfterFrame
  · exact polyConst []

private def pairOutput (demands : Bool) (e : Edge) : List Edge :=
  if e.1 = 0 then
    if demands then [] else [(2 * e.2, 2 * e.2 + 1)]
  else [(2 * e.1 + demands.toNat, 2 * e.2 + demands.toNat)]

private theorem emitPair_spec (demands : Bool) (e : Edge) (h : 0 < e.2) :
    emitPair demands (bitEncode e) = bitEncode (pairOutput demands e) := by
  obtain ⟨a, b⟩ := e
  change 0 < b at h
  change emitPair demands (delimit (encodeNat a) ++ encodeNat b) = _
  have pair (i j : ℕ) : bitEncode (i, j) = delimit (encodeNat i) ++ encodeNat j := rfl
  cases a with
  | zero =>
    cases demands <;>
      simp [emitPair, pairOutput, bitEncode_cons, pair, Emit3.encodeNat_bit0 _ h,
        Emit3.encodeNat_bit1, show encodeNat 0 = [] from rfl,
        show bitEncode ([] : List Edge) = [] from rfl]
  | succ a =>
    have hn : encodeNat (a + 1) ≠ [] := by simp [Emit3.encodeNat_eq_nil]
    cases demands <;>
      simp [emitPair, pairOutput, List.isEmpty_iff, hn, bitEncode_cons, pair,
        Emit3.encodeNat_bit0 _ h, Emit3.encodeNat_bit0 _ (Nat.succ_pos a), Emit3.encodeNat_bit1,
        show bitEncode ([] : List Edge) = [] from rfl]

-- The remaining input is wrapped three times so that removing a frame pays for
-- the bits appended to the result. This length argument applies to all states.
private def framedQueue (pending result : Word) : Word :=
  delimit (delimit (delimit pending)) ++ result

private def pending (s : Word) : Word :=
  firstFrame (firstFrame (firstFrame s))

private def encodeStep (d : Bool) (s : Word) : Word :=
  if (pending s).isEmpty then s else
    framedQueue (afterFrame (pending s)) (afterFrame s ++ emitPair d (firstFrame (pending s)))

private theorem step_size (d : Bool) (s : Word) : (encodeStep d s).length ≤ s.length + 25 := by
  have h₁ := length_frames s
  have h₂ := length_frames (firstFrame s)
  have h₃ := length_frames (firstFrame (firstFrame s))
  have h₄ := length_frames (pending s)
  have emitBound (p : Word) : (emitPair d p).length ≤ 6 * p.length + 9 := by
    have h := length_frames p
    unfold emitPair
    dsimp only
    split
    · cases d <;> simp [length_delimit]
      omega
    · simp only [length_delimit, List.length_append, List.length_cons]
      omega
  have hp := emitBound (firstFrame (pending s))
  unfold pending at h₄ hp
  unfold encodeStep
  split
  · omega
  · simp only [framedQueue, pending, List.length_append, length_delimit]
    omega

private def writePairs (d : Bool) (p : Word) : Word :=
  let start := framedQueue p []
  afterFrame ((encodeStep d)^[((bitEncode start).length + 1)] start)

private theorem poly_writePairs (d : Bool) : IsPolyTime (writePairs d) := by
  have hq : IsPolyTime pending := (polyFirstFrame.comp polyFirstFrame).comp polyFirstFrame
  have wrap := polyDelimit.comp polyDelimit
  have hs : IsPolyTime (encodeStep d) := by
    have hid : IsPolyTime (fun x : Word => x) := by
      have h (w : Word) : scan (fun (_ : Unit) b => ((), [b])) (fun _ => []) () w = w := by
        induction w with
        | nil => rfl
        | cons b w ih => simp [scan, ih]
      exact (funext h) ▸ polyScan _ _ _
    exact polyIte (hq.comp polyIsEmpty) hid (polyPack ((hq.comp polyAfterFrame).comp wrap)
      (polyAppend polyAfterFrame ((hq.comp polyFirstFrame).comp (poly_emitPair d))))
  have hi : IsPolyTime (fun p => framedQueue p []) :=
    polyPack wrap (polyConst [])
  exact (hi.comp (hs.iterate 75 (fun s => by
    simp only [length_bitEncode_bits]
    have := step_size d s
    omega))).comp polyAfterFrame

private theorem writePairs_spec (d : Bool) (es : List Edge) (h : ∀ e ∈ es, 0 < e.2) :
    writePairs d (bitEncode es) = bitEncode (es.flatMap (pairOutput d)) := by
  have first (p : Word) : firstFrame (delimit p) = p := by
    simpa using firstFrame_delimit p []
  have run (l : List Edge) (hl : ∀ e ∈ l, 0 < e.2) (out : Word) (n : ℕ) (hn : l.length ≤ n) :
      (encodeStep d)^[n] (framedQueue (bitEncode l) out) =
        framedQueue [] (out ++ bitEncode (l.flatMap (pairOutput d))) := by
    induction l generalizing n out with
    | nil =>
      have hf : encodeStep d (framedQueue [] out) = framedQueue [] out := by
        simp [encodeStep, pending, framedQueue, first]
      simpa [bitEncode_eq_flatMap] using Function.iterate_fixed hf n
    | cons e l ih =>
      obtain _ | n := n
      · simp at hn
      rw [Function.iterate_succ_apply]
      have hstep : encodeStep d (framedQueue (bitEncode (e :: l)) out) =
          framedQueue (bitEncode l) (out ++ bitEncode (pairOutput d e)) := by
        simp [encodeStep, pending, framedQueue, first, bitEncode_cons, List.isEmpty_iff,
          Cslib.Complexity.Karp.SSVerify.delimit_ne_nil, emitPair_spec d e (hl _ (by simp))]
      rw [hstep, ih (fun e he => hl e (List.mem_cons_of_mem _ he)) _ n (by simpa using hn)]
      simp [bitEncode_eq_flatMap, List.flatMap_append, List.append_assoc]
  have hlen (l : List Edge) : l.length ≤ (bitEncode l).length := by
    induction l with
    | nil => simp
    | cons e l ih =>
      simp only [List.length_cons, bitEncode_cons, List.length_append, length_delimit]
      omega
  unfold writePairs
  dsimp only
  rw [run es h _ _ (by
    simp only [length_bitEncode_bits, framedQueue, List.length_append, List.length_nil,
      length_delimit]
    have := hlen es
    omega)]
  simp [framedQueue]

private theorem pairOutputs_extraRow (n : ℕ) (bs : Word) :
    (edgesOfBits (n + 1) (List.replicate n true ++ bs)).flatMap (pairOutput false) =
        (List.range n).reverse.map spoke ++ (edgesOfBits n bs).map wire ∧
      (edgesOfBits (n + 1) (List.replicate n true ++ bs)).flatMap (pairOutput true) =
        (edgesOfBits n bs).map request := by
  rw [edges_with_extra_row]
  simp only [List.flatMap_append, List.flatMap_map]
  simp [pairOutput, core, leaf, spoke, wire, request, List.map_eq_flatMap]

private def graphInput (x : Word) : Word :=
  let y := cliqueToDensest (extraRow x)
  let order := firstFrame y
  let edges := firstFrame (afterFrame y)
  let budget := firstFrame (afterFrame (afterFrame y))
  if decide (decodeNat budget < decodeNat order) then
    delimit (false :: order) ++ (delimit (writePairs false edges) ++
      (delimit (writePairs true edges) ++ (delimit (writeWeights x) ++ true :: budget)))
  else []

private theorem poly_graphInput : IsPolyTime graphInput := by
  have hy := poly_extraRow.comp isPolyTime_cliqueToDensest
  have ho := hy.comp polyFirstFrame
  have he := (hy.comp polyAfterFrame).comp polyFirstFrame
  have hk := ((hy.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have hw := polyPack poly_writeWeights (polyAppend (polyConst [true]) hk)
  have hp := polyPack (he.comp (poly_writePairs true)) hw
  have hg := polyPack (he.comp (poly_writePairs false)) hp
  have hall := polyPack (polyAppend (polyConst [false]) ho) hg
  have hout := polyIte (polyNatLt hk ho) hall (polyConst [])
  unfold graphInput
  simpa only [Function.comp_def, List.singleton_append, decide_eq_true_eq] using hout

private theorem graphInput_correct (k n : ℕ) (bs : Word) :
    vertexCoverDec (encodeKG k n bs) = vertexKCutDec (graphInput (encodeKG k n bs)) := by
  apply Bool.eq_iff_iff.mpr
  rw [vertexCoverDec, kgDec_encodeKG_eq_true]
  have hreject : vertexKCutDec [] = false := rfl
  by_cases h : bs.length = (pairs n).length
  · have hd := (pairs_nodup n).sublist (edgeList_sublist n bs h)
    have he (e : Edge) (hem : e ∈ edgesOfBits n bs) : e.1 < e.2 ∧ e.2 < n :=
      mem_pairs.mp ((edgeList_sublist n bs h).subset hem)
    have ht : (List.replicate n true ++ bs).length = (pairs (n + 1)).length := by
      simp [h, length_pairs_succ, Nat.add_comm]
    have hp (e : Edge) (hem : e ∈ edgesOfBits (n + 1) (List.replicate n true ++ bs)) :
        0 < e.2 := by
      have hlt := (mem_pairs (i := e.1) (j := e.2)).mp ((edgeList_sublist _ _ ht).subset hem)
      omega
    let es := edgesOfBits n bs
    let shifted := edgesOfBits (n + 1) (List.replicate n true ++ bs)
    have henc : cliqueToDensest (extraRow (encodeKG k n bs)) =
        delimit (encodeNat (n + 1)) ++ (delimit (bitEncode shifted) ++
          (delimit (encodeNat k) ++ encodeNat (k.choose 2))) := by
      simp only [extraRow_spec, cliqueToDensest, decodeKG_encodeKG, ht, ite_true]
      rfl
    simp only [h, true_and, graphInput, henc, firstFrame_delimit, afterFrame_delimit,
      decode_encodeNat, decide_eq_true_eq]
    by_cases hk : k ≤ n
    · simp only [Nat.lt_succ_iff, hk, ite_true]
      rw [writePairs_spec false _ hp, writePairs_spec true _ hp, (pairOutputs_extraRow n bs).1,
        (pairOutputs_extraRow n bs).2, writeWeights_spec, ← Emit3.encodeNat_bit0 _ (by omega),
        ← Emit3.encodeNat_bit1]
      change _ ↔ vertexKCutDec (bitEncode (gadget k n es)) = true
      simp only [vertexKCutDec, bitDecode_bitEncode, decide_eq_true_eq]
      constructor
      · rintro ⟨s, rfl, hs⟩
        exact ⟨gadget_wellFormed hd he, feasible_of_cover he s le_rfl ((edgeList_cover h s).mp hs)⟩
      · rintro ⟨-, hf⟩
        obtain ⟨s, hs, hc⟩ := cover_of_feasible he hf
        obtain ⟨t, hst, -, ht⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hs
          (by simpa using hk)
        exact ⟨t, ht, (edgeList_cover h t).mpr fun e hem => by
          obtain ⟨u, hu, hu'⟩ := hc e hem
          exact ⟨u, hst hu, hu'⟩⟩
    · simp only [Nat.lt_succ_iff, hk, ite_false, hreject, Bool.false_eq_true, iff_false]
      rintro ⟨s, rfl, -⟩
      exact hk (by simpa using Finset.card_le_univ s)
  · have ht : (List.replicate n true ++ bs).length ≠ (pairs (n + 1)).length := by
      simp only [List.length_append, List.length_replicate, length_pairs_succ]
      omega
    have hempty : cliqueToDensest (extraRow (encodeKG k n bs)) = [] := by
      simp only [extraRow_spec, cliqueToDensest, decodeKG_encodeKG, ht, ite_false]
    have hout : graphInput (encodeKG k n bs) = [] := by
      unfold graphInput
      rw [hempty]
      rfl
    simp [h, hout, hreject]

/-- **SAT reduces to VERTEX K-CUT.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MINIMUM VERTEX K-CUT, citing Garg,
Vazirani and Yannakakis (1994); NP-complete already for NODE MULTIWAY CUT with unit weights,
Johnson, Martin, Pandey, Paulusma, Smith and van Leeuwen (2026). -/
public theorem satDec_polyManyOneRed_vertexKCut :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec vertexKCutDec := by
  refine ⟨graphInput ∘ isToVc ∘ flipKG ∘ reduceClique,
    isPolyTime_reduceClique.comp (isPolyTime_flipKG.comp
      (isPolyTime_isToVc.comp poly_graphInput)), fun x => ?_⟩
  simp only [Function.comp_apply, satDec_eq_cliqueDec_reduceClique, cliqueDec_eq_indSetDec_flipKG,
    indSetDec_eq_vertexCoverDec_isToVc]
  generalize flipKG (reduceClique x) = y
  unfold isToVc
  split
  · split
    · exact graphInput_correct _ _ _
    · exact graphInput_correct 1 0 []
  · exact graphInput_correct 1 0 []

end MetaMathlibExt.Complexity.NPComplete.VertexKCut
