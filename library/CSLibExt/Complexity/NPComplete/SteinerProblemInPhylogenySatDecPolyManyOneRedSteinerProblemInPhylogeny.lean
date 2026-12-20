/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SteinerProblemInPhylogenyDefs

import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to the Steiner problem in phylogeny

* `satDec_polyManyOneRed_steinerProblemInPhylogeny`
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SteinerProblemInPhylogeny

section Helpers

open SimpleGraph

variable {n : ℕ}

private def indicator (s : Finset (Fin n)) : Fin n → Bool := fun i => decide (i ∈ s)

private def coordinates (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i = true

@[simp]
private theorem mem_coordinates (x : Fin n → Bool) (i : Fin n) :
    i ∈ coordinates x ↔ x i = true := by simp [coordinates]

@[simp]
private theorem coordinates_indicator (s : Finset (Fin n)) :
    coordinates (indicator s) = s := by
  ext i
  simp [indicator]

private theorem indicator_injective : Function.Injective (indicator (n := n)) := by
  intro s t h
  simpa using congrArg coordinates h

private def terminals (E : Finset (Finset (Fin n))) : Finset (Fin n → Bool) :=
  insert (indicator ∅) (E.image indicator)

private theorem card_terminals (E : Finset (Finset (Fin n)))
    (hE : ∀ e ∈ E, e.card = 2) : (terminals E).card = E.card + 1 := by
  rw [terminals, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ indicator_injective]
  intro h
  obtain ⟨e, he, heq⟩ := Finset.mem_image.mp h
  have := hE _ he
  simp [indicator_injective heq] at this

private theorem adj_indicator_insert (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) :
    (hypercubeGraph n).Adj (indicator s) (indicator (insert i s)) := by
  rw [hypercubeGraph_adj]
  refine ⟨i, by simp [indicator, hi], ?_⟩
  intro j hj
  by_contra h
  exact hj (by simp [indicator, h])

private theorem tree_edge_count (T : (hypercubeGraph n).Subgraph) (hT : T.coe.IsTree) :
    T.edgeSet.ncard + 1 = T.verts.ncard := by
  rw [← Subgraph.image_coe_edgeSet_coe, Set.ncard_image_of_injective]
  · exact hT.ncard_edgeSet_add_one
  · exact Sym2.map.injective Subtype.val_injective

private theorem cover_to_tree (E : Finset (Finset (Fin n)))
    (hE : ∀ e ∈ E, e.card = 2) (C : Finset (Fin n))
    (hC : ∀ e ∈ E, ∃ i ∈ e, i ∈ C) :
    ∃ T : (hypercubeGraph n).Subgraph, T.coe.IsTree ∧
      (↑(terminals E) : Set (Fin n → Bool)) ⊆ T.verts ∧ T.edgeSet.ncard ≤ E.card + C.card := by
  classical
  let S := terminals E ∪ C.image (fun i => indicator {i})
  let H := (hypercubeGraph n).induce (S : Set (Fin n → Bool))
  have hroot : indicator ∅ ∈ S := by simp [S, terminals]
  let r : (S : Set (Fin n → Bool)) := ⟨_, hroot⟩
  have reach (i : Fin n) (hi : i ∈ C) :
      H.Reachable r ⟨indicator {i}, Finset.mem_union_right _
        (Finset.mem_image_of_mem _ hi)⟩ := by
    apply SimpleGraph.Adj.reachable
    exact adj_indicator_insert ∅ i (by simp)
  have hcon : H.Connected := by
    have : Nonempty (S : Set (Fin n → Bool)) := ⟨r⟩
    suffices hr : ∀ x, H.Reachable r x from
      ⟨fun x y => (hr x).symm.trans (hr y)⟩
    rintro ⟨x, hx⟩
    change x ∈ S at hx
    simp only [S, terminals, Finset.mem_union, Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with (rfl | ⟨e, he, rfl⟩) | ⟨i, hi, rfl⟩
    · exact SimpleGraph.Reachable.refl _
    · obtain ⟨i, hie, hi⟩ := hC e he
      obtain ⟨j, l, hj, heq⟩ := Finset.card_eq_two.mp (hE e he)
      have hsplit : ∃ k, k ≠ i ∧ e = insert k {i} := by
        rw [heq] at hie
        simp only [Finset.mem_insert, Finset.mem_singleton] at hie
        rcases hie with rfl | rfl
        · exact ⟨_, hj.symm, heq.trans (Finset.pair_comm _ _)⟩
        · exact ⟨_, hj, heq⟩
      obtain ⟨k, hk, rfl⟩ := hsplit
      exact (reach i hi).trans (SimpleGraph.Adj.reachable
        (show H.Adj _ _ from adj_indicator_insert _ _ (by simpa using hk)))
    · exact reach i hi
  obtain ⟨U, hU, htree⟩ := hcon.exists_isTree_le
  let T : (hypercubeGraph n).Subgraph :=
    { verts := S
      Adj := fun x y => ∃ (hx : x ∈ S) (hy : y ∈ S), U.Adj ⟨x, hx⟩ ⟨y, hy⟩
      adj_sub := fun ⟨_, _, h⟩ => hU h
      edge_vert := fun ⟨hx, _, _⟩ => hx
      symm := ⟨fun _ _ ⟨hx, hy, h⟩ => ⟨hy, hx, h.symm⟩⟩ }
  have htree' : T.coe.IsTree := by
    have heq : T.coe = U := by
      apply SimpleGraph.ext
      funext x y
      apply propext
      change (∃ (hx : x.val ∈ S) (hy : y.val ∈ S), U.Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩) ↔
        U.Adj x y
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨x.2, y.2, h⟩⟩
    rwa [heq]
  refine ⟨T, htree', fun _ hx => Finset.mem_union_left _ hx, ?_⟩
  have hcount := tree_edge_count T htree'
  change T.edgeSet.ncard + 1 = (S : Set (Fin n → Bool)).ncard at hcount
  rw [Set.ncard_coe_finset] at hcount
  have hS := Finset.card_union_le (terminals E) (C.image fun i => indicator {i})
  have hI := Finset.card_image_le (s := C) (f := fun i => indicator {i})
  rw [card_terminals E hE] at hS
  change S.card ≤ _ at hS
  omega

private theorem tree_to_cover (E : Finset (Finset (Fin n)))
    (hE : ∀ e ∈ E, e.card = 2) (T : (hypercubeGraph n).Subgraph)
    (hT : T.coe.IsTree) (hmem : (↑(terminals E) : Set (Fin n → Bool)) ⊆ T.verts) :
    ∃ C : Finset (Fin n), C.card + E.card ≤ T.edgeSet.ncard ∧ ∀ e ∈ E, ∃ i ∈ e, i ∈ C := by
  classical
  let r : T.verts := ⟨indicator ∅, hmem (by simp [terminals])⟩
  let p (v : T.verts) :=
    if h : v = r then r else (exists_parent hT.connected h).choose
  have hp (v : T.verts) (hv : v ≠ r) :
      T.coe.Adj v (p v) ∧ T.coe.dist r (p v) + 1 = T.coe.dist r v := by
    simpa [p, hv] using (exists_parent hT.connected hv).choose_spec
  let V := (Set.toFinite T.verts).toFinset
  let D := V \ terminals E
  have hD (v : T.verts) (hv : v.val ∈ D) : v ≠ r := by
    intro h
    exact (Finset.mem_sdiff.mp hv).2 (by simp [h, r, terminals])
  have chooseCoord (v : {x // x ∈ D}) : ∃ i : Fin n,
      (∀ j, coordinates v.val = {j} → j = i) ∧
      ((coordinates v.val).card ≠ 1 →
        ∀ j, v.val j ≠ (p ⟨v.val, by simpa [V] using (Finset.mem_sdiff.mp v.2).1⟩).val j →
          j = i) := by
    let x : T.verts := ⟨v.val, by simpa [V] using (Finset.mem_sdiff.mp v.2).1⟩
    have hx := hD x v.2
    by_cases hc : (coordinates v.val).card = 1
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
      exact ⟨i, fun j hj => by simpa [hi] using hj.symm, fun h => (h hc).elim⟩
    · obtain ⟨i, _, hu⟩ := by
        have h := (hypercubeGraph_adj _ _ _).mp (T.coe_adj_sub _ _ (hp x hx).1)
        exact h
      exact ⟨i, fun j hj => (hc (by simp [hj])).elim, fun _ => hu⟩
  choose f hf using chooseCoord
  let C := D.attach.image f
  have hfmem (x : {x // x ∈ D}) : f x ∈ C :=
    Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
  have singles (v : T.verts) (i : Fin n) (hi : coordinates v.val = {i}) : i ∈ C := by
    have hd : v.val ∈ D := by
      refine Finset.mem_sdiff.mpr ⟨by simp [V], ?_⟩
      simp only [terminals, Finset.mem_insert, Finset.mem_image]
      rintro (heq | ⟨e, he, heq⟩)
      · have := congrArg coordinates heq
        simp_all
      · have hec := hE e he
        have he' : e = {i} := by simpa [hi] using congrArg coordinates heq
        simp [he'] at hec
    rw [(hf ⟨v.val, hd⟩).1 i hi]
    exact hfmem _
  -- A terminal reached by turning on a coordinate has a singleton predecessor.
  -- Each other vertex can pay for the coordinate it gains on its parent edge.
  have oneNew (v : T.verts) (hr : v ≠ r) (i j : Fin n) (hij : i ≠ j)
      (hi : v.val i = true) (hj : v.val j = true) (hpj : (p v).val j ≠ true) :
      i ∈ C ∨ j ∈ C := by
    have hparent := hp v hr
    obtain ⟨k, _, hu⟩ := (hypercubeGraph_adj _ _ _).mp (T.coe_adj_sub _ _ hparent.1)
    have hjk := hu j (by simp [hj, hpj])
    by_cases hd : v.val ∈ D
    · by_cases hc : (coordinates v.val).card = 1
      · obtain ⟨l, hl⟩ := Finset.card_eq_one.mp hc
        have hil : i = l := by simpa [hl] using (mem_coordinates _ _).2 hi
        have hjl : j = l := by simpa [hl] using (mem_coordinates _ _).2 hj
        exact (hij (hil.trans hjl.symm)).elim
      · right
        rw [(hf ⟨v.val, hd⟩).2 hc j (by simp [hj, hpj])]
        exact hfmem _
    · have ht : v.val ∈ terminals E := by simpa [D, V, v.2] using hd
      simp only [terminals, Finset.mem_insert, Finset.mem_image] at ht
      rcases ht with heq | ⟨e, he, heq⟩
      · simp [heq, indicator] at hj
      · have hcv : coordinates v.val = {i, j} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · exact Finset.insert_subset_iff.mpr
              ⟨(mem_coordinates _ _).2 hi, Finset.singleton_subset_iff.mpr
                ((mem_coordinates _ _).2 hj)⟩
          · simp [← heq, hE e he, hij]
        have hcp : coordinates (p v).val = {i} := by
          ext l
          by_cases hl : l = j
          · subst l
            simp [hpj, hij.symm]
          · have hlk : l ≠ k := fun h => hl (h.trans hjk.symm)
            have heq' : (p v).val l = v.val l := by
              by_contra hn
              exact hlk (hu l (Ne.symm hn))
            rw [mem_coordinates, heq', ← mem_coordinates, hcv]
            simp [hl]
        exact Or.inl (singles (p v) i hcp)
  have invariant (d : ℕ) (v : T.verts) (hv : T.coe.dist r v = d) :
      ∀ i j, v.val i = true → v.val j = true → i ≠ j → i ∈ C ∨ j ∈ C := by
    induction d using Nat.strong_induction_on generalizing v with
    | ind d ih =>
      intro i j hi hj hij
      by_cases hr : v = r
      · simp [hr, r, indicator] at hi
      by_cases hpi : (p v).val i = true
      · by_cases hpj : (p v).val j = true
        · have hparent := (hp v hr).2
          exact ih _ (by omega) _ rfl i j hpi hpj hij
        · exact oneNew v hr i j hij hi hj hpj
      · exact (oneNew v hr j i hij.symm hj hi hpi).symm
  have hc : C.card ≤ D.card := by
    simpa [C] using (Finset.card_image_le (s := D.attach) (f := f))
  have hDcount := Finset.card_sdiff_add_card_eq_card (s := terminals E) (t := V)
    (fun x hx => by simpa [V] using hmem hx)
  change D.card + (terminals E).card = V.card at hDcount
  rw [card_terminals E hE] at hDcount
  have hV : V.card = T.verts.ncard := by simp [V, ← Set.ncard_coe_finset]
  have hcount := tree_edge_count T hT
  refine ⟨C, by omega, ?_⟩
  intro e he
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (hE e he)
  let v : T.verts :=
    ⟨indicator {i, j}, hmem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ he))⟩
  rcases invariant _ v rfl i j (by simp [v, indicator]) (by simp [v, indicator]) hij with hi | hj
  · exact ⟨i, by simp, hi⟩
  · exact ⟨j, by simp, hj⟩

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory

private abbrev Bits := List Bool

private theorem encode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

private theorem encode_lists (l : List Bits) :
    bitEncode l = (l.map (delimit ∘ bitEncode)).flatten := by
  change ((l.map bitEncode).map delimit).flatten = _
  rw [List.map_map]

private theorem poly_flatMap (f : Bool → Bits) : IsPolyTime (List.flatMap f) := by
  let step (_ : Unit) (b : Bool) := ((), f b)
  have h (s : Bits) : scan step (fun _ => []) () s = s.flatMap f := by
    induction s with
    | nil => rfl
    | cons b s ih => simp [scan, step, ih]
  exact (funext h) ▸ polyScan step (fun _ => []) ()

private theorem poly_const (c : Bits) : IsPolyTime (fun _ : Bits => c) := by
  let step (_ : Unit) (_ : Bool) := ((), ([] : Bits))
  have h (s : Bits) : scan step (fun _ => c) () s = c := by
    induction s with
    | nil => rfl
    | cons b s ih => simpa [scan, step] using ih
  exact (funext h) ▸ polyScan step (fun _ => c) ()

private abbrev poly_id : IsPolyTime (id : Bits → Bits) := by
  have h : List.flatMap (fun b : Bool => [b]) = id := funext List.flatMap_singleton'
  exact h ▸ poly_flatMap (fun b => [b])

private theorem poly_encode_bits : IsPolyTime (bitEncode (α := Bits)) := by
  have h (x : Bits) : bitEncode x = x.flatMap (fun b => [true, b, false]) := by
    induction x with
    | nil => rfl
    | cons b x ih =>
      change [true, b, false] ++ bitEncode x = [true, b, false] ++ x.flatMap _
      rw [ih]
  exact (funext h).symm ▸ poly_flatMap (fun b => [true, b, false])

-- A polynomial bound on every intermediate encoding is sufficient for the standard
-- TM2 iteration machine. Here the output grows by up to one sequence per round.
private theorem poly_iterate {α : Type} [BitstringEncoding α] {f : α → α}
    (hf : IsPolyTime f) (L : Polynomial ℕ)
    (hL : ∀ x i, i ≤ (bitEncode x).length + 1 →
      (bitEncode (f^[i] x)).length ≤ L.eval (bitEncode x).length) :
    IsPolyTime (fun x => f^[(bitEncode x).length + 1] x) := by
  obtain ⟨h⟩ := hf
  let P := Polynomial.C 4 * Polynomial.X + Polynomial.C 2 + (Polynomial.X + 1) *
    (h.time.comp L + Polynomial.C 4 * L + Polynomial.C 3)
  refine ⟨{ tm := TM2Iteration.iterTM h.tm (TM2Composition.glue h h)
            inputAlphabet := h.inputAlphabet
            outputAlphabet := h.outputAlphabet
            time := P
            outputsFun := fun x => Classical.choice ?_ }⟩
  open Function Turing TM2Iteration TM2Composition in
  have run (x : α) : ∃ s ≤ P.eval (bitEncode x).length,
      (flip bind (iterTM h.tm (glue h h)).step)^[s]
        (some (initList (iterTM h.tm (glue h h)) (inp h x))) =
        some (haltList (iterTM h.tm (glue h h))
          (out h (f^[(bitEncode x).length + 1] x))) := by
    let N := (bitEncode x).length
    let φ := glue h h
    have hN : (inp h x).length = N := by simp [inp, N, bitEncode]
    have P₁ := cnt_loop φ (inp h x) h.tm.initialState none (initList h.tm (inp h x)).stk [] []
      (initList_stk_self _)
    rw [update_initList_stk] at P₁
    have P₂ := rst_loop φ ((inp h x).reverse ++ []) h.tm.initialState none (fun _ => [])
      ((inp h x).reverse ++ [])
    have ht : ((inp h x).reverse ++ []).reverse ++ (fun _ => ([] : List (X h.tm))) h.tm.k₀ =
        inp h x := by simp
    rw [ht, update_nil_eq_initList] at P₂
    obtain ⟨s, hs, P₃⟩ := run_loop h (L.eval N) N x ((inp h x).reverse ++ [])
      (by simp [hN]) (hL x)
    refine ⟨s + (2 * ((inp h x).reverse ++ []).length + 1) + (2 * (inp h x).length + 1), ?_, ?_⟩
    · simp only [List.append_nil, List.length_reverse, hN, P, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_comp]
      change s ≤ (N + 1) * (h.time.eval (L.eval N) + 4 * L.eval N + 3) at hs
      dsimp only [N] at hs
      omega
    · rw [initList_iterTM, haltList_iterTM]
      change (flip bind (TM2.step (prog h.tm φ)))^[_] _ = _
      erw [iterate_add_apply (flip bind (TM2.step (prog h.tm φ))),
        iterate_add_apply (flip bind (TM2.step (prog h.tm φ)))]
      erw [P₁, P₂]
      exact P₃
  obtain ⟨s, hs, hr⟩ := run x
  exact ⟨⟨⟨s, hr⟩, hs⟩⟩

-- The last column is saved so that each new row can start there. The current row
-- has extra zero padding, which the zip truncates to the column's width.
private abbrev State := Bits × Bits × Bits × Bits × Bits

private def withZero (x : Bits) : Bits := x.tail ++ [false]

private def trueBits : Bits → Bits := List.filter id

private def step : State → State
  | s@⟨last, row, col, bits, acc⟩ =>
    if bits.isEmpty then s
    else
      let mask := List.zipWith xor row col
      if (trueBits mask).isEmpty then (last, false :: row, last, bits, acc)
      else
        (last, row, withZero col, bits.tail,
          if bits.headD false then delimit (bitEncode mask) ++ acc else acc)

private def unframe : Bits → Bits := unframeBits ∘ field true false

private def rest : Bits → Bits := field false true

private theorem poly_unframe : IsPolyTime unframe :=
  (polyField true false).comp (polyBlocks _ _ _)

private theorem unframe_pair (a : Bits) {β : Type} [BitstringEncoding β] (b : β) :
    unframe (bitEncode (a, b)) = a := by
  simp [unframe, encode_pair, field_delimit, unframeBits_encode]

private theorem rest_pair (a : Bits) {β : Type} [BitstringEncoding β] (b : β) :
    rest (bitEncode (a, b)) = bitEncode b := by
  simp [rest, encode_pair, field_delimit]

private theorem poly_pack_bits {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => delimit (bitEncode (a s)) ++ b s) :=
  polyPack (ha.comp poly_encode_bits) hb

private theorem poly_trueBits : IsPolyTime trueBits := by
  have h (s : Bits) : trueBits s = s.flatMap (fun b => if b then [true] else []) := by
    induction s with
    | nil => rfl
    | cons b s ih => cases b <;> simp [trueBits] at ih ⊢ <;> simp [ih]
  exact (funext h).symm ▸ poly_flatMap _

private theorem poly_step : IsPolyTime step := by
  let a := unframe
  let b := unframe ∘ rest
  let c := unframe ∘ rest ∘ rest
  let d := unframe ∘ rest ∘ rest ∘ rest
  let e := unframeBits ∘ rest ∘ rest ∘ rest ∘ rest
  let mask (x : Bits) := List.zipWith xor (b x) (c x)
  have hr : IsPolyTime rest := polyField false true
  have ha : IsPolyTime a := poly_unframe
  have hb : IsPolyTime b := hr.comp ha
  have hc : IsPolyTime c := hr.comp hb
  have hd : IsPolyTime d := hr.comp hc
  have he : IsPolyTime e :=
    hr.comp (hr.comp (hr.comp (hr.comp (polyBlocks [] (fun b => [b]) (fun _ => [])))))
  have hm : IsPolyTime mask :=
    (polyPair hb hc).comp Cslib.Complexity.PolynomialEncoding.ZipXor.isPolyTime_zipWith_xor
  have haz := polyAppend (poly_const [false]) hb
  have hcz : IsPolyTime (withZero ∘ c) := polyAppend (hc.comp polyTail) (poly_const [false])
  have hacc := polyIte (polyHead hd) (polyPack (hm.comp poly_encode_bits) he) he
  have hreset := poly_pack_bits ha
    (poly_pack_bits haz (poly_pack_bits ha (poly_pack_bits hd (he.comp poly_encode_bits))))
  have hadvance := poly_pack_bits ha (poly_pack_bits hb (poly_pack_bits hcz
    (poly_pack_bits (hd.comp polyTail) (hacc.comp poly_encode_bits))))
  have h := polyIte (hd.comp polyIsEmpty) poly_id
    (polyIte (hm.comp (poly_trueBits.comp polyIsEmpty)) hreset hadvance)
  apply polyEncoded h
  rintro ⟨u, v, w, x, y⟩
  dsimp only [Function.comp_apply, a, b, c, d, e, mask] at *
  simp only [rest_pair, unframe_pair, unframeBits_encode, id_eq]
  dsimp only [step, Function.comp_apply]
  split_ifs <;> simp_all only [encode_pair, List.cons_append, List.nil_append]

private theorem length_state (a b c d e : Bits) :
    (bitEncode ((a, b, c, d, e) : State)).length =
      6 * (a.length + b.length + c.length + d.length) + 3 * e.length + 4 := by
  simp only [encode_pair, List.length_append, length_delimit, length_bitEncode_bits]
  omega

private def width (s : State) : ℕ :=
  max 1 (max s.1.length s.2.2.1.length)

private theorem step_width (s : State) : width (step s) ≤ width s := by
  obtain ⟨a, b, c, d, e⟩ := s
  simp only [step]
  split_ifs <;> simp [width, withZero] <;> omega

private theorem step_growth (s : State) :
    (bitEncode (step s)).length ≤ (bitEncode s).length + 30 * (width s + 1) := by
  obtain ⟨a, b, c, d, e⟩ := s
  have hm : (List.zipWith xor b c).length ≤ c.length := by simp
  simp only [step]
  split_ifs <;> simp only [length_state, withZero, width, List.length_cons, List.length_append,
    List.length_nil, List.length_tail, length_delimit, length_bitEncode_bits] <;> omega

private def runPairs (s : State) : State := step^[(bitEncode s).length + 1] s

private theorem poly_runPairs : IsPolyTime runPairs := by
  apply poly_iterate poly_step (Polynomial.C 61 * (Polynomial.X + 1) ^ 2)
  intro s i hi
  have hw : width s ≤ (bitEncode s).length + 1 := by
    obtain ⟨a, b, c, d, e⟩ := s
    simp only [width, length_state]
    omega
  have inv (j : ℕ) : width (step^[j] s) ≤ width s ∧
      (bitEncode (step^[j] s)).length ≤ (bitEncode s).length + j * (30 * (width s + 1)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', Nat.succ_mul]
      have hw' := step_width (step^[j] s)
      have hg := step_growth (step^[j] s)
      exact ⟨hw'.trans ih.1, by omega⟩
  have hlen := (inv i).2
  have hm := Nat.mul_le_mul hi (show 30 * (width s + 1) ≤
      30 * ((bitEncode s).length + 2) by omega)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  nlinarith [sq_nonneg (bitEncode s).length]

private def zeros (x : Bits) : Bits := x.map fun _ => false

private def firstMask (x : Bits) : Bits := if x.isEmpty then [] else true :: zeros x.tail

private def lastMask (x : Bits) : Bits := if x.isEmpty then [] else zeros x.tail ++ [true]

private def segmentStep (target : Fin 3) (q : Fin 3) (b : Bool) : Fin 3 × Bits :=
  if q = 2 then (2, if q = target then [b] else [])
  else if b then (q, if q = target then [true] else []) else (q + 1, [])

private def segment (target : Fin 3) : Bits → Bits := scan (segmentStep target) (fun _ => []) 0

private theorem scan_unary (target q : Fin 3) (hq : q ≠ 2) (k : ℕ) (r : Bits) :
    scan (segmentStep target) (fun _ => []) q (List.replicate k true ++ false :: r) =
      (if q = target then List.replicate k true else []) ++
        scan (segmentStep target) (fun _ => []) (q + 1) r := by
  induction k with
  | zero => simp [scan, segmentStep, hq]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, scan, segmentStep]
    simp only [hq, ite_false, ite_true]
    rw [ih]
    split_ifs <;> simp

private theorem scan_suffix (target : Fin 3) (x : Bits) :
    scan (segmentStep target) (fun _ => []) 2 x = if target = 2 then x else [] := by
  induction x with
  | nil => simp [scan]
  | cons b x ih =>
    by_cases h : target = 2
    · subst target
      simpa [scan, segmentStep] using congrArg (b :: ·) ih
    · simp [scan, segmentStep, h, Ne.symm h, ih]

private theorem segments_encodeKG (k n : ℕ) (b : Bits) :
    segment 0 (encodeKG k n b) = List.replicate k true ∧
      segment 1 (encodeKG k n b) = List.replicate n true ∧
      segment 2 (encodeKG k n b) = b := by
  simp [segment, encodeKG, scan_unary, scan_suffix, show (0 : Fin 3) + 1 = 1 by decide,
    show (1 : Fin 3) + 1 = 2 by decide]

private def initial (x : Bits) : State :=
  let w := segment 1 x
  (lastMask w, firstMask w, lastMask w, segment 2 x, delimit (bitEncode (zeros w)))

private theorem poly_initial : IsPolyTime initial := by
  have hseg (q : Fin 3) : IsPolyTime (segment q) := polyScan _ _ _
  have hz : IsPolyTime zeros := by
    have hz' (x : Bits) : x.flatMap (fun _ => [false]) = zeros x := by
      induction x with
      | nil => rfl
      | cons b x ih =>
        change false :: x.flatMap _ = false :: zeros x
        rw [ih]
    exact (funext hz') ▸ poly_flatMap (fun _ => [false])
  have ht := (hseg 1).comp (polyTail.comp hz)
  have hl : IsPolyTime (lastMask ∘ segment 1) :=
    polyIte ((hseg 1).comp polyIsEmpty) (poly_const []) (polyAppend ht (poly_const [true]))
  have hf : IsPolyTime (firstMask ∘ segment 1) :=
    polyIte ((hseg 1).comp polyIsEmpty) (poly_const []) (polyAppend (poly_const [true]) ht)
  have hacc := (hseg 1).comp (hz.comp (poly_encode_bits.comp (polyDelimit.comp poly_encode_bits)))
  have h := poly_pack_bits hl (poly_pack_bits hf (poly_pack_bits hl (poly_pack_bits (hseg 2) hacc)))
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  apply polyEncoded (hu.comp h)
  intro x
  simp [initial, encode_pair, unframeBits_encode]

private def finalSpecies (s : State) : Bits := s.2.2.2.2

private theorem poly_finalSpecies : IsPolyTime finalSpecies := by
  have hr : IsPolyTime rest := polyField false true
  apply polyEncoded (hr.comp (hr.comp (hr.comp hr)))
  rintro ⟨a, b, c, d, e⟩
  simp [Function.comp_apply, rest_pair, finalSpecies]

open Cslib.Complexity in
private theorem poly_binary_length :
    IsPolyTime (fun x : Bits => Computability.encodeNat x.length) := by
  let c := PolynomialEncoding.UnaryNat.component false
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A
    (x.map fun _ => EmitSS.U)
  obtain ⟨v, U, hr, ho, _⟩ := PolynomialEncoding.UnaryNat.run_raw x.length [] false S
    (by simp [S, TM2Program.cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨v, U, by simpa [c, S, Cslib.Complexity.PolynomialEncoding.UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

private def render (x : Bits) : Bits :=
  delimit (Computability.encodeNat (segment 1 x).length) ++
    delimit (finalSpecies (runPairs (initial x))) ++
      Computability.encodeNat ((segment 0 x) ++ trueBits (segment 2 x)).length

private def reduction (x : Bits) : Bits :=
  if (segment 1 x).isEmpty then
    if (segment 0 x).isEmpty then render x else []
  else render x

private theorem poly_reduction : IsPolyTime reduction := by
  have hseg (q : Fin 3) : IsPolyTime (segment q) := polyScan _ _ _
  have hlen := (hseg 1).comp poly_binary_length
  have hspecies := (poly_initial.comp poly_runPairs).comp poly_finalSpecies
  have hbound := (polyAppend (hseg 0) ((hseg 2).comp poly_trueBits)).comp poly_binary_length
  have h : IsPolyTime render := by
    unfold render
    simpa only [Function.comp_apply, List.append_assoc] using
      (polyPack hlen (polyPack hspecies hbound))
  exact polyIte ((hseg 1).comp polyIsEmpty)
    (polyIte ((hseg 0).comp polyIsEmpty) h (poly_const [])) h

private def rowMask (n i : ℕ) : Bits :=
  List.replicate i false ++ true :: List.replicate (n - 1) false

private def colMask (n j : ℕ) : Bits :=
  List.replicate j false ++ true :: List.replicate (n - (j + 1)) false

private theorem withZero_colMask (n j : ℕ) (h : j + 1 < n) :
    withZero (colMask n (j + 1)) = colMask n j := by
  rw [withZero, colMask, List.replicate_succ]
  simp only [List.cons_append, List.tail_cons, List.append_assoc, List.cons_append]
  rw [← List.replicate_succ', colMask]
  congr 3
  omega

private theorem mask_getD (i m t : ℕ) :
    (List.replicate i false ++ true :: List.replicate m false).getD t false = decide (t = i) := by
  induction i generalizing t with
  | zero =>
    cases t
    · rfl
    · simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl
  | succ i ih =>
    cases t with
    | zero => simp [List.replicate_succ]
    | succ t =>
      simpa only [List.replicate_succ, List.cons_append, List.getD_cons_succ, Nat.succ.injEq]
        using ih t

private def edgeSpecies (n : ℕ) (e : ℕ × ℕ) : Bits :=
  List.ofFn fun i : Fin n => decide (i.val = e.1 ∨ i.val = e.2)

private def xorSpecies (n i j : ℕ) : Bits :=
  List.ofFn fun z : Fin n => xor (decide (z.val = i)) (decide (z.val = j))

private theorem zip_masks {i j : ℕ} (hj : j < n) :
    List.zipWith xor (rowMask n i) (colMask n j) = xorSpecies n i j := by
  have hrow : n ≤ (rowMask n i).length := by simp [rowMask]; omega
  have hcol : (colMask n j).length = n := by simp [colMask]; omega
  apply List.ext_getElem
  · simp [hcol, min_eq_right hrow, xorSpecies]
  · intro k hk hk'
    simp only [List.getElem_zipWith, xorSpecies, List.getElem_ofFn]
    have h₁ (hk : k < (rowMask n i).length) :
        (rowMask n i)[k] = decide (k = i) := by
      have h := mask_getD i (n - 1) k
      change (rowMask n i).getD k false = _ at h
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] at h
    have h₂ (hk : k < (colMask n j).length) :
        (colMask n j)[k] = decide (k = j) := by
      have h := mask_getD j (n - (j + 1)) k
      change (colMask n j).getD k false = _ at h
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] at h
    rw [h₁, h₂]

private theorem xorSpecies_eq_edgeSpecies {i j : ℕ} (h : i ≠ j) :
    xorSpecies n i j = edgeSpecies n (i, j) := by
  unfold xorSpecies edgeSpecies
  congr 1
  funext z
  by_cases hi : z.val = i <;> by_cases hj : z.val = j <;> simp_all

private theorem trueBits_self (n i : ℕ) : trueBits (xorSpecies n i i) = [] := by
  rw [trueBits, List.filter_eq_nil_iff]
  intro b hb
  obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hb
  simp

private theorem trueBits_edge_nonempty {i j : ℕ} (hi : i < n) :
    (trueBits (edgeSpecies n (i, j))).isEmpty = false := by
  apply List.isEmpty_eq_false_iff.mpr
  intro hn
  have hm : true ∈ edgeSpecies n (i, j) := by
    exact List.mem_ofFn.mpr ⟨⟨i, hi⟩, by simp⟩
  have hmem : true ∈ trueBits (edgeSpecies n (i, j)) := List.mem_filter.mpr ⟨hm, rfl⟩
  simp [hn] at hmem

private def rowPairs (i j : ℕ) : List (ℕ × ℕ) :=
  ((List.range j).reverse.filter (i < ·)).map (i, ·)

private def laterRows (n i : ℕ) : List (ℕ × ℕ) :=
  (List.range' i (n - i)).flatMap fun k => rowPairs k n

private def remainingPairs (n i j : ℕ) : List (ℕ × ℕ) :=
  rowPairs i j ++ laterRows n (i + 1)

private theorem laterRows_cons {i : ℕ} (h : i < n) :
    laterRows n i = rowPairs i n ++ laterRows n (i + 1) := by
  unfold laterRows
  rw [show n - i = (n - (i + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons]

private theorem rowPairs_done (i : ℕ) : rowPairs i (i + 1) = [] := by
  have he : (List.range (i + 1)).reverse.filter (i < ·) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    have h := List.mem_range.mp (List.mem_reverse.mp ha)
    exact fun h' => (Nat.not_lt_of_ge (by omega)) (of_decide_eq_true h')
  rw [rowPairs, he, List.map_nil]

private theorem rowPairs_cons {i j : ℕ} (h : i < j) :
    rowPairs i (j + 1) = (i, j) :: rowPairs i j := by
  simp [rowPairs, List.range_succ (n := j), h]

private def selected {α : Type} (p : List α) (bs : Bits) : List α :=
  (p.zip bs).filterMap fun e => if e.2 then some e.1 else none

private theorem selected_cons {α : Type} (p : α) (ps : List α) (b : Bool) (bs : Bits) :
    selected (p :: ps) (b :: bs) = if b then p :: selected ps bs else selected ps bs := by
  cases b <;> simp [selected]

private def frames (n : ℕ) (ps : List (ℕ × ℕ)) : Bits :=
  bitEncode (ps.reverse.map (edgeSpecies n))

private theorem frames_cons (n : ℕ) (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) :
    frames n (p :: ps) = frames n ps ++ delimit (bitEncode (edgeSpecies n p)) := by
  simp [frames, encode_lists, List.map_append]

private theorem runPairs_spec (n rounds i j : ℕ) (bs acc : Bits)
    (hi : i < j) (hj : j ≤ n) (hlen : bs.length = (remainingPairs n i j).length)
    (hr : bs.length + (n - i) ≤ rounds) :
    finalSpecies (step^[rounds] (colMask n (n - 1), rowMask n i,
        colMask n (j - 1), bs, acc)) =
      frames n (selected (remainingPairs n i j) bs) ++ acc := by
  induction rounds generalizing i j bs acc with
  | zero => omega
  | succ rounds ih =>
    cases bs with
    | nil =>
      have hfix : step ((colMask n (n - 1), rowMask n i, colMask n (j - 1), [], acc) : State) =
          (colMask n (n - 1), rowMask n i, colMask n (j - 1), [], acc) := rfl
      rw [Function.iterate_fixed hfix]
      simp [frames, selected, finalSpecies, encode_lists]
    | cons b bs =>
      rw [Function.iterate_succ_apply]
      have hz := zip_masks (n := n) (i := i) (j := j - 1) (by omega)
      by_cases hrow : j = i + 1
      · subst j
        have heq : remainingPairs n i (i + 1) = laterRows n (i + 1) := by
          simp [remainingPairs, rowPairs_done]
        have hn : i + 1 < n := by
          by_contra h
          have he : n - (i + 1) = 0 := by omega
          simp [heq, laterRows, he] at hlen
        have hnext : remainingPairs n i (i + 1) = remainingPairs n (i + 1) n := by
          rw [heq, laterRows_cons hn, remainingPairs]
        rw [hnext]
        have hm : (trueBits (List.zipWith xor (rowMask n i) (colMask n i))).isEmpty = true := by
          rw [zip_masks (by omega : i < n), trueBits_self]
          rfl
        simp only [step, List.isEmpty_cons, Bool.false_eq_true, ite_false, Nat.add_sub_cancel,
          hm, ite_true]
        rw [show false :: rowMask n i = rowMask n (i + 1) by simp [rowMask, List.replicate_succ]]
        exact ih _ _ _ _ hn (le_rfl) (by simpa only [hnext] using hlen) (by omega)
      · have hcol : i < j - 1 := by omega
        have hnext : remainingPairs n i j = (i, j - 1) :: remainingPairs n i (j - 1) := by
          unfold remainingPairs
          conv_lhs => rw [show j = (j - 1) + 1 by omega, rowPairs_cons (by omega : i < j - 1)]
          simp
        have hz' := hz.trans (xorSpecies_eq_edgeSpecies (Nat.ne_of_lt hcol))
        have hc : withZero (colMask n (j - 1)) = colMask n (j - 1 - 1) := by
          nth_rw 1 [show j - 1 = (j - 1 - 1) + 1 by omega]
          exact withZero_colMask _ _ (by omega)
        simp only [step, List.isEmpty_cons, Bool.false_eq_true, ite_false, hz',
          trueBits_edge_nonempty (by omega : i < n), hc, List.tail_cons, List.headD_cons, hnext,
          selected_cons]
        have hlen' : bs.length = (remainingPairs n i (j - 1)).length := by
          simpa only [hnext, List.length_cons, Nat.add_right_cancel_iff] using hlen
        rw [ih _ _ _ _ hcol (by omega) hlen' (by simp only [List.length_cons] at hr; omega)]
        cases b <;> simp [frames_cons, List.append_assoc]

private theorem rendered_encode (k n : ℕ) (bs : Bits) (hlen : bs.length = (pairs n).length)
    (hk : k ≤ n) :
    reduction (encodeKG k n bs) =
      bitEncode ((n, (selected (pairs n) bs).reverse.map (edgeSpecies n) ++
        [List.replicate n false], k + (trueBits bs).length) :
          SteinerProblemInPhylogenyInstance) := by
  obtain ⟨h₀, h₁, h₂⟩ := segments_encodeKG k n bs
  have hfinal : finalSpecies (runPairs (initial (encodeKG k n bs))) =
      frames n (selected (pairs n) bs) ++ delimit (bitEncode (List.replicate n false)) := by
    cases n with
    | zero =>
      have : bs = [] := by simpa [pairs] using hlen
      subst bs
      have hinit : initial (encodeKG k 0 []) = ([], [], [], [], [false]) := by
        simp [initial, h₁, h₂, lastMask, firstMask, zeros]
        rfl
      rw [hinit]
      decide
    | succ n =>
      have hp : remainingPairs (n + 1) 0 (n + 1) = pairs (n + 1) := by
        rw [remainingPairs, ← laterRows_cons (by omega : 0 < n + 1), laterRows, Nat.sub_zero,
          ← List.range_eq_range', pairs]
        rfl
      have hinit : initial (encodeKG k (n + 1) bs) =
          (colMask (n + 1) n, rowMask (n + 1) 0, colMask (n + 1) n, bs,
            delimit (bitEncode (List.replicate (n + 1) false))) := by
        simp [initial, h₁, h₂, firstMask, lastMask, rowMask, colMask, zeros, List.replicate_succ]
      rw [hinit, runPairs, ← hp]
      apply runPairs_spec (i := 0) (j := n + 1) <;> try omega
      · rwa [hp]
      · simp only [length_state, colMask, List.length_append, List.length_replicate,
          List.length_cons]
        omega
  have hgood : reduction (encodeKG k n bs) = render (encodeKG k n bs) := by
    by_cases hn : n = 0
    · have : k = 0 := by omega
      rw [reduction, h₀, h₁, hn, this]
      rfl
    · simp [reduction, h₁, hn]
  rw [hgood]
  simp [render, h₀, h₁, h₂, hfinal, frames, encode_pair, encode_lists,
    MetaMathlibExt.BinaryNatEncoding.bitEncode_nat]

private theorem selected_sublist {α : Type} (ps : List α) (bs : Bits) :
    (selected ps bs).Sublist ps := by
  induction ps generalizing bs with
  | nil => simp [selected]
  | cons p ps ih =>
    cases bs with
    | nil => simp [selected]
    | cons b bs =>
      rw [selected_cons]
      cases b
      · exact (ih bs).cons _
      · exact (ih bs).cons_cons _

private theorem selected_length {α : Type} (ps : List α) (bs : Bits)
    (h : bs.length = ps.length) : (selected ps bs).length = (trueBits bs).length := by
  induction ps generalizing bs with
  | nil =>
    have : bs = [] := List.length_eq_zero_iff.mp h
    subst bs
    rfl
  | cons p ps ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      have h' := ih bs (by simpa only [List.length_cons, Nat.add_right_cancel_iff] using h)
      rw [selected_cons]
      cases b <;> simpa [trueBits] using h'

private theorem mem_selected_iff {α : Type} [BEq α] [LawfulBEq α] (ps : List α) (bs : Bits)
    (hn : ps.Nodup) (p : α) :
    p ∈ selected ps bs ↔ ((ps.zip bs).lookup p).getD false = true := by
  induction ps generalizing bs with
  | nil => simp [selected]
  | cons a ps ih =>
    cases bs with
    | nil => simp [selected]
    | cons b bs =>
      obtain ⟨ha, hps⟩ := List.nodup_cons.mp hn
      by_cases he : p = a
      · subst p
        have hm : a ∉ selected ps bs := fun h => ha ((selected_sublist ps bs).subset h)
        cases b <;> simp [selected_cons, hm]
      · simp only [selected_cons, List.zip_cons_cons, List.lookup_cons, beq_false_of_ne he]
        cases b <;> simp [he, ih bs hps]

private def supportPair (n : ℕ) (p : ℕ × ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.val = p.1 ∨ i.val = p.2

@[simp]
private theorem mem_supportPair (p : ℕ × ℕ) (i : Fin n) :
    i ∈ supportPair n p ↔ i.val = p.1 ∨ i.val = p.2 := by simp [supportPair]

private theorem supportPair_eq {i j : ℕ} (hi : i < n) (hj : j < n) :
    supportPair n (i, j) = {⟨i, hi⟩, ⟨j, hj⟩} := by
  ext z
  simp [Fin.ext_iff]

private theorem supportPair_injOn :
    Set.InjOn (supportPair n) {p | p ∈ pairs n} := by
  rintro ⟨i, j⟩ hi ⟨k, l⟩ hk heq
  change (i, j) ∈ pairs n at hi
  change (k, l) ∈ pairs n at hk
  obtain ⟨hij, hj⟩ := mem_pairs.mp hi
  obtain ⟨hkl, hl⟩ := mem_pairs.mp hk
  have h₁ : (⟨i, by omega⟩ : Fin n) ∈ supportPair n (k, l) := by rw [← heq]; simp
  have h₂ : (⟨j, hj⟩ : Fin n) ∈ supportPair n (k, l) := by rw [← heq]; simp
  simp only [mem_supportPair] at h₁ h₂
  congr 1 <;> omega

private def edges (n : ℕ) (bs : Bits) : Finset (Finset (Fin n)) :=
  ((selected (pairs n) bs).toFinset).image (supportPair n)

private theorem mem_selected_ranges {bs : Bits} {p : ℕ × ℕ}
    (hp : p ∈ selected (pairs n) bs) : p.1 < p.2 ∧ p.2 < n :=
  mem_pairs.mp ((selected_sublist _ _).subset hp)

private theorem edges_card_two (bs : Bits) :
    ∀ e ∈ edges n bs, e.card = 2 := by
  intro e he
  obtain ⟨⟨i, j⟩, hp, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨hij, hj⟩ := mem_selected_ranges (List.mem_toFinset.mp hp)
  rw [supportPair_eq (by omega : i < n) hj, Finset.card_pair_eq_two_iff]
  exact fun h => (Nat.ne_of_lt hij) (congrArg Fin.val h)

private theorem edges_card (bs : Bits) (hlen : bs.length = (pairs n).length) :
    (edges n bs).card = (trueBits bs).length := by
  rw [edges, Finset.card_image_of_injOn, List.toFinset_card_of_nodup, selected_length _ _ hlen]
  · exact (selected_sublist _ _).nodup (pairs_nodup n)
  · intro a ha b hb
    exact supportPair_injOn ((selected_sublist _ _).subset (List.mem_toFinset.mp ha))
      ((selected_sublist _ _).subset (List.mem_toFinset.mp hb))

private theorem selected_adj (bs : Bits) (i j : Fin n) (hij : i.val < j.val) :
    (i.val, j.val) ∈ selected (pairs n) bs ↔ (toGraph n bs).Adj i j := by
  rw [mem_selected_iff _ _ (pairs_nodup n)]
  have hne : i ≠ j := fun h => (Nat.ne_of_lt hij) (congrArg Fin.val h)
  simp [toGraph, adjBits, min_eq_left hij.le, max_eq_right hij.le, hne]

private theorem cover_iff (bs : Bits) (C : Finset (Fin n)) :
    (∀ e ∈ edges n bs, ∃ i ∈ e, i ∈ C) ↔ (toGraph n bs).IsVertexCover (C : Set (Fin n)) := by
  constructor
  · intro h i j hij
    have ordered (a b : Fin n) (hab : a.val < b.val) (hAdj : (toGraph n bs).Adj a b) :
        a ∈ C ∨ b ∈ C := by
      have hp := (selected_adj bs a b hab).mpr hAdj
      obtain ⟨z, hz, hc⟩ := h (supportPair n (a.val, b.val))
        (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hp))
      rcases (mem_supportPair _ _).mp hz with he | he
      · exact Or.inl ((Fin.ext he : z = a) ▸ hc)
      · exact Or.inr ((Fin.ext he : z = b) ▸ hc)
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij.ne) with hlt | hgt
    · exact ordered i j hlt hij
    · exact (ordered j i hgt hij.symm).symm
  · intro h e he
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hij, hj⟩ := mem_selected_ranges (List.mem_toFinset.mp hp)
    let a : Fin n := ⟨i, by omega⟩
    let b : Fin n := ⟨j, hj⟩
    have hAdj := (selected_adj bs a b hij).mp (List.mem_toFinset.mp hp)
    rcases h hAdj with ha | hb
    · exact ⟨a, by simp [a], ha⟩
    · exact ⟨b, by simp [b], hb⟩

private theorem vertex_ofFn (f : Fin n → Bool) : toVertex n (List.ofFn f) = f := by
  funext i
  have hi : i.val < (List.ofFn f).length := by simpa only [List.length_ofFn] using i.isLt
  simp only [toVertex, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some, List.getElem_ofFn, Fin.eta]

private theorem vertex_edgeSpecies (p : ℕ × ℕ) :
    toVertex n (edgeSpecies n p) = indicator (supportPair n p) := by
  rw [edgeSpecies, vertex_ofFn]
  funext i
  simp [indicator]

private theorem vertex_zero : toVertex n (List.replicate n false) = indicator ∅ := by
  rw [← List.ofFn_const, vertex_ofFn]
  funext i
  simp [indicator]

private def instanceOf (k n : ℕ) (bs : Bits) : SteinerProblemInPhylogenyInstance :=
  (n, (selected (pairs n) bs).reverse.map (edgeSpecies n) ++ [List.replicate n false],
    k + (trueBits bs).length)

private theorem instance_wellFormed (k n : ℕ) (bs : Bits) : WellFormed (instanceOf k n bs) := by
  constructor
  · simp [instanceOf]
  · intro s hs
    simp only [instanceOf, List.mem_append, List.mem_map, List.mem_reverse,
      List.mem_singleton] at hs
    rcases hs with ⟨p, _, rfl⟩ | rfl <;> simp [instanceOf, edgeSpecies]

private theorem instance_terminals (k n : ℕ) (bs : Bits) (S : Set (Fin n → Bool)) :
    (∀ s ∈ (instanceOf k n bs).2.1, toVertex n s ∈ S) ↔
      (↑(terminals (edges n bs)) : Set (Fin n → Bool)) ⊆ S := by
  constructor
  · intro h x hx
    simp only [Finset.mem_coe, terminals, Finset.mem_insert, Finset.mem_image, edges,
      List.mem_toFinset] at hx
    rcases hx with rfl | ⟨e, ⟨p, hp, rfl⟩, rfl⟩
    · rw [← vertex_zero]
      exact h _ (List.mem_append_right _ (by simp))
    · rw [← vertex_edgeSpecies]
      apply h
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨p, List.mem_reverse.mpr hp, rfl⟩
  · intro h s hs
    simp only [instanceOf, List.mem_append, List.mem_map, List.mem_reverse,
      List.mem_singleton] at hs
    apply h
    rcases hs with ⟨p, hp, rfl⟩ | rfl
    · rw [vertex_edgeSpecies]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hp)))
    · rw [vertex_zero]
      exact Finset.mem_insert_self _ _

private theorem instance_feasible (k n : ℕ) (bs : Bits)
    (hk : k ≤ n) (hlen : bs.length = (pairs n).length) :
    SteinerProblemInPhylogenyFeasible (instanceOf k n bs) ↔
      ∃ C : Finset (Fin n), C.card = k ∧ (toGraph n bs).IsVertexCover (C : Set (Fin n)) := by
  have he := edges_card (n := n) bs hlen
  constructor
  · rintro ⟨T, hT, hm, hb⟩
    obtain ⟨C, hC, hcover⟩ := tree_to_cover (edges n bs) (edges_card_two bs) T hT
      ((instance_terminals k n bs T.verts).mp hm)
    change T.edgeSet.ncard ≤ k + (trueBits bs).length at hb
    change C.card + (edges n bs).card ≤ T.edgeSet.ncard at hC
    have hCk : C.card ≤ k := by omega
    obtain ⟨C', hCC', _, hc'⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ C) hCk (by simpa using hk)
    exact ⟨C', hc', ((cover_iff bs C).mp hcover).subset (by simpa using hCC')⟩
  · rintro ⟨C, hC, hcover⟩
    obtain ⟨T, hT, hm, hb⟩ := cover_to_tree (edges n bs) (edges_card_two bs) C
      ((cover_iff bs C).mpr hcover)
    refine ⟨T, hT, (instance_terminals k n bs T.verts).mpr hm, ?_⟩
    change T.edgeSet.ncard ≤ k + (trueBits bs).length
    omega

private theorem vertexCover_reduction_correct (k n : ℕ) (bs : Bits)
    (hk : k ≤ n) (hlen : bs.length = (pairs n).length) :
    vertexCoverDec (encodeKG k n bs) =
      steinerProblemInPhylogenyDec (reduction (encodeKG k n bs)) := by
  classical
  rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true, rendered_encode k n bs hlen hk]
  change (_ ∧ _) ↔ steinerProblemInPhylogenyDec (bitEncode (instanceOf k n bs)) = true
  simp [steinerProblemInPhylogenyDec, hlen, instance_wellFormed, instance_feasible k n bs hk hlen]

private theorem noKG_reduction : steinerProblemInPhylogenyDec (reduction noKG) = false := by
  have h : reduction noKG = [] := by decide
  rw [h]
  rfl

private def satGraph : Bits → Bits := isToVc ∘ flipKG ∘ reduceClique

private theorem poly_satGraph : IsPolyTime satGraph :=
  (isPolyTime_reduceClique.comp isPolyTime_flipKG).comp isPolyTime_isToVc

private theorem satGraph_correct (x : Bits) :
    Cslib.CookLevin.satDec x = steinerProblemInPhylogenyDec (reduction (satGraph x)) := by
  calc
    Cslib.CookLevin.satDec x = cliqueDec (reduceClique x) := satDec_eq_cliqueDec_reduceClique x
    _ = indSetDec (flipKG (reduceClique x)) := cliqueDec_eq_indSetDec_flipKG _
    _ = vertexCoverDec (satGraph x) := indSetDec_eq_vertexCoverDec_isToVc _
    _ = _ := by
      have hno : vertexCoverDec noKG = steinerProblemInPhylogenyDec (reduction noKG) :=
        vertexCoverDec_noKG.trans noKG_reduction.symm
      cases h : Cslib.CookLevin.decodeCNF x with
      | none => simpa [satGraph, reduceClique, h, flipKG, isToVc, noKG] using hno
      | some φ =>
        simp only [satGraph, Function.comp_apply, reduceClique, h, toClique, flipKG,
          decodeKG_encodeKG, isToVc]
        split_ifs with hlen
        · exact vertexCover_reduction_correct _ _ _ (Nat.sub_le _ _) (by simp [cliqueBits])
        · exact hno

end Helpers

/-- **SAT reduces to STEINER PROBLEM IN PHYLOGENY.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Foulds and Graham (1982). -/
public theorem satDec_polyManyOneRed_steinerProblemInPhylogeny :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec steinerProblemInPhylogenyDec
    := by
  exact ⟨reduction ∘ satGraph, poly_satGraph.comp poly_reduction, satGraph_correct⟩

end MetaMathlibExt.Complexity.NPComplete.SteinerProblemInPhylogeny
