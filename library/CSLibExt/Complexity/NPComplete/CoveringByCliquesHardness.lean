/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CoveringByCliquesDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairEncodingConverter
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Combinatorics.Pigeonhole

/-!
# SAT reduces to COVERING BY CLIQUES

Pad the graph produced by `Karp.reduceCol` with isolated vertices to order `d`, the length of
its unary encoding plus four, and take the complement. Join this base to `m = d² + 1` pairwise
nonadjacent vertices (the apices). A 3-coloring gives three cliques per apex, with at most `d²`
more for the base edges. The bound `3m + d²` is below `4m`. Since `d ≥ 4`, the `dm` edges
between the apices and the base alone suffice to make this a valid bound.

No clique meets two apices, so a cover within the bound uses at most three cliques at some
apex. Color each original vertex by choosing a clique covering its edge to that apex.

The polynomial-time map enumerates pairs with unary loop counters, testing nonadjacency by
a scan of the edge list. Only the emitted instance uses binary vertex numbers.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CoveringByCliques

open Cslib.Complexity.Karp
open BitstringEncoding ComplexityTheory

/-! ### The join and its edge list -/

private def base (d : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range d ×ˢ List.range d).filter fun e =>
    decide (e.1 < e.2 ∧ e ∉ es ∧ (e.2, e.1) ∉ es)

private def copies (d : ℕ) := d * d + 1

private def spokes (d : ℕ) : List (ℕ × ℕ) :=
  List.range d ×ˢ List.range' d (copies d)

private def target (d : ℕ) (es : List (ℕ × ℕ)) : CoveringByCliquesInstance :=
  (d + copies d, base d es ++ spokes d, copies d * 3 + d * d)

private theorem mem_base {d u v : ℕ} {es : List (ℕ × ℕ)} :
    (u, v) ∈ base d es ↔ u < d ∧ v < d ∧ u < v ∧ (u, v) ∉ es ∧ (v, u) ∉ es := by
  simp [base, List.mem_product, and_assoc]

private theorem mem_spokes {d u v : ℕ} :
    (u, v) ∈ spokes d ↔ u < d ∧ d ≤ v ∧ v < d + copies d := by
  simp only [spokes, List.mem_product, List.mem_range, List.mem_range', one_mul]
  constructor
  · rintro ⟨hu, i, hi, rfl⟩
    exact ⟨hu, by omega, by omega⟩
  · rintro ⟨hu, hv, hv'⟩
    exact ⟨hu, v - d, by omega, by omega⟩

private theorem target_wellFormed {d : ℕ} (hd : 4 ≤ d) (es : List (ℕ × ℕ)) :
    WellFormed (target d es) := by
  have orient : ∀ e ∈ base d es ++ spokes d, e.1 < e.2 ∧ e.2 < d + copies d := by
    rintro ⟨u, v⟩ h
    simp only [List.mem_append, mem_base, mem_spokes] at h
    dsimp
    omega
  refine ⟨⟨List.nodup_append.mpr ⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · exact (List.nodup_range.product List.nodup_range).filter _
  · exact List.nodup_range.product (List.nodup_range' 1)
  · rintro ⟨u, v⟩ h _ h' rfl
    exact (mem_base.mp h).2.1.not_ge (mem_spokes.mp h').2.1
  · intro e he
    obtain ⟨hlt, hv⟩ := orient e he
    exact ⟨hlt.trans hv, hv, hlt.ne, fun h => hlt.not_gt (orient _ h).1⟩
  · simp [target, copies]
  · have h := Nat.mul_le_mul_right (copies d) hd
    simp only [target, List.length_append, spokes, List.length_product, List.length_range,
      List.length_range']
    unfold copies at *
    omega

/-! ### From three colors to a cover -/

private theorem cover_of_colors {d : ℕ} {es : List (ℕ × ℕ)} {c : ℕ → Fin 3}
    (hc : ColProper c es) : CoveringByCliquesFeasible (target d es) := by
  let V := Fin (d + copies d)
  let apex (a : Fin (copies d)) : V := ⟨d + a.val, by omega⟩
  let cls (i : Fin 3) : Set V := {u | u.val < d ∧ c u.val = i}
  let I := (Fin (copies d) × Fin 3) ⊕ Fin (base d es).length
  let S : I → Set V := Sum.elim (fun p => insert (apex p.1) (cls p.2))
    (fun i => {u | u.val = ((base d es).get i).1 ∨ u.val = ((base d es).get i).2})
  have hcard : Fintype.card I ≤ copies d * 3 + d * d := by
    have h : (base d es).length ≤ d * d := by
      refine (List.length_filter_le _ _).trans ?_
      simp [List.length_product]
    simp [I, h]
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, hcard, fun j => S (e.symm j), ?_, ?_⟩
  · suffices h : ∀ j, (Graph (target d es)).IsClique (S j) from fun j => h _
    rintro (⟨a, i⟩ | j)
    · change (Graph (target d es)).IsClique (insert (apex a) (cls i))
      apply SimpleGraph.IsClique.insert
      · intro u hu v hv hne
        obtain ⟨hu, hcu⟩ := hu
        obtain ⟨hv, hcv⟩ := hv
        have he := hcu.trans hcv.symm
        have hx : (u.val, v.val) ∉ es := fun h => hc _ h he
        have hy : (v.val, u.val) ∉ es := fun h => hc _ h he.symm
        refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, ?_⟩
        rcases lt_or_gt_of_ne (mt Fin.ext hne) with h | h
        · exact .inl (List.mem_append_left _ (mem_base.mpr ⟨hu, hv, h, hx, hy⟩))
        · exact .inr (List.mem_append_left _ (mem_base.mpr ⟨hv, hu, h, hy, hx⟩))
      · intro u hu hne
        exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, .inr (List.mem_append_right _
          (mem_spokes.mpr ⟨hu.1, Nat.le_add_right _ _, (apex a).isLt⟩))⟩
    · intro u hu v hv hne
      have hj := (base d es).get_mem j
      refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, ?_⟩
      change (u.val, v.val) ∈ base d es ++ spokes d ∨ (v.val, u.val) ∈ base d es ++ spokes d
      rcases hu with h | h <;> rcases hv with h' | h'
      · exact (hne (Fin.ext (h.trans h'.symm))).elim
      · exact .inl (List.mem_append_left _ (by rw [h, h']; exact hj))
      · exact .inr (List.mem_append_left _ (by rw [h, h']; exact hj))
      · exact (hne (Fin.ext (h.trans h'.symm))).elim
  · have hit (u v : V) (h : (u.val, v.val) ∈ base d es ++ spokes d) :
        ∃ j, u ∈ S (e.symm j) ∧ v ∈ S (e.symm j) := by
      suffices ∃ j, u ∈ S j ∧ v ∈ S j by
        obtain ⟨j, hj⟩ := this
        exact ⟨e j, by simpa using hj⟩
      rcases List.mem_append.mp h with h | h
      · obtain ⟨j, hj⟩ := List.mem_iff_get.mp h
        exact ⟨.inr j, .inl (by rw [hj]), .inr (by rw [hj])⟩
      · obtain ⟨hu, hv, hv'⟩ := mem_spokes.mp h
        let a : Fin (copies d) := ⟨v.val - d, by omega⟩
        exact ⟨.inl (a, c u.val), Set.mem_insert_of_mem _ ⟨hu, rfl⟩,
          Set.mem_insert_iff.mpr (.inl (Fin.ext (Nat.add_sub_of_le hv).symm))⟩
    intro u v huv
    rcases (SimpleGraph.fromRel_adj _ _ _).mp huv with ⟨-, h | h⟩
    · exact hit u v h
    · obtain ⟨j, hv, hu⟩ := hit v u h
      exact ⟨j, hu, hv⟩

/-! ### From a cover to three colors -/

private theorem colors_of_cover {n d : ℕ} {es : List (ℕ × ℕ)} (hn : n ≤ d)
    (h : CoveringByCliquesFeasible (target d es)) : (edgeGraph n es).Colorable 3 := by
  classical
  obtain ⟨k, hk, S, hS, hcov⟩ := h
  let apex (a : Fin (copies d)) : Fin (d + copies d) := ⟨d + a.val, by omega⟩
  -- Label a clique by its unique apex, using an arbitrary label if it has none.
  have label (j : Fin k) : ∃ a, ∀ b, apex b ∈ S j → b = a := by
    by_cases h : ∃ a, apex a ∈ S j
    · obtain ⟨a, ha⟩ := h
      refine ⟨a, fun b hb => ?_⟩
      by_contra hne
      have hba : apex b ≠ apex a := fun h => hne (Fin.ext (Nat.add_left_cancel
        (show d + b.val = d + a.val from congrArg Fin.val h)))
      have hadj := (SimpleGraph.fromRel_adj _ _ _).mp (hS j hb ha hba)
      simp [apex, target, mem_base, mem_spokes] at hadj
    · exact ⟨⟨0, by simp [copies]⟩, fun b hb => (h ⟨b, hb⟩).elim⟩
  choose f hf using label
  have hlt : Fintype.card (Fin k) < Fintype.card (Fin (copies d)) * 4 := by
    change k ≤ copies d * 3 + d * d at hk
    simp only [Fintype.card_fin]
    unfold copies at *
    omega
  obtain ⟨a, ha⟩ := Fintype.exists_card_fiber_lt_of_card_lt_mul f hlt
  let T := Finset.univ.filter fun j => f j = a
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := ↥T) (β := Fin 3) (by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact Nat.le_of_lt_succ ha)
  let old (u : Fin n) : Fin (d + copies d) := ⟨u.val, by omega⟩
  have pick (u : Fin n) : ∃ j : ↥T, old u ∈ S j.val := by
    have hne : old u ≠ apex a := by simp [old, apex]; omega
    obtain ⟨j, hu, hj⟩ := hcov (old u) (apex a) ((SimpleGraph.fromRel_adj _ _ _).2
      ⟨hne, .inl (List.mem_append_right _ (mem_spokes.mpr
        ⟨u.isLt.trans_le hn, Nat.le_add_right _ _, (apex a).isLt⟩))⟩)
    exact ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf j a hj).symm⟩⟩, hu⟩
  choose j hj using pick
  refine ⟨SimpleGraph.Coloring.mk (fun u => g (j u)) fun {u v} huv heq => ?_⟩
  have hv : old v ∈ S (j u).val := by rw [g.injective heq]; exact hj v
  have hne : old u ≠ old v := fun h => huv.ne (Fin.ext (congrArg (@Fin.val (d + copies d)) h))
  have h := (SimpleGraph.fromRel_adj _ _ _).mp (hS _ (hj u) hv hne)
  have huv' := (SimpleGraph.fromRel_adj _ _ _).mp huv
  simp only [target, old, List.mem_append, mem_base, mem_spokes] at h
  have hu := u.isLt.trans_le hn
  have hv' := v.isLt.trans_le hn
  grind

/-! ### Concatenating polynomial-time outputs over a unary range

The iteration theorem allows only constant additive growth per step, even on junk states.
Reserve a polynomial number of bits before iterating, and pay for each new output by dropping
that many bits from the reserve. A separate, shrinking loop implements the drop.
-/

open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polySize polyLengthLe polyConst polyDecode polyEncode)

private theorem polySpend {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime (fun s => (y s).drop (x s).length) := by
  let step (s : Bits) := if (firstFrame s).isEmpty then s else
    delimit (firstFrame s).tail ++ (afterFrame s).tail
  have hp : IsPolyTime step := polyIte (polyFirstFrame.comp polyIsEmpty)
    (polyDecode polyEncode) (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := hp.iterate 3 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_frames s
    unfold step
    split
    · omega
    · rw [List.length_append, length_delimit, List.length_tail, List.length_tail]
      omega)
  have run (a b : Bits) (k : ℕ) (hk : a.length ≤ k) :
      afterFrame (step^[k] (delimit a ++ b)) = b.drop a.length := by
    induction a generalizing b k with
    | nil =>
      rw [Function.iterate_fixed (f := step) (by simp [step])]
      simp
    | cons u a ih =>
      cases k with
      | zero => simp at hk
      | succ k =>
        rw [Function.iterate_succ_apply]
        simpa [step, List.drop_tail] using ih b.tail k (by simpa using hk)
  convert ((polyPack hx hy).comp hi).comp polyAfterFrame using 2 with s
  exact (run _ _ _ (by simp [length_bitEncode_bits, length_delimit]; omega)).symm

private def emitStep (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  let ctx := firstFrame s
  let todo := firstFrame (afterFrame s)
  let space := firstFrame (afterFrame (afterFrame s))
  let out := afterFrame (afterFrame (afterFrame s))
  let part := f ctx todo.tail.length
  if todo.isEmpty then s else
    if decide (part.length ≤ space.length) then
      delimit ctx ++ (delimit todo.tail ++ (delimit (space.drop part.length) ++ (part ++ out)))
    else s

private theorem emitStep_length (f : Bits → ℕ → Bits) (s : Bits) :
    (emitStep f s).length ≤ s.length + 3 := by
  have := length_frames s
  have := length_frames (afterFrame s)
  have := length_frames (afterFrame (afterFrame s))
  simp only [emitStep, decide_eq_true_eq, List.length_tail]
  split_ifs
  · omega
  · simp only [List.length_append, length_delimit, List.length_drop, List.length_tail]
    omega
  · omega

private def output (s : Bits) := afterFrame (afterFrame (afterFrame s))

private theorem emitStep_run (f : Bits → ℕ → Bits) (ctx todo space out : Bits) (w k : ℕ)
    (hw : ∀ i < todo.length, (f ctx i).length ≤ w) (hs : todo.length * w ≤ space.length)
    (hk : todo.length ≤ k) :
    output ((emitStep f)^[k] (delimit ctx ++ (delimit todo ++ (delimit space ++ out)))) =
      (List.range todo.length).flatMap (f ctx) ++ out := by
  induction todo generalizing k space out with
  | nil =>
    rw [Function.iterate_fixed (f := emitStep f) (by simp [emitStep])]
    simp [output]
  | cons b todo ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have h := hw todo.length (by simp)
      rw [List.length_cons, Nat.succ_mul] at hs
      have he : (f ctx todo.length).length ≤ space.length := by omega
      rw [Function.iterate_succ_apply]
      have hrec := ih (space.drop (f ctx todo.length).length) (f ctx todo.length ++ out) k
        (fun i hi => hw i (by simp; omega)) (by rw [List.length_drop]; omega) (by simpa using hk)
      simpa [emitStep, he, List.range_succ, List.append_assoc] using hrec

private theorem polyTabulate {ctx n : Bits → Bits} (hc : IsPolyTime ctx) (hn : IsPolyTime n)
    {f : Bits → ℕ → Bits} (hf : ∀ {c i : Bits → Bits}, IsPolyTime c → IsPolyTime i →
      IsPolyTime (fun s => f (c s) (i s).length)) :
    IsPolyTime (fun s => (List.range (n s).length).flatMap (f (ctx s))) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hid : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  have hout : IsPolyTime output := (hA.comp hA).comp hA
  have hp : IsPolyTime (emitStep f) := by
    have ht := hA.comp hF
    have hs := (hA.comp hA).comp hF
    have hpart := hf hF (ht.comp polyTail)
    exact polyIte (ht.comp polyIsEmpty) hid (polyIte ((polyPair hs hpart).comp polyLengthLe)
      (polyPack hF (polyPack (ht.comp polyTail)
        (polyPack (polySpend hpart hs) (polyAppend hpart hout)))) hid)
  have hi := hp.iterate 9 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := emitStep_length f s
    omega)
  obtain ⟨q, hq⟩ := (hf hF hA).length_bound
  let size (s : Bits) := (delimit (ctx s) ++ n s).length
  let space (s : Bits) := List.replicate ((Polynomial.X * q).eval (size s)) false
  let init (s : Bits) := delimit (ctx s) ++ (delimit (n s) ++ (delimit (space s) ++ []))
  have hs : IsPolyTime space := (polyPack hc hn).comp (polySize (Polynomial.X * q))
  have hinit : IsPolyTime init := polyPack hc (polyPack hn (polyPack hs (polyConst [])))
  convert (hinit.comp hi).comp hout using 2 with s
  have hlen : (n s).length ≤ size s := by simp [size]
  have hw (i : ℕ) (hi : i < (n s).length) : (f (ctx s) i).length ≤ q.eval (size s) := by
    have h := hq (delimit (ctx s) ++ List.replicate i false)
    simp only [firstFrame_delimit, afterFrame_delimit, List.length_replicate,
      List.length_append] at h
    exact h.trans (TM2Composition.eval_mono q (by simp [size, hi.le]))
  have hspace : (n s).length * q.eval (size s) ≤ (space s).length := by
    simpa [space] using Nat.mul_le_mul_right (q.eval (size s)) hlen
  have hk : (n s).length ≤ (bitEncode (init s)).length + 1 := by
    simp only [init, length_bitEncode_bits, List.length_append, length_delimit]
    omega
  simpa only [Function.comp_apply, init, List.append_nil] using
    (emitStep_run f (ctx s) (n s) (space s) [] _ _ hw hspace hk).symm

private theorem polyGrid {r t : Bits → Bits} (hr : IsPolyTime r) (ht : IsPolyTime t)
    {f : Bits → ℕ → ℕ → Bits} (hf : ∀ {c i j : Bits → Bits}, IsPolyTime c → IsPolyTime i →
      IsPolyTime j → IsPolyTime (fun s => f (c s) (i s).length (j s).length)) :
    IsPolyTime (fun s => (List.range (r s).length).flatMap fun i =>
      (List.range (t s).length).flatMap (f s i)) := by
  have hid : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  apply polyTabulate hid hr (f := fun s i => (List.range (t s).length).flatMap (f s i))
  intro c i hc hi
  apply polyTabulate hid (hc.comp ht) (f := fun s => f (c s) (i s).length)
  exact fun hp hj => hf (hp.comp hc) (hp.comp hi) hj

/-! ### Reading the unary graph

Ignore the initial count. For each edge `(u,v)` produce a frame whose payload is the framed
unary `u` followed by the unary `v`. The length of each field, not its bit values, matters.
-/

private def frameEdge : Option Bool → Bool → Option Bool × Bits
  | none, b => (if b then none else some false, [])
  | some false, true => (some false, [true, true, true, false])
  | some false, false => (some true, [true, false])
  | some true, true => (some true, [true, false])
  | some true, false => (some false, [false])

private def payload (e : ℕ × ℕ) :=
  delimit (List.replicate e.1 false) ++ List.replicate e.2 false

private theorem read_edges (n : ℕ) (es : List (ℕ × ℕ)) :
    scan frameEdge (fun _ => []) none (encodeE n es) = ((es.map payload).map delimit).flatten := by
  let read := scan frameEdge (fun _ => [])
  have snd (v : ℕ) (r : Bits) : read (some true) (List.replicate v true ++ false :: r) =
      delimit (List.replicate v false) ++ read (some false) r := by
    induction v with
    | zero => rfl
    | succ v ih => simpa [read, List.replicate_succ, scan, frameEdge, delimit] using ih
  have edge (u v : ℕ) (r : Bits) : read (some false) (List.replicate u true ++ false ::
      (List.replicate v true ++ false :: r)) = delimit (payload (u, v)) ++ read (some false) r := by
    induction u with
    | zero => exact congrArg (fun t => true :: false :: t) (snd v r)
    | succ u ih =>
      simpa [read, payload, List.replicate_succ, scan, frameEdge, delimit] using ih
  rw [encodeE_eq]
  induction n with
  | succ n ih => simpa [List.replicate_succ, scan, frameEdge] using ih
  | zero =>
    change read (some false) (edgeBits es) = _
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [edgeBits, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
      unfold edgeBits at ih
      rw [edge, ih]
      rfl

private def matchesEdge (key p : Bits) : Bool :=
  decide ((firstFrame key).length = (firstFrame p).length) &&
    decide ((afterFrame key).length = (afterFrame p).length)

private def present (s : Bits) (u v : ℕ) :=
  anyF matchesEdge (payload (u, v)) (scan frameEdge (fun _ => []) none s)

private theorem present_encode (n u v : ℕ) (es : List (ℕ × ℕ)) :
    present (encodeE n es) u v = decide ((u, v) ∈ es) := by
  apply Bool.eq_iff_iff.mpr
  simp only [present, read_edges, anyF, undelimitBlocks_flatten_delimit, List.any_eq_true,
    List.mem_map, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨⟨a, b⟩, h, rfl⟩, hp⟩
    have he : u = a ∧ v = b := by simpa [matchesEdge, payload] using hp
    rwa [he.1, he.2]
  · exact fun h => ⟨_, ⟨_, h, rfl⟩, by simp [matchesEdge]⟩

private theorem polyPresent {s u v : Bits → Bits} (hs : IsPolyTime s) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime (fun x => present (s x) (u x).length (v x).length) := by
  have eqLen {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
      IsPolyTime (fun x => decide ((f x).length = (g x).length)) := by
    convert IsPolyTime.combine Bool.and ((polyPair hg hf).comp polyLengthLe)
      ((polyPair hf hg).comp polyLengthLe) using 2 with x
    simp [le_antisymm_iff]
  have hz : IsPolyTime (fun x : Bits => List.replicate x.length false) := by
    simpa using polySize Polynomial.X
  exact polyAnyF (IsPolyTime.combine Bool.and
    (eqLen (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (eqLen (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame)))
    (polyPack (hu.comp hz) (hv.comp hz)) (hs.comp (polyScan frameEdge _ _))

/-! ### Writing the canonical binary instance -/

open Cslib.Complexity.PolynomialEncoding.UnaryNat (component run_raw)
open GraphColoring.Transducer (pairBits)

/-- Encode the length of a word as an unframed binary natural. The host setup is adapted from
`CSLibExt/Computability/Complexity/Karp/CardinalitySubsetSum.lean` (`polyFramedLength`). -/
private theorem polyBinary : IsPolyTime (fun x : Bits => bitEncode x.length) := by
  apply Cslib.Complexity.Host.isPolyTime_reduction (c := component false) (cX := EmitSS.K.A)
    (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done)
    (Equiv.refl Bool) _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A
    (x.map fun _ => EmitSS.U)
  obtain ⟨w, U, hr, ho, -⟩ := run_raw x.length [] false S (by simp [S, TM2Program.cnt])
    (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨w, U, by simpa [S, component] using hr,
    by change U .O = List.map id (Computability.encodeNat x.length); simpa using ho⟩

private theorem polyEdge {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime (fun x => pairBits (u x).length (v x).length) :=
  (polyPack (hu.comp polyBinary) (hv.comp polyBinary)).comp polyDelimit

private def cell (s : Bits) (u v : ℕ) :=
  if !decide (v ≤ u) && !present s u v && !present s v u then pairBits u v else []

private def grid (r t : ℕ) (f : ℕ → ℕ → Bits) : Bits :=
  (List.range r).flatMap fun i => (List.range t).flatMap (f i)

private def order (s : Bits) := s.length + 4

private def convertGraph (s : Bits) : Bits :=
  let d := order s
  let inner := grid d d (cell s)
  let outer := grid d (copies d) fun i j => pairBits i (d + j)
  delimit (bitEncode (d + copies d)) ++
    (delimit (inner ++ outer) ++ bitEncode (copies d * 3 + d * d))

private theorem polyConvertGraph : IsPolyTime convertGraph := by
  have hd : IsPolyTime (fun s : Bits => List.replicate (order s) false) := by
    convert polySize (Polynomial.X + Polynomial.C 4) using 2 with s
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    rfl
  have hm : IsPolyTime (fun s : Bits => List.replicate (copies (order s)) false) := by
    convert hd.comp (polySize (Polynomial.X * Polynomial.X + 1)) using 2 with s
    rw [Function.comp_apply, List.length_replicate, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_one]
    rfl
  have hk : IsPolyTime (fun s : Bits =>
      bitEncode (copies (order s) * 3 + order s * order s)) := by
    convert (hd.comp (polySize ((Polynomial.X * Polynomial.X + 1) * Polynomial.C 3 +
      Polynomial.X * Polynomial.X))).comp polyBinary using 2 with s
    simp only [Function.comp_apply, List.length_replicate]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]
    rfl
  have hn : IsPolyTime (fun s : Bits => bitEncode (order s + copies (order s))) := by
    simpa [Function.comp_def] using (polyAppend hd hm).comp polyBinary
  have hi : IsPolyTime (fun s => grid (order s) (order s) (cell s)) := by
    have h := polyGrid hd hd (f := cell) (by
      intro c i j hc hi hj
      exact polyIte (IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and
        (polyNotB ((polyPair hi hj).comp polyLengthLe)) (polyNotB (polyPresent hc hi hj)))
        (polyNotB (polyPresent hc hj hi))) (polyEdge hi hj) (polyConst []))
    simpa only [grid, List.length_replicate] using h
  have ho : IsPolyTime (fun s => grid (order s) (copies (order s)) fun i j =>
      pairBits i (order s + j)) := by
    have h := polyGrid hd hm (f := fun s i j => pairBits i (order s + j)) (by
      intro c i j hc hi hj
      simpa [Function.comp_def] using polyEdge hi (polyAppend (hc.comp hd) hj))
    simpa only [grid, List.length_replicate] using h
  exact polyPack hn (polyPack (polyAppend hi ho) hk)

private theorem grid_eq (r t : ℕ) (f : ℕ → ℕ → Bits) :
    grid r t f = (List.range r ×ˢ List.range t).flatMap (fun e => f e.1 e.2) := by
  change _ = (List.product _ _).flatMap _
  simp only [grid, List.product, List.flatMap_assoc, List.flatMap_map]

private theorem inner_eq (n d : ℕ) (es : List (ℕ × ℕ)) :
    grid d d (cell (encodeE n es)) =
      (base d es).flatMap (fun e => delimit (bitEncode e)) := by
  rw [grid_eq, base]
  generalize List.range d ×ˢ List.range d = l
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.flatMap_cons, ih]
    obtain ⟨u, v⟩ := e
    simp [cell, present_encode, and_assoc, List.filter_cons]
    split <;> rfl

private theorem outer_eq (d : ℕ) :
    (grid d (copies d) fun i j => pairBits i (d + j)) =
      (spokes d).flatMap (fun e => delimit (bitEncode e)) := by
  unfold spokes
  change _ = (List.product _ _).flatMap _
  simp only [grid, List.range'_eq_map_range, List.product, List.flatMap_assoc, List.flatMap_map]
  rfl

private theorem convertGraph_encode (n : ℕ) (es : List (ℕ × ℕ)) :
    convertGraph (encodeE n es) = bitEncode (target (order (encodeE n es)) es) := by
  let d := order (encodeE n es)
  change _ = delimit (bitEncode (d + copies d)) ++
    (delimit (bitEncode (base d es ++ spokes d)) ++ bitEncode (copies d * 3 + d * d))
  simp only [convertGraph, inner_eq, outer_eq,
    Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_append, d]

private theorem convertGraph_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = coveringByCliquesDec (convertGraph (encodeE n es)) := by
  have hd : 4 ≤ order (encodeE n es) := by simp [order]
  have hn : n ≤ order (encodeE n es) := by simp [order, encodeE_eq]; omega
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, convertGraph_encode]
  simp only [coveringByCliquesDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (colorable_iff_exists_colProper hb).mp h.2
    exact ⟨target_wellFormed hd es, cover_of_colors hc⟩
  · exact fun h => ⟨fun e he => ⟨(hb e he).1, (hb e he).2.1⟩, colors_of_cover hn h.2⟩

/-- **SAT reduces to COVERING BY CLIQUES.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT17]; Kou, Stockmeyer, and Wong
(1978); Orlin (1977). -/
public theorem satDec_polyManyOneRed_coveringByCliques :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec coveringByCliquesDec := by
  refine ⟨convertGraph ∘ reduceCol, isPolyTime_reduceCol.comp polyConvertGraph, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he]
  exact convertGraph_correct hb

end MetaMathlibExt.Complexity.NPComplete.CoveringByCliques
