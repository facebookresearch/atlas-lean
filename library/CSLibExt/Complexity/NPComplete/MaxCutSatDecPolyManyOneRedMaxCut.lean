/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.MaxCutDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Data.List.Lookup
import Mathlib.Data.List.Sigma

/-!
# SAT reduces to MAXIMUM CUT

`MetaMathlibExt.Complexity.NPComplete.MaxCut.satDec_polyManyOneRed_maxCut`
composes the reduction to INDEPENDENT SET with a graph construction. Two-edge paths reward
selected vertices. A triangle and a two-edge path charge a penalty for any source edge
with both endpoints selected. The construction rejects malformed encodings.

M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), MAXIMUM CUT.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxCut

open BitstringEncoding Computability ComplexityTheory Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode
  polyLengthLe polySize)

private abbrev Bits := List Bool
private abbrev Edge := ℕ × ℕ

private def vertex (i : ℕ) := 4 * i + 1
private def reward (i : ℕ) := 4 * i + 2
private def port (i : ℕ) := 4 * i + 3
private def link (i : ℕ) := 4 * i + 4

private def vertexEdges (i : ℕ) : List Edge := [(0, reward i), (vertex i, reward i)]

private def constraintEdges (e : Edge) (i : ℕ) : List Edge :=
  [(vertex e.1, vertex e.2), (vertex e.1, port i), (vertex e.2, port i),
    (port i, link i), (0, link i)]

private def graphEdges (n : ℕ) (es : List Edge) : List Edge :=
  (List.range n).flatMap vertexEdges ++ es.zipIdx.flatMap fun p => constraintEdges p.1 p.2

private def instanceOf (n k : ℕ) (es : List Edge) : MaxCutInstance :=
  (4 * (n + es.length + 1), graphEdges n es, n + k + 4 * es.length)

private theorem tagged_index {es : List Edge} {p : Edge × ℕ} (hp : p ∈ es.zipIdx) :
    es[p.2]? = some p.1 := by
  obtain ⟨e, i⟩ := p
  simpa using (List.mk_mem_zipIdx_iff_getElem?.mp hp)

private theorem instance_wellFormed {n k : ℕ} {es : List Edge} (hnd : es.Nodup)
    (hb : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) : WellFormed (instanceOf n k es) := by
  have info (p : Edge × ℕ) (hp : p ∈ es.zipIdx) :
      p.1 ∈ es ∧ p.2 < es.length := by
    have h := tagged_index hp
    exact ⟨List.mem_of_getElem? h, (List.getElem?_eq_some_iff.mp h).1⟩
  -- Order edges first by gadget role and then by vertex number within a role.
  let level (v : ℕ) : ℕ :=
    if v = 0 ∨ v % 4 = 1 then 0 else if v % 4 = 3 then 1 else 2
  have ordered (e : Edge) (he : e ∈ graphEdges n es) :
      e.1 < 4 * (n + es.length + 1) ∧ e.2 < 4 * (n + es.length + 1) ∧
        (level e.1 < level e.2 ∨ level e.1 = level e.2 ∧ e.1 < e.2) := by
    rcases List.mem_append.mp he with he | he
    · obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp he
      have hi := List.mem_range.mp hi
      simp only [vertexEdges, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp [level, vertex, reward, Nat.add_mod] <;> omega
    · obtain ⟨⟨⟨u, v⟩, i⟩, hi, h⟩ := List.mem_flatMap.mp he
      obtain ⟨he, hi⟩ := info _ hi
      obtain ⟨huv, hv⟩ := hb _ he
      change u < v at huv
      change v < n at hv
      change i < es.length at hi
      simp only [constraintEdges, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;>
        simp [level, vertex, port, link, Nat.add_mod] <;> omega
  refine ⟨List.nodup_append.mpr ⟨?_, ?_, ?_⟩, fun e he => ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · simp [vertexEdges, vertex]
    · refine List.nodup_range.imp fun {i j} hij a ha hb => ?_
      simp only [vertexEdges, List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with h | h <;>
        have h' := congrArg Prod.snd h <;> simp only [reward] at h' <;> omega
  · rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨u, v⟩, i⟩ hi
      have huv : u < v := (hb _ (info _ hi).1).1
      simp [constraintEdges, List.nodup_cons, vertex, port, link, Prod.mk.injEq]
      omega
    · have hzip : es.zipIdx.Nodup :=
        List.Nodup.of_map Prod.snd (List.nodup_zipIdx_map_snd es)
      refine hzip.imp_of_mem ?_
      rintro ⟨⟨u, v⟩, i⟩ ⟨⟨u', v'⟩, j⟩ hp hq hpq a ha hb
      have hij : i ≠ j := by
        intro h
        subst j
        exact hpq (Prod.ext (Option.some.inj ((tagged_index hp).symm.trans
          (tagged_index hq))) rfl)
      have heu : (u, v) ≠ (u', v') := by
        intro h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        obtain ⟨hi, h₁⟩ := List.getElem?_eq_some_iff.mp (tagged_index hp)
        obtain ⟨hj, h₂⟩ := List.getElem?_eq_some_iff.mp (tagged_index hq)
        exact hij ((List.Nodup.getElem_inj_iff hnd).mp (h₁.trans h₂.symm))
      simp only [constraintEdges, List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl | rfl | rfl <;>
        simp only [vertex, port, link, Prod.mk.injEq, ne_eq] at hb heu <;> omega
  · intro a ha b hb hab
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp ha
    obtain ⟨⟨⟨u, v⟩, j⟩, -, hj⟩ := List.mem_flatMap.mp hb
    have hs := congrArg Prod.snd hab
    simp only [vertexEdges, constraintEdges, List.mem_cons, List.not_mem_nil, or_false] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl <;>
      simp only [vertex, reward, port, link] at hs <;> omega
  · obtain ⟨hu, hv, h⟩ := ordered e he
    refine ⟨hu, hv, ?_, ?_⟩
    · intro heq
      rw [heq] at h
      omega
    · intro hrev
      have hr := (ordered _ hrev).2.2
      change level e.2 < level e.1 ∨ level e.2 = level e.1 ∧ e.2 < e.1 at hr
      omega

-- Taking the reference vertex's side means selecting an original vertex.
private def crossing (p : ℕ → Bool) (e : Edge) : Bool := p e.1 != p e.2

private def conflict (s : Finset ℕ) (e : Edge) : Bool :=
  decide (e.1 ∈ s ∧ e.2 ∈ s)

private def selected (n : ℕ) (p : ℕ → Bool) : Finset ℕ :=
  (Finset.range n).filter fun i => p (vertex i) = p 0

private theorem reward_bound (p : ℕ → Bool) (i : ℕ) :
    (vertexEdges i).countP (crossing p) ≤ 1 + (if p (vertex i) = p 0 then 1 else 0) := by
  cases h₀ : p 0 <;> cases hv : p (vertex i) <;> cases hr : p (reward i) <;>
    simp [vertexEdges, crossing, h₀, hv, hr]

private theorem constraint_bound (p : ℕ → Bool) (e : Edge) (i : ℕ) :
    (constraintEdges e i).countP (crossing p) +
      (if p (vertex e.1) = p 0 ∧ p (vertex e.2) = p 0 then 1 else 0) ≤ 4 := by
  cases h₀ : p 0 <;> cases hu : p (vertex e.1) <;> cases hv : p (vertex e.2) <;>
    cases ha : p (port i) <;> cases hb : p (link i) <;>
    simp [constraintEdges, crossing, h₀, hu, hv, ha, hb]

private theorem count_reward_le (p : ℕ → Bool) (n : ℕ) :
    ((List.range n).flatMap vertexEdges).countP (crossing p) ≤ n + (selected n p).card := by
  induction n with
  | zero => simp [selected]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.countP_append]
    have h := reward_bound p n
    rw [selected, Finset.range_add_one, Finset.filter_insert]
    split
    · rw [Finset.card_insert_of_notMem (by simp)]
      simp only [‹p (vertex n) = p 0›, ↓reduceIte] at h
      change _ ≤ _ + ((selected n p).card + 1)
      omega
    · simp only [‹¬ p (vertex n) = p 0›, ↓reduceIte] at h
      change _ ≤ _ + (selected n p).card
      omega

private theorem count_constraints_le (p : ℕ → Bool) (n : ℕ) (es : List Edge)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (start : ℕ) :
    ((es.zipIdx start).flatMap fun p => constraintEdges p.1 p.2).countP (crossing p) +
      es.countP (conflict (selected n p)) ≤ 4 * es.length := by
  induction es generalizing start with
  | nil => simp
  | cons e es ih =>
    have he := hb e (by simp)
    have ht := ih (fun f hf => hb f (List.mem_cons_of_mem _ hf)) (start + 1)
    have hc := constraint_bound p e start
    have hm : conflict (selected n p) e = true ↔
        p (vertex e.1) = p 0 ∧ p (vertex e.2) = p 0 := by
      simp [conflict, selected, he]
    simp only [List.zipIdx_cons, List.flatMap_cons, List.countP_append, List.countP_cons,
      List.length_cons, hm]
    omega

private theorem remove_conflicts (es : List Edge) (s : Finset ℕ) :
    ∃ t ⊆ s, (∀ e ∈ es, ¬ (e.1 ∈ t ∧ e.2 ∈ t)) ∧ s.card ≤ t.card + es.countP (conflict s) := by
  induction es with
  | nil => exact ⟨s, Finset.Subset.rfl, by simp⟩
  | cons e es ih =>
    obtain ⟨t, ht, hind, hsize⟩ := ih
    by_cases he : e.1 ∈ t ∧ e.2 ∈ t
    · have hconf : conflict s e = true := by simp [conflict, ht he.1, ht he.2]
      refine ⟨t.erase e.1, (Finset.erase_subset _ _).trans ht, ?_, ?_⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · simp
        · exact fun h => hind f hf ⟨Finset.mem_of_mem_erase h.1, Finset.mem_of_mem_erase h.2⟩
      · simp only [List.countP_cons, hconf, ↓reduceIte]
        have hcard := Finset.card_erase_add_one he.1
        omega
    · refine ⟨t, ht, ?_, hsize.trans (Nat.add_le_add_left ?_ _)⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact he
        · exact hind f hf
      · rw [List.countP_cons]
        split <;> omega

private theorem color_witness (i : MaxCutInstance) (hb : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1) :
    MaxCutFeasible i ↔ ∃ p : ℕ → Bool, i.2.2 ≤ i.2.1.countP (crossing p) := by
  constructor
  · rintro ⟨s, -, cut, hsub, hk, hc⟩
    let p : ℕ → Bool := fun v => decide (v ∈ s)
    have hs : cut.Sublist (i.2.1.filter (crossing p)) := by
      rw [← (List.filter_eq_self (l := cut) (p := crossing p)).mpr ?_]
      · exact hsub.filter _
      · intro e he
        rcases hc e he with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [crossing, p, hu, hv]
    exact ⟨p, hk.trans (by simpa only [List.countP_eq_length_filter] using hs.length_le)⟩
  · rintro ⟨p, hp⟩
    let s := (Finset.range i.1).filter fun v => p v = true
    refine ⟨s, fun v hv => Finset.mem_range.mp (Finset.mem_filter.mp hv).1,
      i.2.1.filter (crossing p), List.filter_sublist, ?_, ?_⟩
    · simpa only [List.countP_eq_length_filter] using hp
    · intro e he
      obtain ⟨he, hc⟩ := List.mem_filter.mp he
      obtain ⟨hu, hv⟩ := hb e he
      cases h₁ : p e.1 <;> cases h₂ : p e.2 <;> simp [crossing, h₁, h₂] at hc <;>
        simp [s, hu, hv, h₁, h₂]

private def extension (s : Finset ℕ) (v : ℕ) : Bool :=
  match v % 4 with
  | 0 => v != 0
  | 1 => !(decide (v / 4 ∈ s))
  | 2 => true
  | _ => false

private theorem extension_values (s : Finset ℕ) :
    extension s 0 = false ∧
      (∀ i, extension s (vertex i) = !(decide (i ∈ s))) ∧
      (∀ i, extension s (reward i) = true) ∧
      (∀ i, extension s (port i) = false) ∧
      (∀ i, extension s (link i) = true) := by
  have mod (i r : ℕ) (h : r < 4) : (4 * i + r) % 4 = r := by omega
  refine ⟨rfl, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have hd : (4 * i + 1) / 4 = i := by omega
    simp [extension, vertex, mod i 1 (by decide), hd]
  · simp [extension, reward, mod i 2 (by decide)]
  · simp [extension, port, mod i 3 (by decide)]
  · have hm : (4 * i + 4) % 4 = 0 := by omega
    simp [extension, link, hm]

private theorem count_reward_eq (s : Finset ℕ) (n : ℕ) :
    ((List.range n).flatMap vertexEdges).countP (crossing (extension s)) =
      n + (s ∩ Finset.range n).card := by
  obtain ⟨hz, hv, hr, -, -⟩ := extension_values s
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.countP_append, ih,
      Finset.range_add_one]
    by_cases hn : n ∈ s
    · have he : s ∩ insert n (Finset.range n) = insert n (s ∩ Finset.range n) := by
        ext v
        by_cases hv : v = n <;> simp_all
      rw [he, Finset.card_insert_of_notMem (by simp)]
      simp [vertexEdges, crossing, hz, hv, hr, hn]
      omega
    · have he : s ∩ insert n (Finset.range n) = s ∩ Finset.range n := by
        ext v
        by_cases hv : v = n <;> simp_all
      rw [he]
      simp [vertexEdges, crossing, hz, hv, hr, hn]
      omega

private theorem count_constraints_eq (s : Finset ℕ) (es : List Edge)
    (hind : ∀ e ∈ es, ¬ (e.1 ∈ s ∧ e.2 ∈ s)) (start : ℕ) :
    ((es.zipIdx start).flatMap fun p => constraintEdges p.1 p.2).countP
      (crossing (extension s)) = 4 * es.length := by
  obtain ⟨hz, hv, -, ha, hb⟩ := extension_values s
  induction es generalizing start with
  | nil => simp
  | cons e es ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, List.countP_append,
      ih (fun f hf => hind f (List.mem_cons_of_mem _ hf))]
    have he := hind e (by simp)
    by_cases h₁ : e.1 ∈ s <;> by_cases h₂ : e.2 ∈ s <;>
      simp_all [constraintEdges, crossing, Nat.mul_succ] <;> omega

private theorem feasible_iff {n k : ℕ} {es : List Edge} (hnd : es.Nodup)
    (hb : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    MaxCutFeasible (instanceOf n k es) ↔
      ∃ s : Finset ℕ, s ⊆ Finset.range n ∧ s.card = k ∧
        ∀ e ∈ es, ¬ (e.1 ∈ s ∧ e.2 ∈ s) := by
  have hw := instance_wellFormed (k := k) hnd hb
  rw [color_witness _ (fun e he => ⟨(hw.2 e he).1, (hw.2 e he).2.1⟩)]
  constructor
  · rintro ⟨p, hp⟩
    have h₁ := count_reward_le p n
    have h₂ := count_constraints_le p n es (fun e he => ⟨(hb e he).1.trans (hb e he).2,
      (hb e he).2⟩) 0
    obtain ⟨t, ht, hind, hsize⟩ := remove_conflicts es (selected n p)
    simp only [instanceOf, graphEdges, List.countP_append] at hp
    obtain ⟨s, hs, hk⟩ := Finset.exists_subset_card_eq (s := t) (n := k) (by omega)
    exact ⟨s, hs.trans (ht.trans (Finset.filter_subset _ _)), hk,
      fun e he h => hind e he ⟨hs h.1, hs h.2⟩⟩
  · rintro ⟨s, hs, rfl, hind⟩
    refine ⟨extension s, ?_⟩
    simp only [instanceOf, graphEdges, List.countP_append, count_reward_eq,
      count_constraints_eq s es hind, Finset.inter_eq_left.mpr hs, le_refl]

/-! ## Polynomial-time serialization -/

private theorem polyId : IsPolyTime (id : Bits → Bits) := polyDecode polyEncode

private def frames (ps : List Bits) : Bits := ps.flatMap delimit

-- Reserve enough space for every emitted block. The argument to the reserve polynomial
-- decreases when a nonempty frame is removed and the binary counter is advanced.
private noncomputable def emitState (q : Polynomial ℕ) (todo counter out : Bits) : Bits :=
  delimit todo ++ (delimit counter ++
    (delimit (List.replicate ((Polynomial.X * q).eval (todo ++ delimit counter).length)
      false) ++ out))

private noncomputable def advance (q : Polynomial ℕ) (emit : Bits → Bits) (s : Bits) : Bits :=
  let todo := firstFrame s
  let rest := afterFrame s
  let counter := firstFrame rest
  emitState q (afterFrame todo) (encodeNat (decodeNat counter + 1))
    (afterFrame (afterFrame rest) ++ emit (delimit counter ++ firstFrame todo))

private noncomputable def emitStep (q : Polynomial ℕ) (emit : Bits → Bits) (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s
  else if (advance q emit s).length ≤ s.length then advance q emit s else s

private theorem polyEmitState (q : Polynomial ℕ) {t c o : Bits → Bits}
    (ht : IsPolyTime t) (hc : IsPolyTime c) (ho : IsPolyTime o) :
    IsPolyTime (fun s => emitState q (t s) (c s) (o s)) :=
  polyPack ht (polyPack hc (polyPack
    ((polyAppend ht (hc.comp polyDelimit)).comp (polySize (Polynomial.X * q))) ho))

private theorem polyEmitStep (q : Polynomial ℕ) {emit : Bits → Bits} (he : IsPolyTime emit) :
    IsPolyTime (emitStep q emit) := by
  have hc := polyAfterFrame.comp polyFirstFrame
  have ha : IsPolyTime (advance q emit) :=
    polyEmitState q (polyFirstFrame.comp polyAfterFrame) (polyEncodeAdd hc (polyConst [true]))
      (polyAppend (polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame))
        ((polyPack hc (polyFirstFrame.comp polyFirstFrame)).comp he))
  unfold emitStep
  simpa only [Function.comp_apply, id_eq, decide_eq_true_eq] using
    polyIte (polyFirstFrame.comp polyIsEmpty) polyId
      (polyIte ((polyPair polyId ha).comp polyLengthLe) ha polyId)

private theorem encode_succ_bound (i : ℕ) :
    (encodeNat (i + 1)).length ≤ (encodeNat i).length + 1 := by
  rw [BinaryNatEncoding.length_encodeNat, BinaryNatEncoding.length_encodeNat, Nat.size_le,
    pow_succ]
  have h := Nat.lt_size_self i
  have hpos : 0 < 2 ^ i.size := by positivity
  omega

private theorem emitStep_cons {q : Polynomial ℕ} {emit : Bits → Bits}
    (he : ∀ x, (emit x).length ≤ q.eval x.length) {p : Bits} (hp : p ≠ [])
    (ps : List Bits) (i : ℕ) (out : Bits) :
    emitStep q emit (emitState q (frames (p :: ps)) (encodeNat i) out) =
      emitState q (frames ps) (encodeNat (i + 1)) (out ++ emit (delimit (encodeNat i) ++ p)) := by
  let old := (frames (p :: ps) ++ delimit (encodeNat i)).length
  let new := (frames ps ++ delimit (encodeNat (i + 1))).length
  have hdown : new + 1 ≤ old := by
    have h₁ := encode_succ_bound i
    have h₂ : 0 < p.length := List.length_pos_iff.mpr hp
    simp only [old, new, frames, List.flatMap_cons, List.length_append, length_delimit]
    omega
  have harg : (delimit (encodeNat i) ++ p).length ≤ old := by
    simp only [old, frames, List.flatMap_cons, List.length_append, length_delimit]
    omega
  have hreserve : new * q.eval new + (emit (delimit (encodeNat i) ++ p)).length ≤
      old * q.eval old := by
    have hm := TM2Composition.eval_mono q (show new ≤ old by omega)
    have ho := (he _).trans (TM2Composition.eval_mono q harg)
    have h := Nat.mul_le_mul hdown (le_refl (q.eval old))
    rw [Nat.add_mul, one_mul] at h
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ hm) ho).trans h
  have hlen : (emitState q (frames ps) (encodeNat (i + 1))
      (out ++ emit (delimit (encodeNat i) ++ p))).length ≤
      (emitState q (frames (p :: ps)) (encodeNat i) out).length := by
    simp only [emitState, List.length_append, length_delimit, List.length_replicate,
      Polynomial.eval_mul, Polynomial.eval_X] at ⊢
    simp only [new, old, List.length_append, length_delimit] at hdown hreserve
    have ht : (frames ps).length ≤ (frames (p :: ps)).length := by
      simp [frames]
    omega
  have ha : advance q emit (emitState q (frames (p :: ps)) (encodeNat i) out) =
      emitState q (frames ps) (encodeNat (i + 1)) (out ++ emit (delimit (encodeNat i) ++ p)) := by
    simp [advance, emitState, frames, decode_encodeNat]
  have hn : (firstFrame (emitState q (frames (p :: ps)) (encodeNat i) out)).isEmpty = false := by
    simp only [emitState, firstFrame_delimit]
    cases p <;> rfl
  simp only [emitStep, hn, Bool.false_eq_true, ha, hlen, ↓reduceIte]

private theorem emitStep_many {q : Polynomial ℕ} {emit : Bits → Bits}
    (he : ∀ x, (emit x).length ≤ q.eval x.length) (ps : List Bits)
    (hn : ∀ p ∈ ps, p ≠ []) (i : ℕ) (out : Bits) (fuel : ℕ) (hf : ps.length ≤ fuel) :
    (emitStep q emit)^[fuel] (emitState q (frames ps) (encodeNat i) out) =
      emitState q [] (encodeNat (i + ps.length))
        (out ++ (ps.zipIdx i).flatMap fun p => emit (delimit (encodeNat p.2) ++ p.1)) := by
  induction ps generalizing i out fuel with
  | nil =>
    have h : emitStep q emit (emitState q [] (encodeNat i) out) =
        emitState q [] (encodeNat i) out := by simp [emitStep, emitState]
    simpa [frames] using Function.iterate_fixed h fuel
  | cons p ps ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      rw [Function.iterate_succ_apply, emitStep_cons he (hn _ (by simp)), ih]
      · simp only [List.zipIdx_cons, List.flatMap_cons, List.length_cons, List.append_assoc]
        congr 2
        omega
      · exact fun p hp => hn p (List.mem_cons_of_mem _ hp)
      · simpa using hf

private theorem indexedEmitter {emit : Bits → Bits} (he : IsPolyTime emit) :
    ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ ps : List Bits, (∀ p ∈ ps, p ≠ []) →
      f (frames ps) = delimit (encodeNat ps.length) ++
        (ps.zipIdx.flatMap fun p => emit (delimit (encodeNat p.2) ++ p.1)) := by
  obtain ⟨q, hq⟩ := IsPolyTime.length_bound he
  have hstep := IsPolyTime.iterate (polyEmitStep q he) 0 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold emitStep
    split_ifs <;> omega
  have hinit := polyEmitState q polyId (polyConst []) (polyConst [])
  refine ⟨_, (hinit.comp hstep).comp (polyPack (polyAfterFrame.comp polyFirstFrame)
    (polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame))), ?_⟩
  intro ps hn
  have hl : ps.length ≤ (frames ps).length := by
    clear hn
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [frames, List.flatMap_cons, List.length_append, length_delimit,
        List.length_cons] at ih ⊢
      omega
  let initial := emitState q (frames ps) (encodeNat 0) []
  let fuel := (bitEncode initial).length + 1
  have hf : ps.length ≤ fuel := by
    simp only [fuel, initial, length_bitEncode_bits, emitState, List.length_append, length_delimit]
    omega
  let finalState := (emitStep q emit)^[fuel] initial
  have hfinal : finalState = _ := emitStep_many hq ps hn 0 [] fuel hf
  change delimit (firstFrame (afterFrame finalState)) ++
    afterFrame (afterFrame (afterFrame finalState)) = _
  rw [hfinal]
  simp [emitState]

-- Raw payload of an edge, framed as a single list entry.
private def edgeWord (u v : Bits) : Bits := delimit (delimit u ++ v)

private theorem polyEdgeWord {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime (fun x => edgeWord (u x) (v x)) := (polyPack hu hv).comp polyDelimit

private def codeLabel (tag : ℕ) (x : Bits) : Bits := encodeNat (4 * decodeNat x + tag)

private theorem polyCodeLabel (tag : ℕ) : IsPolyTime (codeLabel tag) := by
  unfold codeLabel
  simpa [decode_encodeNat] using
    polyEncodeAdd (polyEncodeMul (polyConst (encodeNat 4)) polyId) (polyConst (encodeNat tag))

private def emitReward (x : Bits) : Bits :=
  let i := firstFrame x
  edgeWord [] (codeLabel 2 i) ++ edgeWord (codeLabel 1 i) (codeLabel 2 i)

private theorem polyEmitReward : IsPolyTime emitReward :=
  polyAppend (polyEdgeWord (polyConst []) (polyFirstFrame.comp (polyCodeLabel 2)))
    (polyEdgeWord (polyFirstFrame.comp (polyCodeLabel 1)) (polyFirstFrame.comp (polyCodeLabel 2)))

private def emitConstraint (x : Bits) : Bits :=
  let i := firstFrame x
  let uv := afterFrame x
  let u := codeLabel 1 (firstFrame uv)
  let v := codeLabel 1 (afterFrame uv)
  let a := codeLabel 3 i
  let b := codeLabel 4 i
  edgeWord u v ++ (edgeWord u a ++ (edgeWord v a ++ (edgeWord a b ++ edgeWord [] b)))

private theorem polyEmitConstraint : IsPolyTime emitConstraint := by
  have hu := (polyAfterFrame.comp polyFirstFrame).comp (polyCodeLabel 1)
  have hv := (polyAfterFrame.comp polyAfterFrame).comp (polyCodeLabel 1)
  have ha := polyFirstFrame.comp (polyCodeLabel 3)
  have hb := polyFirstFrame.comp (polyCodeLabel 4)
  exact polyAppend (polyEdgeWord hu hv)
    (polyAppend (polyEdgeWord hu ha) (polyAppend (polyEdgeWord hv ha)
      (polyAppend (polyEdgeWord ha hb) (polyEdgeWord (polyConst []) hb))))

private theorem reward_word (i : ℕ) (p : Bits) :
    emitReward (delimit (encodeNat i) ++ p) = bitEncode (vertexEdges i) := by
  simp only [emitReward, firstFrame_delimit, codeLabel, decode_encodeNat]
  change _ = edgeWord [] (encodeNat (reward i)) ++
    (edgeWord (encodeNat (vertex i)) (encodeNat (reward i)) ++ [])
  rw [List.append_nil]
  rfl

private theorem constraint_word (i : ℕ) (e : Edge) :
    emitConstraint (delimit (encodeNat i) ++ bitEncode e) = bitEncode (constraintEdges e i) := by
  obtain ⟨u, v⟩ := e
  change emitConstraint (delimit (encodeNat i) ++ (delimit (encodeNat u) ++ encodeNat v)) = _
  simp only [emitConstraint, firstFrame_delimit, afterFrame_delimit, codeLabel, decode_encodeNat]
  change _ = edgeWord (encodeNat (vertex u)) (encodeNat (vertex v)) ++
    (edgeWord (encodeNat (vertex u)) (encodeNat (port i)) ++
      (edgeWord (encodeNat (vertex v)) (encodeNat (port i)) ++
        (edgeWord (encodeNat (port i)) (encodeNat (link i)) ++ (edgeWord [] (encodeNat (link i)) ++
          []))))
  rw [List.append_nil]
  rfl

private def vertexFrames : Bits → Bits :=
  scan (fun (q : Fin 3) b =>
    if q = 0 then (if b then 0 else 1, [])
    else if q = 1 then (if b then 1 else 2, if b then delimit [true] else [])
    else (2, [])) (fun _ => []) 0

private theorem vertexFrames_eq (k n : ℕ) (bs : Bits) :
    vertexFrames (encodeKG k n bs) = frames (List.replicate n [true]) := by
  let step (q : Fin 3) (b : Bool) : Fin 3 × Bits :=
    if q = 0 then (if b then 0 else 1, [])
    else if q = 1 then (if b then 1 else 2, if b then delimit [true] else [])
    else (2, [])
  have htail : scan step (fun _ => []) 2 bs = [] := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp [scan, step, ih]
  have hmid (j : ℕ) : scan step (fun _ => []) 1 (List.replicate j true ++ false :: bs) =
      frames (List.replicate j [true]) := by
    induction j with
    | zero => simpa [scan, step, frames] using htail
    | succ j ih =>
      simpa [scan, step, frames, List.replicate_succ] using congrArg (delimit [true] ++ ·) ih
  change scan step (fun _ => []) 0
    (List.replicate k true ++ false :: (List.replicate n true ++ false :: bs)) = _
  induction k with
  | zero => simpa [scan, step] using hmid n
  | succ k ih => simpa [scan, step, List.replicate_succ] using ih

private theorem encodeEdges_append (as bs : List Edge) :
    bitEncode (as ++ bs) = bitEncode as ++ bitEncode bs := by
  change ((as ++ bs).map bitEncode).flatMap delimit =
    (as.map bitEncode).flatMap delimit ++ (bs.map bitEncode).flatMap delimit
  rw [List.map_append, List.flatMap_append]

private theorem encode_flatMap {α : Type} (l : List α) (f : α → List Edge) :
    bitEncode (l.flatMap f) = l.flatMap (bitEncode ∘ f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, encodeEdges_append, ih]

private theorem reward_indexed (n : ℕ) :
    ((List.replicate n ([true] : Bits)).zipIdx).flatMap
      (fun p => emitReward (delimit (encodeNat p.2) ++ p.1)) =
      bitEncode ((List.range n).flatMap vertexEdges) := by
  rw [encode_flatMap]
  simp only [reward_word]
  have h : ((List.replicate n ([true] : Bits)).zipIdx).map Prod.snd = List.range n := by
    simp [List.range_eq_range']
  rw [← h, List.flatMap_map]
  rfl

private theorem constraint_indexed (es : List Edge) :
    ((es.map (bitEncode : Edge → Bits)).zipIdx).flatMap
      (fun p => emitConstraint (delimit (encodeNat p.2) ++ p.1)) =
      bitEncode (es.zipIdx.flatMap fun p => constraintEdges p.1 p.2) := by
  rw [encode_flatMap, List.zipIdx_map, List.flatMap_map]
  simp only [Function.comp_def, Prod.map, id_eq, constraint_word]

-- The edge-list converter also checks the two unary headers and the adjacency length.
private def maxCutWord (x : Bits) (rewards constraints : Bits → Bits) : Bits :=
  let y := cliqueToDensest x
  let n := firstFrame y
  let es := firstFrame (afterFrame y)
  let k := firstFrame (afterFrame (afterFrame y))
  let rwds := rewards (vertexFrames x)
  let cs := constraints es
  let m := decodeNat (firstFrame cs)
  if y.isEmpty then [] else
    delimit (encodeNat (4 * (decodeNat n + m + 1))) ++
      (delimit (afterFrame rwds ++ afterFrame cs) ++
        encodeNat (decodeNat n + decodeNat k + 4 * m))

private theorem polyMaxCutWord {r c : Bits → Bits} (hr : IsPolyTime r) (hc : IsPolyTime c) :
    IsPolyTime (fun x => maxCutWord x r c) := by
  have hy := isPolyTime_cliqueToDensest
  have hn := hy.comp polyFirstFrame
  have he := (hy.comp polyAfterFrame).comp polyFirstFrame
  have hk := (hy.comp (polyAfterFrame.comp polyAfterFrame)).comp polyFirstFrame
  have hcs := he.comp hc
  have hm := hcs.comp polyFirstFrame
  have hrw : IsPolyTime vertexFrames := polyScan _ _ _
  have hnm := polyEncodeAdd (polyEncodeAdd hn hm) (polyConst (encodeNat 1))
  have hsize := polyEncodeMul (polyConst (encodeNat 4)) hnm
  have ht := polyEncodeAdd (polyEncodeAdd hn hk) (polyEncodeMul (polyConst (encodeNat 4)) hm)
  have hbody := polyAppend ((hrw.comp hr).comp polyAfterFrame) (hcs.comp polyAfterFrame)
  simpa only [maxCutWord, Function.comp_apply, decode_encodeNat] using
    polyIte (hy.comp polyIsEmpty) (polyConst []) (polyPack hsize (polyPack hbody ht))

private theorem word_of_valid {r c : Bits → Bits}
    (hr : ∀ ps : List Bits, (∀ p ∈ ps, p ≠ []) →
      r (frames ps) = delimit (encodeNat ps.length) ++
        (ps.zipIdx.flatMap fun p => emitReward (delimit (encodeNat p.2) ++ p.1)))
    (hc : ∀ ps : List Bits, (∀ p ∈ ps, p ≠ []) →
      c (frames ps) = delimit (encodeNat ps.length) ++
        (ps.zipIdx.flatMap fun p => emitConstraint (delimit (encodeNat p.2) ++ p.1)))
    {k n : ℕ} {bs : Bits} (h : bs.length = (pairs n).length) :
    maxCutWord (encodeKG k n bs) r c = bitEncode (instanceOf n k (edgesOfBits n bs)) := by
  let es := edgesOfBits n bs
  have hne : ∀ p ∈ es.map (bitEncode : Edge → Bits), p ≠ [] := by
    intro p hp
    obtain ⟨⟨u, v⟩, -, rfl⟩ := List.mem_map.mp hp
    change delimit (encodeNat u) ++ encodeNat v ≠ []
    cases encodeNat u <;> simp [delimit]
  have hc' := hc (es.map bitEncode) hne
  have hr' := hr (List.replicate n [true]) (by simp)
  rw [constraint_indexed, List.length_map] at hc'
  change c (bitEncode es) = _ at hc'
  rw [reward_indexed, List.length_replicate] at hr'
  have hy : cliqueToDensest (encodeKG k n bs) = delimit (encodeNat n) ++
      (delimit (bitEncode es) ++ (delimit (encodeNat k) ++ encodeNat (k.choose 2))) := by
    simp only [cliqueToDensest, decodeKG_encodeKG, h, ↓reduceIte]
    rfl
  rw [maxCutWord, hy]
  have hd : (delimit (encodeNat n)).isEmpty = false := by cases encodeNat n <;> rfl
  simp only [List.isEmpty_append, hd, Bool.false_and, Bool.false_eq_true, ite_false]
  simp only [firstFrame_delimit, afterFrame_delimit, vertexFrames_eq, hr', hc', decode_encodeNat]
  change delimit (encodeNat (4 * (n + es.length + 1))) ++
    (delimit (bitEncode ((List.range n).flatMap vertexEdges) ++
      bitEncode (es.zipIdx.flatMap fun p => constraintEdges p.1 p.2)) ++
      encodeNat (n + k + 4 * es.length)) =
    delimit (encodeNat (4 * (n + es.length + 1))) ++
      (delimit (bitEncode (graphEdges n es)) ++ encodeNat (n + k + 4 * es.length))
  rw [graphEdges, encodeEdges_append]

/-! ## Preservation of the decision -/

open Cslib.Complexity.DensestKSubgraph.Internal (markedEdges)

private theorem edges_spec {n : ℕ} {bs : Bits} (hlen : bs.length = (pairs n).length) :
    (edgesOfBits n bs).Nodup ∧
      (∀ e ∈ edgesOfBits n bs, e.1 < e.2 ∧ e.2 < n) ∧
      ∀ u v, u < v → v < n → ((u, v) ∈ edgesOfBits n bs ↔ adjBits n bs u v = true) := by
  let zs := (pairs n).zip bs
  have hk : zs.map Prod.fst = pairs n := List.map_fst_zip hlen.ge
  have hs : edgesOfBits n bs = (zs.filter Prod.snd).map Prod.fst := by
    simp only [edgesOfBits, markedEdges, ← List.filterMap_eq_filter, List.map_filterMap]
    apply congrArg (fun f => zs.filterMap f)
    funext p
    obtain ⟨e, b⟩ := p
    cases b <;> rfl
  rw [hs]
  have hd : (zs.map Prod.fst).Nodup := hk ▸ pairs_nodup n
  refine ⟨hd.sublist (List.filter_sublist.map _), ?_, ?_⟩
  · intro e he
    have hp : e ∈ zs.map Prod.fst := (List.filter_sublist.map Prod.fst).subset he
    rw [hk] at hp
    obtain ⟨u, v⟩ := e
    exact mem_pairs.mp hp
  · intro u v huv hv
    have hp : (u, v) ∈ zs.map Prod.fst := hk.symm ▸ mem_pairs.mpr ⟨huv, hv⟩
    obtain ⟨⟨⟨u', v'⟩, b⟩, hz, h⟩ := List.mem_map.mp hp
    obtain ⟨hu, hv'⟩ := Prod.mk.inj h
    subst u'
    subst v'
    have hl : adjBits n bs u v = b := by
      unfold adjBits
      rw [min_eq_left huv.le, max_eq_right huv.le, List.lookup_eq_some_of_mem_of_nodup hd hz]
      rfl
    rw [hl]
    constructor
    · intro h
      obtain ⟨⟨a, c⟩, ha, rfl⟩ := List.mem_map.mp h
      obtain ⟨ha, hc⟩ := List.mem_filter.mp ha
      exact (Option.some.inj ((List.lookup_eq_some_of_mem_of_nodup hd hz).symm.trans
        (List.lookup_eq_some_of_mem_of_nodup hd ha))).trans hc
    · intro h
      exact List.mem_map.mpr ⟨((u, v), b), List.mem_filter.mpr ⟨hz, h⟩, rfl⟩

private theorem independent_iff {n k : ℕ} {bs : Bits} (hlen : bs.length = (pairs n).length) :
    (∃ s, (toGraph n bs).IsNIndepSet k s) ↔
      ∃ s : Finset ℕ, s ⊆ Finset.range n ∧ s.card = k ∧
        ∀ e ∈ edgesOfBits n bs, ¬ (e.1 ∈ s ∧ e.2 ∈ s) := by
  obtain ⟨-, hb, ha⟩ := edges_spec hlen
  let emb : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  constructor
  · rintro ⟨s, h⟩
    refine ⟨s.map emb, ?_, by simpa using h.card_eq, ?_⟩
    · intro v hv
      obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hv
      exact Finset.mem_range.mpr u.isLt
    · rintro ⟨u, v⟩ he ⟨hu, hv⟩
      obtain ⟨a, ha', rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨b, hb', rfl⟩ := Finset.mem_map.mp hv
      have hab := (hb _ he).1
      have hne : a ≠ b := fun h => hab.ne (congrArg Fin.val h)
      exact h.isIndepSet ha' hb' hne ⟨hne, (ha _ _ hab b.isLt).mp he⟩
  · rintro ⟨s, hs, hk, hind⟩
    let t := Finset.univ.filter (fun v : Fin n => v.val ∈ s)
    have hm : t.map emb = s := by
      ext v
      constructor
      · intro hv
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hv
        exact (Finset.mem_filter.mp ha).2
      · intro hv
        exact Finset.mem_map.mpr ⟨⟨v, Finset.mem_range.mp (hs hv)⟩, by simp [t, hv], rfl⟩
    refine ⟨t, ⟨?_, by rw [← hm, Finset.card_map] at hk; exact hk⟩⟩
    intro a ha' b hb' hne hadj
    have hsa := (Finset.mem_filter.mp ha').2
    have hsb := (Finset.mem_filter.mp hb').2
    have hne' : a.val ≠ b.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · exact hind _ ((ha _ _ hlt b.isLt).mpr hadj.2) ⟨hsa, hsb⟩
    · exact hind _ ((ha _ _ hlt a.isLt).mpr hadj.symm.2) ⟨hsb, hsa⟩

private theorem indSet_reduces : PolyManyOneRed indSetDec maxCutDec := by
  classical
  obtain ⟨r, hpr, hr⟩ := indexedEmitter polyEmitReward
  obtain ⟨c, hpc, hc⟩ := indexedEmitter polyEmitConstraint
  refine ⟨fun x => maxCutWord x r c, polyMaxCutWord hpr hpc, ?_⟩
  intro x
  change indSetDec x = maxCutDec (maxCutWord x r c)
  have hreject : maxCutDec [] = false := rfl
  cases hx : decodeKG x with
  | none =>
    simp only [indSetDec, kgDec_of_decodeKG_eq_none hx, maxCutWord, cliqueToDensest, hx]
    exact hreject.symm
  | some a =>
    obtain ⟨k, n, bs⟩ := a
    rw [decodeKG_eq_some_iff] at hx
    subst x
    apply Bool.eq_iff_iff.mpr
    rw [indSetDec, kgDec_encodeKG_eq_true]
    by_cases h : bs.length = (pairs n).length
    · obtain ⟨hnd, hb, -⟩ := edges_spec h
      simp only [word_of_valid hr hc h, maxCutDec, bitDecode_bitEncode, decide_eq_true_eq,
        instance_wellFormed hnd hb, h, true_and, feasible_iff hnd hb]
      exact independent_iff h
    · simp [h, maxCutWord, cliqueToDensest, hreject]

/-- **SAT reduces to MAXIMUM CUT.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), MAXIMUM CUT. -/
public theorem satDec_polyManyOneRed_maxCut :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maxCutDec :=
  satDec_polyManyOneRed_cliqueDec.trans (cliqueDec_polyManyOneRed_indSetDec.trans indSet_reduces)

end MetaMathlibExt.Complexity.NPComplete.MaxCut
