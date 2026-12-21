/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CyclicOrderingDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# A polynomial-time reduction from SAT to CYCLIC ORDERING

The reduction first maps SAT to graph 3-coloring. Three anchors divide a cyclic order into
three color intervals. For each edge, three auxiliary points can satisfy the prescribed
triples exactly when the endpoints lie in different intervals. A polynomial-time scan of
the encoded graph emits the triples.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CyclicOrdering

open Cslib.Complexity.Karp

private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Bits := List Bool

private def cyclic (a b c : ℕ) : Prop :=
  (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)

/-- The triples of one edge, with anchors `0, a, b`, endpoints `x, y` and new points `p, q, z`. -/
private def gadget {α : Type} (o a b x y p q z : α) : List (α × α × α) :=
  [(o, a, z), (o, x, p), (o, y, q), (a, b, p), (a, b, q), (b, q, x), (b, p, y),
    (b, p, z), (b, q, z), (x, p, y), (x, y, q), (x, p, z), (y, q, z)]

private theorem gadget_map {α β : Type} (f : α → β) (o a b x y p q z : α) :
    (gadget o a b x y p q z).map (fun t => (f t.1, f t.2.1, f t.2.2)) =
      gadget (f o) (f a) (f b) (f x) (f y) (f p) (f q) (f z) := rfl

private def gap (a b x : ℕ) : Fin 3 := if x < a then 0 else if x < b then 1 else 2

private theorem gadget_sound {a b x y p q z : ℕ}
    (hab : a < b)
    (h : ∀ t ∈ gadget 0 a b x y p q z, cyclic t.1 t.2.1 t.2.2) :
    gap a b x ≠ gap a b y := by
  simp only [gadget, List.forall_mem_cons] at h
  obtain ⟨hz, hxp, hyq, hap, haq, hqx, hpy, hpz, hqz, hxy, hyx, hxz, hyz⟩ := h
  simp only [cyclic] at hz hxp hyq hap haq hqx hpy hpz hqz hxy hyx hxz hyz
  have haz : a < z := by omega
  have hxp' : x < p := by omega
  have hyq' : y < q := by omega
  have hp : p < a ∨ b < p := by omega
  have hq : q < a ∨ b < q := by omega
  clear hz hxp hyq hap haq
  unfold gap
  intro he
  split_ifs at he <;> omega

private def vertexSlot (c : Fin 3) : ℕ := 10 * c.val + 5

private def extraSlots (c d : Fin 3) : ℕ × ℕ × ℕ :=
  if c = 0 ∧ d = 1 then (6, 26, 11)
  else if c = 1 ∧ d = 0 then (26, 6, 11)
  else if d = 2 then (21, 26, 27)
  else (26, 21, 27)

private theorem gadget_complete (c d : Fin 3) (h : c ≠ d) :
    ∀ t ∈ gadget 0 10 20 (vertexSlot c) (vertexSlot d) (extraSlots c d).1
      (extraSlots c d).2.1 (extraSlots c d).2.2, cyclic t.1 t.2.1 t.2.2 := by
  fin_cases c <;> fin_cases d <;>
    simp [extraSlots, vertexSlot, gadget, cyclic] at h ⊢

private def vertex (u : ℕ) : ℕ := 4 * (u + 1)

private def pairIndex (u v : ℕ) : ℕ := (u + v) ^ 2 + u

private theorem pairIndex_injective : Function.Injective (fun e : ℕ × ℕ => pairIndex e.1 e.2) := by
  rintro ⟨u, v⟩ ⟨u', v'⟩ h
  have strict {i j k l : ℕ} (h : i + j < k + l) :
      pairIndex i j < pairIndex k l := by
    have hs : (i + j + 1) ^ 2 ≤ (k + l) ^ 2 := Nat.pow_le_pow_left (by omega) _
    unfold pairIndex
    nlinarith
  have hs : u + v = u' + v' := by
    rcases lt_trichotomy (u + v) (u' + v') with hl | he | hg
    · exact (Nat.ne_of_lt (strict hl) h).elim
    · exact he
    · exact (Nat.ne_of_lt (strict hg) h.symm).elim
  simp only [pairIndex, hs, Nat.add_left_cancel_iff] at h
  exact Prod.ext h (by omega)

private def aux (u v j : ℕ) : ℕ := vertex (pairIndex u v + 1) + j

private theorem aux_injective {u v u' v' j j' : ℕ}
    (hj : j < 4) (hj' : j' < 4) (h : aux u v j = aux u' v' j') :
    u = u' ∧ v = v' ∧ j = j' := by
  unfold aux vertex at h
  have he : pairIndex u v = pairIndex u' v' := by omega
  have hp : (u, v) = (u', v') := pairIndex_injective he
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp, by omega⟩

private def cell (e : ℕ × ℕ) : List Triple :=
  gadget 0 1 2 (vertex e.1) (vertex e.2) (aux e.1 e.2 1) (aux e.1 e.2 2) (aux e.1 e.2 3)

private def size (m : ℕ) : ℕ := 4 * ((2 * m) ^ 2 + m + 3)

private def target (m : ℕ) (es : List (ℕ × ℕ)) : CyclicOrderingInstance :=
  (size m, (0, 1, 2) :: es.flatMap cell)

private theorem anchor_lt (m : ℕ) : 2 < size m := by simp only [size]; omega

private theorem vertex_lt {u m : ℕ} (h : u < m) : vertex u < size m := by
  unfold vertex size
  omega

private theorem aux_lt {u v m j : ℕ} (hu : u < m) (hv : v < m) (hj : j < 4) :
    aux u v j < size m := by
  have hs : (u + v) ^ 2 ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left (by omega) _
  unfold aux vertex pairIndex size
  omega

private theorem wellFormed_target {m : ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ e ∈ es, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2) : WellFormed (target m es) := by
  intro t ht
  simp only [target, List.mem_cons, List.mem_flatMap] at ht
  change t.1 < size m ∧ t.2.1 < size m ∧ t.2.2 < size m ∧
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  have hz := anchor_lt m
  rcases ht with rfl | ⟨⟨u, v⟩, he, ht⟩
  · exact ⟨Nat.zero_lt_of_lt hz, Nat.lt_trans (by decide : 1 < 2) hz, hz,
      by decide, by decide, by decide⟩
  · obtain ⟨hu, hv, huv⟩ := h _ he
    have hx : vertex u < size m := vertex_lt hu
    have hy : vertex v < size m := vertex_lt hv
    have h₁ : aux u v 1 < size m := aux_lt hu hv (by decide)
    have h₂ : aux u v 2 < size m := aux_lt hu hv (by decide)
    have h₃ : aux u v 3 < size m := aux_lt hu hv (by decide)
    simp only [cell, gadget, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at * <;> simp only [aux, vertex] at * <;> omega

private def cut (n r x : ℕ) : ℕ := if r ≤ x then x - r else x + n - r

private theorem cyclic_cut {n r x y z : ℕ} (hr : r < n)
    (hx : x < n) (hy : y < n) (hz : z < n) :
    cyclic (cut n r x) (cut n r y) (cut n r z) ↔ cyclic x y z := by
  unfold cyclic cut
  split_ifs <;> omega

private theorem solution_of_coloring {m : ℕ} {es : List (ℕ × ℕ)}
    (c : ℕ → Fin 3) (hc : ColProper c es) : CyclicOrderingFeasible (target m es) := by
  classical
  let slot (i : ℕ) : ℕ :=
    if i < 3 then 10 * i
    else if i % 4 = 0 then vertexSlot (c (i / 4 - 1))
    else if h : ∃ e : ℕ × ℕ, i = aux e.1 e.2 (i % 4) then
      let a := extraSlots (c h.choose.1) (c h.choose.2)
      if i % 4 = 1 then a.1 else if i % 4 = 2 then a.2.1 else a.2.2
    else 0
  have ha (i : ℕ) (hi : i < 3) : slot i = 10 * i := by simp [slot, hi]
  have hv (u : ℕ) : slot (vertex u) = vertexSlot (c u) := by
    have h : ¬ vertex u < 3 := by unfold vertex; omega
    have hm : vertex u % 4 = 0 := by unfold vertex; omega
    have hd : vertex u / 4 - 1 = u := by unfold vertex; omega
    simp [slot, h, hm, hd]
  have haux (u v j : ℕ) (hj : 0 < j) (hj' : j < 4) :
      slot (aux u v j) =
        let a := extraSlots (c u) (c v)
        if j = 1 then a.1 else if j = 2 then a.2.1 else a.2.2 := by
    have hh : ¬ aux u v j < 3 := by unfold aux vertex; omega
    have hm : aux u v j % 4 = j := by unfold aux vertex; omega
    have he : ∃ e : ℕ × ℕ, aux u v j = aux e.1 e.2 j := ⟨(u, v), rfl⟩
    obtain ⟨h₁, h₂, -⟩ := aux_injective hj' hj' he.choose_spec
    have hk : he.choose = (u, v) := Prod.ext h₁.symm h₂.symm
    simp only [slot, ite_eq_right hh, hm, ite_eq_right (Nat.ne_of_gt hj), dite_eq_left he, hk]
  let rank (i : Fin (size m)) : ℕ := slot i * size m + i.val
  have hr (i : Fin (size m)) : rank i % size m = i.val := by
    simp [rank, Nat.add_mod, Nat.mod_eq_of_lt i.isLt]
  have inj : Function.Injective rank := by
    intro i j h
    apply Fin.ext
    rw [← hr i, ← hr j, h]
  have lt_rank {i j : Fin (size m)} (h : slot i < slot j) : rank i < rank j := by
    have hmul := Nat.mul_le_mul_right (size m) (Nat.succ_le_of_lt h)
    simp only [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at hmul
    have hi := i.isLt
    unfold rank
    omega
  let image := Finset.univ.image rank
  have hcard : image.card = size m := by simp [image, Finset.card_image_of_injective _ inj]
  let e := image.orderIsoOfFin hcard
  let f (i : Fin (size m)) := e.symm ⟨rank i, Finset.mem_image_of_mem rank (Finset.mem_univ i)⟩
  have hf {i j : Fin (size m)} (h : slot i < slot j) : f i < f j :=
    e.symm.lt_iff_lt.mpr (lt_rank h)
  refine ⟨f, fun _ _ h => inj (congrArg Subtype.val (e.symm.injective h)), ?_⟩
  intro x y z ht
  have hs : cyclic (slot x) (slot y) (slot z) := by
    simp only [target, List.mem_cons, List.mem_flatMap] at ht
    rcases ht with ht | ⟨⟨u, v⟩, he, ht⟩
    · simp only [Prod.mk.injEq] at ht
      obtain ⟨hx, hy, hz⟩ := ht
      rw [hx, hy, hz, ha 0 (by decide), ha 1 (by decide), ha 2 (by decide)]
      simp [cyclic]
    · have hm : (slot x, slot y, slot z) ∈
          (cell (u, v)).map (fun t => (slot t.1, slot t.2.1, slot t.2.2)) :=
        List.mem_map.mpr ⟨_, ht, rfl⟩
      rw [cell, gadget_map, ha 0 (by decide), ha 1 (by decide), ha 2 (by decide), hv, hv,
        haux u v 1 (by decide) (by decide), haux u v 2 (by decide) (by decide),
        haux u v 3 (by decide) (by decide)] at hm
      exact gadget_complete (c u) (c v) (hc (u, v) he) _ hm
  rcases hs with h | h | h
  · exact Or.inl ⟨hf h.1, hf h.2⟩
  · exact Or.inr (Or.inl ⟨hf h.1, hf h.2⟩)
  · exact Or.inr (Or.inr ⟨hf h.1, hf h.2⟩)

private theorem coloring_of_solution {m : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2)
    (h : CyclicOrderingFeasible (target m es)) : ∃ c, ColProper c es := by
  rcases h with ⟨f, -, hf⟩
  let n := (target m es).1
  have hn : 0 < n := Nat.zero_lt_of_lt (anchor_lt m)
  let zero : Fin n := ⟨0, hn⟩
  let rank (i : ℕ) := cut n (f zero).val (f ⟨i % n, Nat.mod_lt _ hn⟩).val
  have hr (i : ℕ) (hi : i < n) : rank i = cut n (f zero).val (f ⟨i, hi⟩).val := by
    simp [rank, Nat.mod_eq_of_lt hi]
  have hz : rank 0 = 0 := by
    rw [hr 0 hn]
    change cut n (f zero).val (f zero).val = 0
    simp [cut]
  have hw := wellFormed_target hb
  have hs (t : Triple) (ht : t ∈ (target m es).2) :
      cyclic (rank t.1) (rank t.2.1) (rank t.2.2) := by
    obtain ⟨ha, hb, hc, -⟩ := hw t ht
    rw [hr _ ha, hr _ hb, hr _ hc]
    exact (cyclic_cut (f zero).isLt (f _).isLt (f _).isLt (f _).isLt).mpr
      (hf ⟨_, ha⟩ ⟨_, hb⟩ ⟨_, hc⟩ ht)
  have h₀ := hs (0, 1, 2) (by simp [target])
  change cyclic (rank 0) (rank 1) (rank 2) at h₀
  rw [hz] at h₀
  have hab : rank 1 < rank 2 := by unfold cyclic at h₀; omega
  refine ⟨fun u => gap (rank 1) (rank 2) (rank (vertex u)), ?_⟩
  rintro ⟨u, v⟩ he
  apply gadget_sound (p := rank (aux u v 1)) (q := rank (aux u v 2))
    (z := rank (aux u v 3)) hab
  intro t ht
  have hm : t ∈ (cell (u, v)).map (fun s => (rank s.1, rank s.2.1, rank s.2.2)) := by
    rw [cell, gadget_map, hz]
    exact ht
  obtain ⟨s, hmem, rfl⟩ := List.mem_map.mp hm
  exact hs s (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, he, hmem⟩))

/-! ### Polynomial-time encoding -/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory Computability
open Cslib.Complexity (isPolyTime_id)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)

private theorem polyFlatMap (f : Bool → Bits) :
    IsPolyTime (List.flatMap f : Bits → Bits) := by
  have eq_scan (s : Bits) : scan (fun (_ : Unit) b => ((), f b)) (fun _ => []) () s =
      s.flatMap f := by
    induction s with
    | nil => rfl
    | cons b s ih => simp [scan, ih]
  rw [← funext eq_scan]
  exact polyScan (fun (_ : Unit) b => ((), f b)) (fun _ => []) ()

private theorem polyNatLength : IsPolyTime (fun x : Bits => bitEncode x.length) := by
  let f (x : Bits) := x.flatMap fun _ => delimit (bitEncode (1 : ℕ))
  have hf (x : Bits) : f x = bitEncode (List.replicate x.length (1 : ℕ)) := by
    induction x with
    | nil => rfl
    | cons b x ih =>
      simp only [f, List.flatMap_cons, List.length_cons, List.replicate_succ, bitEncode_cons] at *
      rw [ih]
  have h := (polyFlatMap (fun _ => delimit (bitEncode (1 : ℕ)))).comp
    (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame)
  convert h using 2 with x
  change bitEncode x.length = firstFrame (Partition.reduceToSubsetSum (f x))
  rw [hf]
  simp [Partition.reduceToSubsetSum, encodeSS, BinaryNatEncoding.bitEncode_nat,
    List.sum_replicate]

private theorem polyVertex {f : Bits → Bits} (h : IsPolyTime f) :
    IsPolyTime (fun x => bitEncode (vertex (f x).length)) := by
  have hp := (h.comp (polySize (Polynomial.C 4 * Polynomial.X + Polynomial.C 4))).comp
    polyNatLength
  simpa [Function.comp_def, vertex, Nat.mul_add] using hp

private theorem polyAux {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) (j : ℕ) :
    IsPolyTime (fun x => bitEncode (aux (f x).length (g x).length j)) := by
  have hsq := (polyAppend hf hg).comp (polySize (Polynomial.X ^ 2))
  have hadd := polyAppend hsq hf
  have h := (hadd.comp (polySize (Polynomial.C 4 * Polynomial.X + Polynomial.C (8 + j)))).comp
    polyNatLength
  simpa [Function.comp_def, aux, vertex, pairIndex, Nat.mul_add, Nat.add_assoc] using h

private theorem polyEncodePattern {α : Type} (table : List (α × α × α))
    {f : Bits → α → ℕ} (h : ∀ k, IsPolyTime fun s => bitEncode (f s k)) :
    IsPolyTime fun s => bitEncode (table.map fun (a, b, c) => (f s a, f s b, f s c)) := by
  induction table with
  | nil => exact polyConst _
  | cons t table ih =>
    rcases t with ⟨a, b, c⟩
    exact polyPack (polyPack (h a) (polyPack (h b) (h c))) ih

private def chunk (s : Bits) : Bits :=
  bitEncode (cell ((firstFrame s).length, (firstFrame (afterFrame s)).length))

private theorem polyChunk : IsPolyTime chunk := by
  let f (s : Bits) (k : Fin 8) : ℕ :=
    let u := (firstFrame s).length
    let v := (firstFrame (afterFrame s)).length
    (![0, 1, 2, vertex u, vertex v, aux u v 1, aux u v 2, aux u v 3] : Fin 8 → ℕ) k
  have h (k : Fin 8) : IsPolyTime fun s => bitEncode (f s k) := by
    have hu := polyFirstFrame
    have hv := polyAfterFrame.comp polyFirstFrame
    fin_cases k
    · exact polyConst (bitEncode (0 : ℕ))
    · exact polyConst (bitEncode (1 : ℕ))
    · exact polyConst (bitEncode (2 : ℕ))
    · exact polyVertex hu
    · exact polyVertex hv
    · exact polyAux hu hv 1
    · exact polyAux hu hv 2
    · exact polyAux hu hv 3
  exact polyEncodePattern (gadget (0 : Fin 8) 1 2 3 4 5 6 7) h

private def edgeFrames : List (ℕ × ℕ) → Bits
  | [] => []
  | (u, v) :: es => delimit (List.replicate u true) ++
      (delimit (List.replicate v true) ++ edgeFrames es)

private def frameUnary : Bits → Bits :=
  List.flatMap fun b => if b then [true, true] else [false]

private theorem frameUnary_count (n : ℕ) (rest : Bits) :
    frameUnary (List.replicate n true ++ false :: rest) =
      delimit (List.replicate n true) ++ frameUnary rest := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [List.replicate_succ, List.cons_append, frameUnary, List.flatMap_cons,
      ite_true, delimit, List.nil_append] using congrArg (fun t => true :: true :: t) ih

private theorem frameUnary_graph (n : ℕ) (es : List (ℕ × ℕ)) :
    afterFrame (frameUnary (encodeE n es)) = edgeFrames es := by
  unfold encodeE
  rw [frameUnary_count, afterFrame_delimit]
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨u, v⟩
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
    rw [frameUnary_count, frameUnary_count, ih, edgeFrames]

/-- The iteration keeps the pending frames, a reserve sized by their length, and the output. -/
private def tape (q : Polynomial ℕ) (pending out : Bits) : Bits :=
  let reserve := pending.length * q.eval pending.length
  delimit pending ++ (delimit (List.replicate reserve false) ++ out)

private theorem polyTape (q : Polynomial ℕ) {p o : Bits → Bits}
    (hp : IsPolyTime p) (ho : IsPolyTime o) : IsPolyTime fun s => tape q (p s) (o s) := by
  have hr := hp.comp (polySize (Polynomial.X * q))
  simpa only [tape, Function.comp_def, Polynomial.eval_mul, Polynomial.eval_X] using
    polyPack hp (polyPack hr ho)

private def nextTape (q : Polynomial ℕ) (s : Bits) : Bits :=
  let p := firstFrame s
  tape q (afterFrame (afterFrame p)) (afterFrame (afterFrame s) ++ chunk p)

private def next (q : Polynomial ℕ) (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s else
    if (nextTape q s).length ≤ s.length then nextTape q s else s

private theorem polyNext (q : Polynomial ℕ) : IsPolyTime (next q) := by
  have hd := polyAfterFrame.comp polyAfterFrame
  have ha : IsPolyTime (nextTape q) :=
    polyTape q (polyFirstFrame.comp hd) (polyAppend hd (polyFirstFrame.comp polyChunk))
  have ht := (polyPair isPolyTime_id ha).comp polyLengthLe
  have h := polyIte (polyFirstFrame.comp polyIsEmpty) isPolyTime_id (polyIte ht ha isPolyTime_id)
  convert h using 2 with s
  simp only [next, Function.comp_apply, id_eq, decide_eq_true_eq]

private theorem next_length (q : Polynomial ℕ) (s : Bits) :
    (bitEncode (next q s)).length ≤ (bitEncode s).length + 0 := by
  rw [length_bitEncode_bits, length_bitEncode_bits]
  unfold next
  split_ifs <;> omega

private theorem next_edge {q : Polynomial ℕ}
    (hq : ∀ p, (chunk p).length ≤ q.eval p.length)
    (u v : ℕ) (es : List (ℕ × ℕ)) (out : Bits) :
    next q (tape q (edgeFrames ((u, v) :: es)) out) =
      tape q (edgeFrames es) (out ++ bitEncode (cell (u, v))) := by
  let pending := edgeFrames ((u, v) :: es)
  let rest := edgeFrames es
  have hlt : rest.length + 1 ≤ pending.length := by
    simp only [pending, rest, edgeFrames, List.length_append, length_delimit,
      List.length_replicate]
    omega
  have hreserve : rest.length * q.eval rest.length + (chunk pending).length ≤
      pending.length * q.eval pending.length := by
    have hm := TM2Composition.eval_mono q (Nat.le_of_succ_le hlt)
    have h₁ := Nat.mul_le_mul_left rest.length hm
    have h₂ := Nat.mul_le_mul_right (q.eval pending.length) hlt
    rw [Nat.add_mul, one_mul] at h₂
    have h₃ := hq pending
    omega
  have hchunk : chunk pending = bitEncode (cell (u, v)) := by simp [pending, edgeFrames, chunk]
  have he : nextTape q (tape q pending out) = tape q rest (out ++ chunk pending) := by
    simp [nextTape, tape, pending, rest, edgeFrames]
  have hn : pending.isEmpty = false := by
    cases h : pending with
    | nil => simp [h] at hlt
    | cons => rfl
  have hs : (tape q rest (out ++ chunk pending)).length ≤ (tape q pending out).length := by
    simp only [tape, List.length_append, length_delimit, List.length_replicate]
    omega
  change next q (tape q pending out) = _
  have hp : firstFrame (tape q pending out) = pending := by simp [tape]
  rw [next, hp, hn]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [he, ite_eq_left hs, hchunk]

private theorem iterate_edges {q : Polynomial ℕ}
    (hq : ∀ p, (chunk p).length ≤ q.eval p.length)
    (es : List (ℕ × ℕ)) (out : Bits) (k : ℕ) (hk : es.length ≤ k) :
    (next q)^[k] (tape q (edgeFrames es) out) =
      tape q [] (out ++ bitEncode (es.flatMap cell)) := by
  induction es generalizing out k with
  | nil =>
    simpa only [List.flatMap_nil, edgeFrames, bitEncode_eq_flatMap, List.append_nil] using
      Function.iterate_fixed (f := next q) (by simp [next, tape] :
        next q (tape q [] out) = tape q [] out) k
  | cons e es ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rcases e with ⟨u, v⟩
      rw [Function.iterate_succ_apply, next_edge hq, ih _ _ (by simpa using hk)]
      simp only [List.flatMap_cons, bitEncode_eq_flatMap, List.flatMap_append, List.append_assoc]

private theorem edges_le_frames (es : List (ℕ × ℕ)) : es.length ≤ (edgeFrames es).length := by
  induction es with
  | nil => simp [edgeFrames]
  | cons e es ih =>
    rcases e with ⟨u, v⟩
    simp only [edgeFrames, List.length_cons, List.length_append, length_delimit]
    omega

private theorem polyCyclicOutput : ∃ convert : Bits → Bits, IsPolyTime convert ∧
    ∀ n es, convert (encodeE n es) = bitEncode (target (encodeE n es).length es) := by
  obtain ⟨q, hq⟩ := polyChunk.length_bound
  let initial := bitEncode ([(0, 1, 2)] : List Triple)
  let init (s : Bits) := tape q (afterFrame (frameUnary s)) initial
  let emit (s : Bits) :=
    afterFrame (afterFrame ((next q)^[(bitEncode (init s)).length + 1] (init s)))
  have hinit : IsPolyTime init :=
    polyTape q ((polyFlatMap _).comp polyAfterFrame) (polyConst initial)
  have hemit : IsPolyTime emit :=
    (hinit.comp ((polyNext q).iterate 0 (next_length q))).comp (polyAfterFrame.comp polyAfterFrame)
  have hsize : IsPolyTime fun s : Bits => bitEncode (size s.length) := by
    have h := (polySize (Polynomial.C 16 * Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X +
      Polynomial.C 12)).comp polyNatLength
    convert h using 2 with s
    simp only [Function.comp_apply, List.length_replicate, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, size]
    congr 1
    ring
  refine ⟨fun s => delimit (bitEncode (size s.length)) ++ emit s, polyPack hsize hemit, ?_⟩
  intro n es
  have hi : init (encodeE n es) = tape q (edgeFrames es) initial := by simp [init, frameUnary_graph]
  have hk : es.length ≤ (bitEncode (init (encodeE n es))).length + 1 := by
    have h := edges_le_frames es
    rw [hi, length_bitEncode_bits]
    simp only [tape, List.length_append, length_delimit]
    omega
  change delimit (bitEncode (size (encodeE n es).length)) ++ emit (encodeE n es) = _
  dsimp only [emit]
  rw [hi, iterate_edges hq _ _ _ (by simpa only [hi] using hk)]
  change _ = delimit (bitEncode (size (encodeE n es).length)) ++
    bitEncode ((0, 1, 2) :: es.flatMap cell)
  simp [tape, initial, bitEncode_eq_flatMap]

/-- **SAT reduces to CYCLIC ORDERING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [MS2]; Galil and Megiddo (1977).
-/
public theorem satDec_polyManyOneRed_cyclicOrdering :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec cyclicOrderingDec := by
  classical
  obtain ⟨convert, hp, hgraph⟩ := polyCyclicOutput
  refine ⟨convert ∘ reduceCol, isPolyTime_reduceCol.comp hp, fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply]
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hlen : n ≤ (encodeE n es).length := by simp [encodeE]
  have hb' : ∀ e ∈ es, e.1 < (encodeE n es).length ∧ e.2 < (encodeE n es).length ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hb e he).1.trans_le hlen, (hb e he).2.1.trans_le hlen, (hb e he).2.2⟩
  apply Bool.eq_iff_iff.mpr
  rw [hx, hgraph, col3Dec_encodeE_eq_true, cyclicOrderingDec, bitDecode_bitEncode,
    decide_eq_true_eq, colorable_iff_exists_colProper hb]
  exact ⟨fun ⟨_, c, hc⟩ => ⟨wellFormed_target hb', solution_of_coloring c hc⟩,
    fun h => ⟨fun e he => ⟨(hb e he).1, (hb e he).2.1⟩, coloring_of_solution hb' h.2⟩⟩

end MetaMathlibExt.Complexity.NPComplete.CyclicOrdering
