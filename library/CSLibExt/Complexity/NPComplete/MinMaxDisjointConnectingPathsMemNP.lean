/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinMaxDisjointConnectingPathsDefs
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck

/-!
# MINIMUM MAXIMUM DISJOINT CONNECTING PATHS belongs to NP

A certificate lists the internal vertices of each path, with the remaining length at each
vertex and the total length at the start. The verifier compares consecutive records, using
both orientations of each input edge. A common list of indices lets it check for duplicate
vertices and duplicate edges. The indices need only cover the explicit lists, not the vertex
set: even a very large graph with many isolated vertices has short certificates.

`read_chain` and `write_chain` relate the records to walks in the input graph. The endpoints
are implicit: the verifier prepends the source and total length to one copy of the records
and appends the target and zero to another, then scans the two copies in lockstep. In
particular an empty list of internal vertices still requires an edge. `apart` compares only
vertex names, not the recorded lengths, both for disjointness and for distinctness.

`check_iff` interprets the raw checks on any decodable strings. `polyVerify` uses loops over
frames and the binary addition check `MaximumWeightConnectedSubgraph.polyNatAdd`. The witness
bound uses the number of listed edges for path lengths in edges, and the bit sizes of the
vertex count and the weight bound for individual records.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinMaxDisjointConnectingPaths

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MathlibExt.Combinatorics.SimpleGraph.MengerVertexWanted
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise natLtRaw natLtRaw_eq)
open MaximumWeightConnectedSubgraph (frames_of_decode length_encode_list_le polyNatAdd
  size_decodeNat_le)

private abbrev Input := MinMaxDisjointConnectingPathsInstance
private abbrev Edge := ℕ × ℕ × ℕ
private abbrev Row := ℕ × ℕ
private abbrev Route := ℕ × List Row
private abbrev Cert := ℕ × List ℕ × Route × Route

private def ends (e : Edge) := (e.1, e.2.1)

private def Step (E : List Edge) (a b : Row) : Prop :=
  ∃ e ∈ E, s(a.1, b.1) = s(e.1, e.2.1) ∧ e.2.2 + b.2 = a.2

private def vertices (r : Route) := r.2.map Prod.fst

private def Valid (i : Input) (r : Route) : Prop :=
  r.1 ≤ i.2.2.2.2 ∧ (vertices r).Nodup ∧ i.2.2.1 ∉ vertices r ∧
    i.2.2.2.1 ∉ vertices r ∧
    ((i.2.2.1, r.1) :: r.2 ++ [(i.2.2.2.1, 0)]).IsChain (Step i.2.1)

/-! ### Reading the length from the input edge list -/

variable {i : Input} {u v t : Fin i.1}

private theorem adj_entry (h : (Graph i).Adj u v) :
    ∃ e ∈ i.2.1, s(u.val, v.val) = s(e.1, e.2.1) := by
  rcases h.2 with h | h
  · obtain ⟨e, he, h⟩ := List.mem_map.mp h
    exact ⟨e, he, Sym2.eq_iff.mpr (.inl (Prod.mk.inj h.symm))⟩
  · obtain ⟨e, he, h⟩ := List.mem_map.mp h
    exact ⟨e, he, Sym2.eq_iff.mpr (.inr (Prod.mk.inj h.symm).symm)⟩

private theorem cost_entry (hw : WellFormed i) {e : Edge} (he : e ∈ i.2.1)
    (h : s(u.val, v.val) = s(e.1, e.2.1)) : edgeLength i s(u, v) = e.2.2 := by
  let f := fun d : Edge => decide (s(u.val, v.val) = s(d.1, d.2.1))
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp
    ((List.find?_isSome (p := f)).mpr ⟨e, he, decide_eq_true h⟩)
  have hm := List.mem_of_find?_eq_some hd
  have hfd := List.find?_some hd
  have eq : s(e.1, e.2.1) = s(d.1, d.2.1) := h.symm.trans (of_decide_eq_true hfd)
  have ed : e = d := by
    rcases Sym2.eq_iff.mp eq with h | h
    · exact List.inj_on_of_nodup_map hw.1.1 he hm (Prod.ext h.1 h.2)
    · exact ((hw.1.2 e he).2.2.2 (List.mem_map.mpr ⟨d, hm, Prod.ext h.2.symm h.1.symm⟩)).elim
  subst d
  change ((i.2.1.find? f).map _).getD 0 = _
  rw [hd]
  rfl

private theorem read_step (hw : WellFormed i) {a b c : ℕ} (h : Step i.2.1 (u.val, a) (b, c)) :
    ∃ hb : b < i.1, (Graph i).Adj u ⟨b, hb⟩ ∧ edgeLength i s(u, ⟨b, hb⟩) + c = a := by
  obtain ⟨e, he, h, hc⟩ := h
  obtain ⟨hx, hy, hn, -⟩ := hw.1.2 e he
  have hb : b < i.1 := by
    rcases Sym2.eq_iff.mp h with h | h
    · exact h.2.trans_lt hy
    · exact h.2.trans_lt hx
  refine ⟨hb, ?_, (congrArg (· + c) (cost_entry hw (v := ⟨b, hb⟩) he h)).trans hc⟩
  rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨fun h => hn (h₁.symm.trans ((congrArg Fin.val h).trans h₂)),
      .inl (List.mem_map.mpr ⟨e, he, Prod.ext h₁.symm h₂.symm⟩)⟩
  · exact ⟨fun h => hn (h₂.symm.trans ((congrArg Fin.val h.symm).trans h₁)),
      .inr (List.mem_map.mpr ⟨e, he, Prod.ext h₂.symm h₁.symm⟩)⟩

private def cost (w : (Graph i).Walk u t) := (w.edges.map (edgeLength i)).sum

private theorem read_chain (hw : WellFormed i) {a : ℕ} {l : List Row}
    (hc : ((u.val, a) :: l ++ [(t.val, 0)]).IsChain (Step i.2.1)) :
    ∃ w : (Graph i).Walk u t, cost w = a ∧
      w.support.map Fin.val = u.val :: l.map Prod.fst ++ [t.val] := by
  induction l generalizing u a with
  | nil =>
    obtain ⟨_, hadj, ha⟩ := read_step hw hc.rel
    exact ⟨.cons hadj .nil, by simpa [cost] using ha, rfl⟩
  | cons r l ih =>
    obtain ⟨b, c⟩ := r
    obtain ⟨hb, hadj, ha⟩ := read_step hw hc.rel
    obtain ⟨w, hw', hs⟩ := ih (u := ⟨b, hb⟩) (a := c) hc.tail
    exact ⟨.cons hadj w, by
      simp only [cost, SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons] at hw' ⊢
      rw [hw', ha],
      by simp only [SimpleGraph.Walk.support_cons, List.map_cons, hs, List.cons_append]⟩

private theorem path_bound (w : (Graph i).Path u t) : w.val.length ≤ i.2.1.length := by
  have nd := w.property.isTrail.edges_nodup.map (Sym2.map.injective Fin.val_injective)
  have sub : w.val.edges.map (Sym2.map Fin.val) ⊆ i.2.1.map (fun e => s(e.1, e.2.1)) := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    induction d using Sym2.ind with
    | _ x y =>
      obtain ⟨e, he, h⟩ := adj_entry (w.val.adj_of_mem_edges hd)
      exact List.mem_map.mpr ⟨e, he, h.symm⟩
  simpa using nd.length_le_of_subset sub

private theorem write_chain (hw : WellFormed i) (w : (Graph i).Walk u t) (hp : w.IsPath)
    (hne : u ≠ t) :
    ∃ l : List Row, ((u.val, cost w) :: l ++ [(t.val, 0)]).IsChain (Step i.2.1) ∧
      w.support.map Fin.val = u.val :: l.map Prod.fst ++ [t.val] ∧
      ∀ r ∈ l, r.1 < i.1 ∧ r.2 ≤ cost w := by
  induction w with
  | nil => exact (hne rfl).elim
  | @cons u v t h w ih =>
    obtain ⟨e, he, eq⟩ := adj_entry h
    have hc : cost (.cons h w) = e.2.2 + cost w := by simp [cost, cost_entry hw he eq]
    have step : Step i.2.1 (u.val, cost (.cons h w)) (v.val, cost w) := ⟨e, he, eq, hc.symm⟩
    cases w with
    | nil => exact ⟨[], List.isChain_cons_cons.mpr ⟨step, by simp⟩, rfl, by simp⟩
    | @cons _ z _ h' w' =>
      have hp' := hp.of_cons
      have hvt : v ≠ t := by
        intro hvt
        exact (SimpleGraph.Walk.cons_isPath_iff _ _ |>.mp hp').2
          (by rw [hvt]; exact w'.end_mem_support)
      obtain ⟨l, hl, hs, hb⟩ := ih hp' hvt
      refine ⟨(v.val, cost (.cons h' w')) :: l, List.isChain_cons_cons.mpr ⟨step, hl⟩,
        ?_, ?_⟩
      · rw [SimpleGraph.Walk.support_cons, List.map_cons, hs]; rfl
      · intro r hr
        rw [hc]
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨v.isLt, Nat.le_add_left _ _⟩
        · exact ⟨(hb r hr).1, (hb r hr).2.trans (Nat.le_add_left _ _)⟩

private def Small (i : Input) (r : Route) : Prop :=
  r.2.length ≤ i.2.1.length ∧ ∀ a ∈ r.2, a.1 < i.1 ∧ a.2 ≤ i.2.2.2.2

private def Good (i : Input) (p q : Route) : Prop :=
  Valid i p ∧ Valid i q ∧ (vertices p).Disjoint (vertices q) ∧ vertices p ≠ vertices q

private theorem support_nodup {s t : ℕ} {l : List ℕ} (hst : s ≠ t) :
    (s :: l ++ [t]).Nodup ↔ l.Nodup ∧ s ∉ l ∧ t ∉ l := by
  rw [List.cons_append, List.nodup_cons, ← List.concat_eq_append, List.nodup_concat]
  simp [hst, and_comm, and_left_comm]

private theorem write_route (hw : WellFormed i) (p : (Graph i).Path
    ⟨i.2.2.1, hw.2.1⟩ ⟨i.2.2.2.1, hw.2.2.1⟩) (hb : cost p.val ≤ i.2.2.2.2) :
    ∃ r, Valid i r ∧ Small i r ∧
      p.val.support.map Fin.val = i.2.2.1 :: vertices r ++ [i.2.2.2.1] := by
  obtain ⟨l, hl, hs, h⟩ := write_chain hw p.val p.property
    (fun eq => hw.2.2.2.1 (congrArg Fin.val eq))
  have nd := p.property.support_nodup.map Fin.val_injective
  rw [hs] at nd
  obtain ⟨nd, hs', ht'⟩ := (support_nodup hw.2.2.2.1).mp nd
  refine ⟨(cost p.val, l), ⟨hb, nd, hs', ht', hl⟩, ⟨?_, ?_⟩, hs⟩
  · have hlen := congrArg List.length hs
    simp only [List.length_map, SimpleGraph.Walk.length_support, List.length_append,
      List.length_cons, List.length_nil] at hlen
    have := path_bound p
    change l.length ≤ _
    omega
  · exact fun a ha => ⟨(h a ha).1, (h a ha).2.trans hb⟩

private theorem complete (hw : WellFormed i) (hf : MinMaxDisjointConnectingPathsFeasible i) :
    ∃ p q, Good i p q ∧ Small i p ∧ Small i q := by
  obtain ⟨_, _, f, hinj, hd, hb⟩ := hf
  obtain ⟨p, hp, sp, ep⟩ := write_route hw (f 0) (hb 0)
  obtain ⟨q, hq, sq, eq⟩ := write_route hw (f 1) (hb 1)
  refine ⟨p, q, ⟨hp, hq, List.disjoint_left.mpr ?_, ?_⟩, sp, sq⟩
  · intro a ha ha'
    have hm : a ∈ (f 0).val.support.map Fin.val := by rw [ep]; simp [ha]
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    have hm' : v.val ∈ (f 1).val.support.map Fin.val := by rw [eq]; simp [ha']
    obtain ⟨w, hw', e⟩ := List.mem_map.mp hm'
    rcases hd 0 1 (by decide) v hv (Fin.ext e ▸ hw') with rfl | rfl
    · exact hp.2.2.1 ha
    · exact hp.2.2.2.1 ha
  · intro e
    apply (show (0 : Fin 2) ≠ 1 by decide)
    apply hinj
    apply Subtype.ext
    apply SimpleGraph.Walk.ext_support
    apply List.map_injective_iff.mpr Fin.val_injective
    rw [ep, eq, e]

private theorem read_route (hw : WellFormed i) {r : Route} (hr : Valid i r) :
    ∃ p : (Graph i).Path ⟨i.2.2.1, hw.2.1⟩ ⟨i.2.2.2.1, hw.2.2.1⟩,
      cost p.val ≤ i.2.2.2.2 ∧ p.val.support.map Fin.val =
        i.2.2.1 :: vertices r ++ [i.2.2.2.1] := by
  obtain ⟨hb, nd, hs, ht, hc⟩ := hr
  obtain ⟨w, he, hw'⟩ := read_chain (u := ⟨_, hw.2.1⟩) (t := ⟨_, hw.2.2.1⟩) hw hc
  have path : w.IsPath := by
    rw [w.isPath_def, ← List.nodup_map_iff Fin.val_injective, hw']
    exact (support_nodup hw.2.2.2.1).mpr ⟨nd, hs, ht⟩
  exact ⟨⟨w, path⟩, he.trans_le hb, hw'⟩

private theorem sound (hw : WellFormed i) {p q : Route} (hg : Good i p q) :
    MinMaxDisjointConnectingPathsFeasible i := by
  obtain ⟨hp, hq, hd, hn⟩ := hg
  obtain ⟨a, ha, ea⟩ := read_route hw hp
  obtain ⟨b, hb, eb⟩ := read_route hw hq
  have hne : a ≠ b := by
    intro h
    rw [h, eb, List.cons_append, List.cons_append] at ea
    exact hn (List.append_cancel_right (List.cons.inj ea).2.symm)
  have dis : ∀ v ∈ a.val.support, v ∈ b.val.support →
      v = ⟨i.2.2.1, hw.2.1⟩ ∨ v = ⟨i.2.2.2.1, hw.2.2.1⟩ := by
    intro v hv hv'
    have l := List.mem_map_of_mem (f := Fin.val) hv
    have r := List.mem_map_of_mem (f := Fin.val) hv'
    rw [ea] at l
    rw [eb] at r
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at l r
    rcases l with h | h | h
    · exact .inl (Fin.ext h)
    · rcases r with e | e | e
      · exact .inl (Fin.ext e)
      · exact (hd h e).elim
      · exact .inr (Fin.ext e)
    · exact .inr (Fin.ext h)
  refine ⟨_, _, ![a, b], ?_, ?_, ?_⟩
  · intro j k
    fin_cases j <;> fin_cases k <;> simp [hne, hne.symm]
  · intro j k hj v hv hv'
    fin_cases j <;> fin_cases k
    · exact (hj rfl).elim
    · exact dis v hv hv'
    · exact dis v hv' hv
    · exact (hj rfl).elim
  · exact Fin.forall_fin_two.mpr ⟨ha, hb⟩

/-! ### Checking raw lists -/

private abbrev Bits := List Bool

private theorem all_iff {α : Type} [BitstringEncoding α] {x c : Bits} {l : List α}
    {P : Bits → Bits → Bool} {R : α → Prop} (hx : bitDecode x = some l)
    (h : ∀ b a, bitDecode b = some a → (P c b = true ↔ R a)) :
    allF P c x = true ↔ ∀ a ∈ l, R a := by
  classical
  rw [allF_decode (Q := fun a => decide (R a)) hx fun b a ha => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, h b a ha]]
  simp

private theorem both_iff {α : Type} [BitstringEncoding α] {x y c : Bits} {l k : List α}
    {P : Bits → Bits → Bits → Bool} {R : α → α → Prop} (hx : bitDecode x = some l)
    (hy : bitDecode y = some k)
    (h : ∀ a b r s, bitDecode a = some r → bitDecode b = some s → (P c a b = true ↔ R r s)) :
    all2 P c x y = true ↔ List.Forall₂ R l k := by
  classical
  rw [all2_decode (Q := fun a b => decide (R a b)) hx hy fun a b r s ha hb => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, h a b r s ha hb], List.forall₂_iff_zip]
  simp

private theorem snoc_decode {α : Type} [BitstringEncoding α] {x y : Bits} {l : List α} {a : α}
    (hx : bitDecode x = some l) (hy : bitDecode y = some a) :
    bitDecode (x ++ delimit y) = some (l ++ [a]) := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode hx
  clear hx
  induction hf with
  | nil =>
    rw [List.map_nil, List.flatten_nil, List.nil_append, ← List.append_nil (delimit y),
      decode_list_delimit, hy]
    rfl
  | cons h _ ih =>
    rw [List.map_cons, List.flatten_cons, List.append_assoc, decode_list_delimit, h, ih]
    rfl

-- The verifier receives a binary bound m and the positive indices below m.
private def indexCheck (m j : Bits) :=
  frameCountEq m (delimit [] ++ j) && all2 natLtRaw [] (delimit [] ++ j) (j ++ delimit m)

private theorem index_iff {j : Bits} {js : List ℕ} (hj : bitDecode j = some js) (m : Bits) :
    indexCheck m j = true ↔ (0 :: js).length = decodeNat m ∧
      ascending id (0 :: js) (decodeNat m) = true := by
  have hi : bitDecode (delimit [] ++ j) = some (0 :: js) := by rw [decode_list_delimit, hj]; rfl
  have hm : bitDecode (α := ℕ) m = some (decodeNat m) := rfl
  rw [indexCheck, frameCountEq_decode hi, all2_decode hi (snoc_decode hj hm)
    (fun a b r s ha hb => natLtRaw_eq [] ha hb), Bool.and_eq_true, decide_eq_true_iff]
  rfl

-- Compare keys only for distinct, in-range indices.
private def different (eq : Bits → Bits → Bool) (c b : Bits) : Bool :=
  let x := firstFrame c
  let a := afterFrame c
  !(frameLt a x && frameLt b x && decide (decodeNat a < decodeNat b) &&
    eq (frameAt a x) (frameAt b x))

private def uniqueKeys (eq : Bits → Bits → Bool) (m j x : Bits) : Bool :=
  !frameLt m x && allF (fun c a => allF (different eq) (delimit (firstFrame c) ++ a)
    (afterFrame c)) (delimit x ++ j) j

private theorem unique_iff {α β : Type} [BitstringEncoding α] {l : List α} {x j : Bits}
    {js : List ℕ} {eq : Bits → Bits → Bool} {key : α → β} (m : Bits)
    (hx : bitDecode x = some l) (hj : bitDecode j = some js)
    (cover : ∀ a < decodeNat m, a ∈ js)
    (he : ∀ a b r s, bitDecode a = some r → bitDecode b = some s →
      (eq a b = true ↔ key r = key s)) :
    uniqueKeys eq m j x = true ↔ l.length ≤ decodeNat m ∧ (l.map key).Nodup := by
  let R := fun a b : ℕ => ∀ (ha : a < l.length) (hb : b < l.length), a < b → key l[a] ≠ key l[b]
  have pair (a b : Bits) : different eq (delimit x ++ a) b = true ↔
      R (decodeNat a) (decodeNat b) := by
    simp only [different, firstFrame_delimit, afterFrame_delimit, frameLt_decode hx]
    by_cases ha : decodeNat a < l.length
    · by_cases hb : decodeNat b < l.length
      · have h := he _ _ _ _ (frameAt_decode hx ha) (frameAt_decode hx hb)
        simp [R, ha, hb, Bool.eq_false_iff, h, imp_iff_not_or]
      · simp [R, hb]
    · simp [R, ha]
  unfold uniqueKeys
  rw [Bool.and_eq_true, frameLt_decode hx, all_iff (R := fun a => ∀ b ∈ js, R a b) hj (by
    intro a u hu
    simp only [firstFrame_delimit, afterFrame_delimit, ← Option.some.inj hu]
    refine all_iff hj fun b v hv => ?_
    rw [← Option.some.inj hv]
    exact pair a b)]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt, List.Nodup,
    List.pairwise_iff_getElem, List.length_map, List.getElem_map]
  exact ⟨fun ⟨hl, h⟩ => ⟨hl, fun a b ha hb => h a (cover _ (ha.trans_le hl)) b
    (cover _ (hb.trans_le hl)) ha hb⟩,
    fun ⟨hl, h⟩ => ⟨hl, fun a _ b _ => h a b⟩⟩

/-! ### Input and path checks -/

private def sameFirst (a b : Bits) : Bool :=
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame b))

private def sameEnds (a b : Bits) : Bool :=
  sameFirst a b && sameFirst (afterFrame a) (afterFrame b)

private def reversed (a b : Bits) : Bool :=
  sameFirst a (afterFrame b) && sameFirst (afterFrame a) b

private def edgeCheck (c a : Bits) : Bool :=
  decide (decodeNat (firstFrame a) < decodeNat (firstFrame c)) &&
    decide (decodeNat (firstFrame (afterFrame a)) < decodeNat (firstFrame c)) &&
    !sameFirst a (afterFrame a) && allF (fun e f => !reversed e f) a (afterFrame c)

private def inputCheck (n E s t k m j : Bits) : Bool :=
  uniqueKeys sameEnds m j E && allF edgeCheck (delimit n ++ E) E &&
    decide (decodeNat s < decodeNat n) && decide (decodeNat t < decodeNat n) &&
    !decide (decodeNat s = decodeNat t) && !k.isEmpty

private theorem first_eq {a b : Bits} {r s : Row} (ha : bitDecode a = some r)
    (hb : bitDecode b = some s) : sameFirst a b = true ↔ r.1 = s.1 := by
  simp only [sameFirst, Option.some.inj (decode_pair_fields ha).1,
    Option.some.inj (decode_pair_fields hb).1, decide_eq_true_iff]

private theorem ends_eq {a b : Bits} {r s : Edge} (ha : bitDecode a = some r)
    (hb : bitDecode b = some s) : sameEnds a b = true ↔ ends r = ends s := by
  obtain ⟨ha₁, ha₂⟩ := decode_pair_fields ha
  obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
  rw [sameEnds, Bool.and_eq_true, first_eq ha₂ hb₂]
  simp only [sameFirst, Option.some.inj ha₁,
    Option.some.inj hb₁, decide_eq_true_iff, ends, Prod.mk.injEq]

private theorem edge_iff {n E a : Bits} {es : List Edge} {e : Edge}
    (hE : bitDecode E = some es) (ha : bitDecode a = some e) :
    edgeCheck (delimit n ++ E) a = true ↔ e.1 < decodeNat n ∧ e.2.1 < decodeNat n ∧
      e.1 ≠ e.2.1 ∧ (e.2.1, e.1) ∉ es.map ends := by
  obtain ⟨ha₁, ha₂⟩ := decode_pair_fields ha
  have rev : allF (fun e f => !reversed e f) a E = true ↔
      ∀ f ∈ es, ends f ≠ (e.2.1, e.1) := by
    refine all_iff hE fun b f hb => ?_
    obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
    simp only [reversed, sameFirst, Bool.not_eq_true', Bool.eq_false_iff, Bool.and_eq_true,
      decide_eq_true_iff, Option.some.inj ha₁, Option.some.inj hb₁,
      Option.some.inj (decode_pair_fields ha₂).1, Option.some.inj (decode_pair_fields hb₂).1,
      ends, ne_eq, Prod.mk.injEq]
    tauto
  simp only [edgeCheck, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, rev,
    sameFirst, Option.some.inj ha₁, Option.some.inj (decode_pair_fields ha₂).1,
    decide_eq_true_iff, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_map,
    not_exists, not_and, ne_eq, and_assoc]

private theorem input_iff {n E s t k m j : Bits} {es : List Edge} {js : List ℕ}
    (hE : bitDecode E = some es) (hj : bitDecode j = some js)
    (cover : ∀ a < decodeNat m, a ∈ js) :
    inputCheck n E s t k m j = true ↔ es.length ≤ decodeNat m ∧
      WellFormed (decodeNat n, es, decodeNat s, decodeNat t, decodeNat k) := by
  have hu := unique_iff (key := ends) m hE hj cover (fun _ _ _ _ => ends_eq)
  have hd := all_iff (P := edgeCheck) (c := delimit n ++ E) hE
    (fun _ _ ha => edge_iff hE ha)
  simp only [inputCheck, Bool.and_eq_true, hu, hd, decide_eq_true_iff, Bool.not_eq_true',
    Bool.eq_false_iff, List.isEmpty_iff, WellFormed, Nat.pos_iff_ne_zero,
    decodeNat_eq_zero_iff, ne_eq, and_assoc]
  rfl

-- The context is a pair of rows. The edge supplies the difference of remaining lengths.
private def matchEdge (c e : Bits) : Bool :=
  let a := firstFrame c
  let b := afterFrame c
  ((sameFirst a e && sameFirst b (afterFrame e)) ||
    (sameFirst a (afterFrame e) && sameFirst b e)) &&
    decide (decodeNat (afterFrame (afterFrame e)) + decodeNat (afterFrame b) =
      decodeNat (afterFrame a))

private def link (E a b : Bits) := anyF matchEdge (delimit a ++ b) E

private theorem link_iff {E a b : Bits} {es : List Edge} {r s : Row}
    (hE : bitDecode E = some es) (ha : bitDecode a = some r) (hb : bitDecode b = some s) :
    link E a b = true ↔ Step es r s := by
  let pred := fun e : Edge => decide (s(r.1, s.1) = s(e.1, e.2.1) ∧ e.2.2 + s.2 = r.2)
  have h : link E a b = es.any pred := by
    refine anyF_decode hE fun g e hg => ?_
    obtain ⟨hg₁, hg₂⟩ := decode_pair_fields hg
    obtain ⟨hv, hl⟩ := decode_pair_fields hg₂
    rw [Bool.eq_iff_iff]
    simp only [matchEdge, firstFrame_delimit, afterFrame_delimit, sameFirst,
      Option.some.inj (decode_pair_fields ha).1, Option.some.inj (decode_pair_fields ha).2,
      Option.some.inj (decode_pair_fields hb).1, Option.some.inj (decode_pair_fields hb).2,
      Option.some.inj hg₁, Option.some.inj hv, Option.some.inj hl, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_iff, pred, Sym2.eq_iff]
  rw [h]
  simp [pred, Step]

private def internal (c a : Bits) : Bool :=
  !decide (decodeNat (firstFrame c) = decodeNat (firstFrame a)) &&
    !decide (decodeNat (afterFrame c) = decodeNat (firstFrame a))

private def routeCheck (E s t k m j p : Bits) : Bool :=
  let l := afterFrame p
  !decide (decodeNat k < decodeNat (firstFrame p)) && uniqueKeys sameFirst m j l &&
    allF internal (delimit s ++ t) l &&
    all2 link E (delimit (delimit s ++ firstFrame p) ++ l) (l ++ delimit (delimit t ++ []))

private theorem route_iff {E s t k m j p : Bits} {es : List Edge} {js : List ℕ} {r : Route}
    (n : ℕ) (hE : bitDecode E = some es) (hj : bitDecode j = some js)
    (cover : ∀ a < decodeNat m, a ∈ js) (hp : bitDecode p = some r) :
    routeCheck E s t k m j p = true ↔ r.2.length ≤ decodeNat m ∧
      Valid (n, es, decodeNat s, decodeNat t, decodeNat k) r := by
  obtain ⟨hc, hl⟩ := decode_pair_fields hp
  have hu := unique_iff (key := Prod.fst) m hl hj cover (fun _ _ _ _ => first_eq)
  have hi : allF internal (delimit s ++ t) (afterFrame p) = true ↔
      ∀ a ∈ r.2, decodeNat s ≠ a.1 ∧ decodeNat t ≠ a.1 := by
    refine all_iff hl fun a b hb => ?_
    simp [internal, firstFrame_delimit, afterFrame_delimit,
      Option.some.inj (decode_pair_fields hb).1]
  have hstart : bitDecode (delimit (delimit s ++ firstFrame p) ++ afterFrame p) =
      some ((decodeNat s, r.1) :: r.2) := by
    rw [decode_list_delimit, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, hl, Option.bind_some, hc]
    rfl
  have hend : bitDecode (α := Row) (delimit t ++ []) = some (decodeNat t, 0) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    rfl
  have hlink := both_iff (P := link) (c := E) (R := Step es) hstart (snoc_decode hl hend)
    (fun _ _ _ _ => link_iff hE)
  have hi' : allF internal (delimit s ++ t) (afterFrame p) = true ↔
      decodeNat s ∉ vertices r ∧ decodeNat t ∉ vertices r := by
    rw [hi]
    simp only [vertices, List.mem_map, not_exists, not_and, ne_eq, forall_and, eq_comm]
  simp only [routeCheck, Bool.and_eq_true, hu, hi', hlink, Option.some.inj hc,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, Valid, vertices,
    List.isChain_cons_append_singleton_iff_forall₂, and_assoc, and_left_comm, and_comm]

private def apart (p q : Bits) : Bool :=
  allF (fun l a => allF (fun b c => !sameFirst b c) a l) q p &&
    !all2 (fun _ a b => sameFirst a b) [] p q

private theorem apart_iff {p q : Bits} {l k : List Row} (hp : bitDecode p = some l)
    (hq : bitDecode q = some k) : apart p q = true ↔
      (l.map Prod.fst).Disjoint (k.map Prod.fst) ∧ l.map Prod.fst ≠ k.map Prod.fst := by
  have h := both_iff (P := fun _ a b => sameFirst a b) (c := [])
    (R := fun a b => a.1 = b.1) hp hq (fun _ _ _ _ => first_eq)
  have hd : allF (fun l a => allF (fun b c => !sameFirst b c) a l) q p = true ↔
      ∀ a ∈ l, ∀ b ∈ k, a.1 ≠ b.1 := by
    refine all_iff hp fun a r hr => all_iff hq fun b s hs => ?_
    rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, first_eq hr hs]
  rw [apart, Bool.and_eq_true, hd, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, h,
    List.disjoint_iff_ne]
  simp only [List.forall_mem_map, ne_eq, ← List.forall₂_eq_eq_eq (α := ℕ),
    List.forall₂_map_left_iff, List.forall₂_map_right_iff]

/-! ### Verifier -/

private def fields (n E s t k m j p q : Bits) : Bool :=
  let all := delimit [] ++ j
  indexCheck m j && (inputCheck n E s t k m all && (routeCheck E s t k m all p &&
    (routeCheck E s t k m all q && apart (afterFrame p) (afterFrame q))))

private def check (x w : Bits) : Bool :=
  let rest := afterFrame (afterFrame x)
  let routes := afterFrame (afterFrame w)
  fields (firstFrame x) (firstFrame (afterFrame x)) (firstFrame rest)
    (firstFrame (afterFrame rest)) (afterFrame (afterFrame rest)) (firstFrame w)
    (firstFrame (afterFrame w)) (firstFrame routes) (afterFrame routes)

private def verify (xw : Bits × Bits) : Bool :=
  (bitDecode (α := Input) xw.1).isSome && (bitDecode (α := Cert) xw.2).isSome &&
    check xw.1 xw.2

private def Accept (i : Input) (c : Cert) : Prop :=
  (0 :: c.2.1).length = c.1 ∧ ascending id (0 :: c.2.1) c.1 = true ∧
    i.2.1.length ≤ c.1 ∧ WellFormed i ∧ c.2.2.1.2.length ≤ c.1 ∧
    c.2.2.2.2.length ≤ c.1 ∧ Good i c.2.2.1 c.2.2.2

private theorem fields_iff {n E s t k m j p q : Bits} {es : List Edge} {js : List ℕ}
    {r u : Route} (hE : bitDecode E = some es) (hj : bitDecode j = some js)
    (hp : bitDecode p = some r) (hq : bitDecode q = some u) :
    fields n E s t k m j p q = true ↔
      Accept (decodeNat n, es, decodeNat s, decodeNat t, decodeNat k) (decodeNat m, js, r, u) := by
  unfold fields
  simp only [Bool.and_eq_true, index_iff hj, Accept]
  rw [and_assoc]
  refine and_congr_right fun hl => and_congr_right fun ha => ?_
  obtain ⟨-, hs, hb⟩ := ascending_iff.mp ha
  have cover := fun a (h : a < decodeNat m) =>
    mem_of_pairwise (l := 0 :: js) (by simpa using hs) hb hl h
  have hi : bitDecode (delimit [] ++ j) = some (0 :: js) := by rw [decode_list_delimit, hj]; rfl
  rw [input_iff hE hi cover, route_iff (decodeNat n) hE hi cover hp,
    route_iff (decodeNat n) hE hi cover hq,
    apart_iff (decode_pair_fields hp).2 (decode_pair_fields hq).2]
  simp only [Good, vertices, and_assoc, and_left_comm, and_comm]

private theorem check_iff {x w : Bits} {c : Cert} (hx : bitDecode x = some i)
    (hw : bitDecode w = some c) : check x w = true ↔ Accept i c := by
  obtain ⟨n, E, s, t, k⟩ := i
  obtain ⟨m, j, p, q⟩ := c
  obtain ⟨hn, h⟩ := decode_pair_fields hx
  obtain ⟨hE, h⟩ := decode_pair_fields h
  obtain ⟨hs, h⟩ := decode_pair_fields h
  obtain ⟨ht, hk⟩ := decode_pair_fields h
  obtain ⟨hm, h⟩ := decode_pair_fields hw
  obtain ⟨hj, h⟩ := decode_pair_fields h
  obtain ⟨hp, hq⟩ := decode_pair_fields h
  simp only [check, fields_iff hE hj hp hq, Option.some.inj hn, Option.some.inj hs,
    Option.some.inj ht, Option.some.inj hk, Option.some.inj hm]

/-! ### Polynomial running time -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit unframeBits
  polyBlocks unframeBits_encode)

private theorem polyUnique {eq : Bits → Bits → Bool}
    (he : ∀ {a b : Bits → Bits}, IsPolyTime a → IsPolyTime b →
      IsPolyTime fun z => eq (a z) (b z))
    {m j x : Bits → Bits} (hm : IsPolyTime m) (hj : IsPolyTime j) (hx : IsPolyTime x) :
    IsPolyTime fun z => uniqueKeys eq (m z) (j z) (x z) := by
  have ha := polyFirstFrame.comp polyAfterFrame
  have hb := polyAfterFrame
  have hl := polyFirstFrame.comp polyFirstFrame
  have hd : IsPolyTime fun z => different eq (firstFrame z) (afterFrame z) :=
    polyNotB (combine Bool.and (combine Bool.and (combine Bool.and
      (polyFrameLt ha hl) (polyFrameLt hb hl)) (polyNatLt ha hb))
      (he (polyFrameAt ha hl) (polyFrameAt hb hl)))
  have row : IsPolyTime fun z => allF (different eq)
      (delimit (firstFrame (firstFrame z)) ++ afterFrame z) (afterFrame (firstFrame z)) :=
    polyAllF hd (polyPack hl hb) ha
  exact combine Bool.and (polyNotB (polyFrameLt hm hx))
    (polyAllF (P := fun c a => allF (different eq) (delimit (firstFrame c) ++ a)
      (afterFrame c)) row (polyPack hx hj) hj)

private theorem polySame {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun z => sameFirst (a z) (b z) :=
  polyNatEq (ha.comp polyFirstFrame) (hb.comp polyFirstFrame)

private theorem polyInput {n E s t k m j : Bits → Bits} (hn : IsPolyTime n)
    (hE : IsPolyTime E) (hs : IsPolyTime s) (ht : IsPolyTime t) (hk : IsPolyTime k)
    (hm : IsPolyTime m) (hj : IsPolyTime j) :
    IsPolyTime fun z => inputCheck (n z) (E z) (s z) (t z) (k z) (m z) (j z) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hu := polyUnique (eq := sameEnds) (fun ha hb => combine Bool.and (polySame ha hb)
    (polySame (ha.comp a) (hb.comp a))) hm hj hE
  have hr : IsPolyTime fun z => !reversed (firstFrame z) (afterFrame z) :=
    polyNotB (combine Bool.and (polySame f (a.comp a)) (polySame (f.comp a) a))
  have he : IsPolyTime fun z => edgeCheck (firstFrame z) (afterFrame z) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt (a.comp f) (f.comp f)) (polyNatLt ((a.comp a).comp f) (f.comp f)))
      (polyNotB (polySame a (a.comp a))))
      (polyAllF (P := fun e b => !reversed e b) hr a (f.comp a))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hu (polyAllF he (polyPack hn hE) hE)) (polyNatLt hs hn))
      (polyNatLt ht hn)) (polyNotB (polyNatEq hs ht))) (polyNotB (hk.comp polyIsEmpty))

private theorem polyLink : IsPolyTime fun z => link (firstFrame z) (firstFrame (afterFrame z))
    (afterFrame (afterFrame z)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have u := f.comp f
  have v := f.comp a
  have edge : IsPolyTime fun z => matchEdge (firstFrame z) (afterFrame z) :=
    combine Bool.and (combine Bool.or
      (combine Bool.and (polySame u a) (polySame v (a.comp a)))
      (combine Bool.and (polySame u (a.comp a)) (polySame v a)))
      (polyNatAdd ((a.comp a).comp a) (v.comp a) (u.comp a))
  exact polyAnyF edge (polyPack (a.comp f) (a.comp a)) f

private theorem polyRoute {E s t k m j p : Bits → Bits} (hE : IsPolyTime E)
    (hs : IsPolyTime s) (ht : IsPolyTime t) (hk : IsPolyTime k) (hm : IsPolyTime m)
    (hj : IsPolyTime j) (hp : IsPolyTime p) :
    IsPolyTime fun z => routeCheck (E z) (s z) (t z) (k z) (m z) (j z) (p z) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hl := hp.comp a
  have hi : IsPolyTime fun z => internal (firstFrame z) (afterFrame z) :=
    combine Bool.and (polyNotB (polyNatEq (f.comp f) (a.comp f)))
      (polyNotB (polyNatEq (f.comp a) (a.comp f)))
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyNotB (polyNatLt hk (hp.comp f))) (polyUnique (eq := sameFirst) polySame hm hj hl))
    (polyAllF hi (polyPack hs ht) hl)) (polyAll2 polyLink hE (polyPack (polyPack hs (hp.comp f)) hl)
      (polyAppend hl ((polyPack ht (polyConst [])).comp polyDelimit)))

private theorem polyApart {p q : Bits → Bits} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun z => apart (p z) (q z) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hn := polyAllF (P := fun b c => !sameFirst b c) (polyNotB (polySame f a)) a f
  exact combine Bool.and (polyAllF (P := fun l b => allF (fun c d => !sameFirst c d) b l)
    hn hq hp) (polyNotB (polyAll2 (P := fun _ b c => sameFirst b c)
      (polySame (a.comp f) (a.comp a)) (polyConst []) hp hq))

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun z => check (x z) (w z) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hE := (hx.comp a).comp f
  have hr := (hx.comp a).comp a
  have hs := hr.comp f
  have ht := (hr.comp a).comp f
  have hk := (hr.comp a).comp a
  have hm := hw.comp f
  have hj := (hw.comp a).comp f
  have hi := polyPack (polyConst []) hj
  have hp := ((hw.comp a).comp a).comp f
  have hq := ((hw.comp a).comp a).comp a
  have hidx : IsPolyTime fun z => indexCheck (firstFrame (w z)) (firstFrame (afterFrame (w z))) :=
    combine Bool.and (polyFrameCountEq hm hi)
      (polyAll2 (P := natLtRaw) (polyNatLt (a.comp f) (a.comp a)) (polyConst []) hi
        (polyAppend hj (hm.comp polyDelimit)))
  exact combine Bool.and hidx (combine Bool.and (polyInput (hx.comp f) hE hs ht hk hm hi)
    (combine Bool.and (polyRoute hE hs ht hk hm hi hp) (combine Bool.and
      (polyRoute hE hs ht hk hm hi hq) (polyApart (hp.comp a) (hq.comp a)))))

private theorem polyVerify : IsPolyTime verify := by
  have hn := polyDecodable_nat
  have hr := polyDecodable_prod hn hn
  have he := polyDecodable_prod hn hr
  have hi : PolyDecodable Input := polyDecodable_prod hn (polyDecodable_prod
    (polyDecodable_list he) he)
  have hp : PolyDecodable Route := polyDecodable_prod hn (polyDecodable_list hr)
  have hc : PolyDecodable Cert := polyDecodable_prod hn (polyDecodable_prod
    (polyDecodable_list hn) (polyDecodable_prod hp hp))
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
    (polyCheck hx hw)) ?_
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### A quadratic certificate bound -/

private theorem route_size {r : Route} (hv : Valid i r) (hr : Small i r) {b : ℕ}
    (he : i.2.1.length ≤ b) (hn : i.1.size ≤ b + 1) (hk : i.2.2.2.2.size ≤ b + 1) :
    (bitEncode r).length ≤ 2 * (b + 1) + 1 + b * (6 * b + 9) := by
  have hc := (Nat.size_le_size hv.1).trans hk
  have hrow : ∀ a ∈ r.2, (bitEncode a).length ≤ 3 * b + 4 := by
    rintro ⟨v, c⟩ h
    obtain ⟨hv, hc⟩ := hr.2 _ h
    have hv' : v.size ≤ b + 1 := (Nat.size_le_size hv.le).trans hn
    have hc' : c.size ≤ b + 1 := (Nat.size_le_size hc).trans hk
    change (delimit (bitEncode v) ++ bitEncode c).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have hlist := (length_encode_list_le _ _ hrow).trans (Nat.mul_le_mul_right _ (hr.1.trans he))
  change (delimit (bitEncode r.1) ++ bitEncode r.2).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  refine Nat.add_le_add (by omega) (hlist.trans (Nat.mul_le_mul_left _ ?_))
  omega

private theorem witness {x : Bits} (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : MinMaxDisjointConnectingPathsFeasible i) :
    ∃ c, (bitEncode c).length ≤ 60 * (x.length + 1) ^ 2 ∧ Accept i c := by
  obtain ⟨p, q, hg, hp, hq⟩ := complete hw hf
  let m := i.2.1.length + 1
  let js := (List.range i.2.1.length).map Nat.succ
  have hj : 0 :: js = List.range m := List.range_succ_eq_map.symm
  refine ⟨(m, js, p, q), ?_, ?_⟩
  · have he : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
    have hn : i.1.size ≤ x.length + 1 := by
      have h := size_decodeNat_le (firstFrame x)
      rw [Option.some.inj (decode_pair_fields hx).1] at h
      have := length_frames x
      omega
    have hk : i.2.2.2.2.size ≤ x.length + 1 := by
      have h := (decode_pair_fields (decode_pair_fields (decode_pair_fields
        (decode_pair_fields hx).2).2).2).2
      rw [← Option.some.inj h]
      refine (size_decodeNat_le _).trans (Nat.add_le_add_right ?_ _)
      exact (length_afterFrame_le _).trans ((length_afterFrame_le _).trans
        ((length_afterFrame_le _).trans (length_afterFrame_le _)))
    have hm : m ≤ x.length + 1 := Nat.succ_le_succ he
    have hms : m.size ≤ x.length + 1 := Nat.size_le.mpr (hm.trans_lt Nat.lt_two_pow_self)
    have hjb := bounded_nat_list_encode_length_le js (x.length + 1)
      (by simpa [js] using he.trans (Nat.le_succ _)) (fun a ha =>
        (List.mem_range.mp (hj ▸ List.mem_cons_of_mem 0 ha)).trans_le hm)
    have hpb := route_size hg.1 hp he hn hk
    have hqb := route_size hg.2.1 hq he hn hk
    change (delimit (bitEncode m) ++ (delimit (bitEncode js) ++
      (delimit (bitEncode p) ++ bitEncode q))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    nlinarith
  · have ha : ascending id (0 :: js) m = true := by
      rw [ascending_iff, hj, List.map_id]
      exact ⟨by simp [m], List.pairwise_lt_range, fun _ ha => List.mem_range.mp ha⟩
    exact ⟨by simp [hj], ha, Nat.le_succ _, hw, hp.1.trans (Nat.le_succ _),
      hq.1.trans (Nat.le_succ _), hg⟩

/-- **MINIMUM MAXIMUM DISJOINT CONNECTING PATHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem minMaxDisjointConnectingPaths_mem_NP :
    minMaxDisjointConnectingPathsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 60 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [minMaxDisjointConnectingPathsDec, hx, verify]
  | some i =>
    simp only [minMaxDisjointConnectingPathsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hb, ha⟩ := witness hx hw hf
      refine ⟨bitEncode c, by simpa using hb, ?_⟩
      simp [verify, hx, bitDecode_bitEncode, (check_iff hx (bitDecode_bitEncode c)).mpr ha]
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨⟨-, hc⟩, h⟩ := hv
      obtain ⟨c, hw⟩ := Option.isSome_iff_exists.mp hc
      obtain ⟨-, -, -, hi, -, -, hg⟩ := (check_iff hx hw).mp h
      exact ⟨hi, sound hi hg⟩

end MetaMathlibExt.Complexity.NPComplete.MinMaxDisjointConnectingPaths
