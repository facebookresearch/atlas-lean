/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinMaxDisjointConnectingPathsDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MINIMUM MAXIMUM DISJOINT CONNECTING PATHS belongs to NP

A certificate lists the internal vertices of each path, with the remaining length at each
vertex and the total length at the start. The verifier compares consecutive records, using
both orientations of each input edge.

`read_chain` and `write_chain` relate the records to walks in the input graph. The endpoints
are implicit: the verifier prepends the source and total length to one copy of the records
and appends the target and zero to another, then scans the two copies in lockstep. In
particular an empty list of internal vertices still requires an edge. `apart` compares only
vertex names, not the recorded lengths, both for disjointness and for distinctness.

`check` is a Boolean program on the decoded instance and certificate, `check_iff` interprets it,
and `polyRaw_check` proves that it is raw polynomial-time. A yes-instance has an accepted
certificate of encoded length at most quadratic in that of the instance: `complete` finds two
valid routes, each with at most one record per listed edge, whose records hold a vertex and a
length at most the weight bound, and `route_size` bounds the encoded length of such a route.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinMaxDisjointConnectingPaths

open MetaMathlibExt BitstringEncoding
open MathlibExt.Combinatorics.SimpleGraph.MengerVertexWanted
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Input := MinMaxDisjointConnectingPathsInstance
private abbrev Edge := ℕ × ℕ × ℕ
private abbrev Row := ℕ × ℕ
private abbrev Route := ℕ × List Row
private abbrev Cert := Route × Route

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

/-! ### Verifier -/

private abbrev ends (i : Input) : List (ℕ × ℕ) := i.2.1.map fun e => (e.1, e.2.1)

private def inputCheck (i : Input) : Bool :=
  decide ((ends i).dedup = ends i) &&
    (i.2.1.all fun e => decide (e.1 < i.1) && decide (e.2.1 < i.1) && !decide (e.1 = e.2.1) &&
      !decide ((e.2.1, e.1) ∈ ends i)) &&
    decide (i.2.2.1 < i.1) && decide (i.2.2.2.1 < i.1) && !decide (i.2.2.1 = i.2.2.2.1) &&
    decide (0 < i.2.2.2.2)

private def stepCheck (E : List Edge) (a b : Row) : Bool :=
  E.any fun e => (decide (a.1 = e.1) && decide (b.1 = e.2.1) ||
    decide (a.1 = e.2.1) && decide (b.1 = e.1)) && decide (e.2.2 + b.2 = a.2)

private def routeCheck (i : Input) (r : Route) : Bool :=
  decide (r.1 ≤ i.2.2.2.2) && decide ((vertices r).dedup = vertices r) &&
    !decide (i.2.2.1 ∈ vertices r) && !decide (i.2.2.2.1 ∈ vertices r) &&
    (((i.2.2.1, r.1) :: r.2).zip (r.2 ++ [(i.2.2.2.1, 0)])).all fun p => stepCheck i.2.1 p.1 p.2

private def apart (p q : Route) : Bool :=
  ((vertices p).all fun v => !decide (v ∈ vertices q)) && !decide (vertices p = vertices q)

private def check (z : Input × Cert) : Bool :=
  inputCheck z.1 && routeCheck z.1 z.2.1 && routeCheck z.1 z.2.2 && apart z.2.1 z.2.2

private theorem route_iff {r : Route} : routeCheck i r = true ↔ Valid i r := by
  have h (a b : Row) : stepCheck i.2.1 a b = true ↔ Step i.2.1 a b := by
    simp [stepCheck, Step]
  rw [Valid, List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
  simp [routeCheck, h, List.dedup_eq_self, and_assoc]

private theorem check_iff {c : Cert} : check (i, c) = true ↔ WellFormed i ∧ Good i c.1 c.2 := by
  simp [check, inputCheck, route_iff, apart, WellFormed, Good, List.disjoint_left,
    List.dedup_eq_self, and_assoc]

attribute [local fun_prop] PolyRaw.le PolyRaw.zip in
private theorem polyRaw_check : PolyRaw check := by
  unfold check inputCheck routeCheck stepCheck apart vertices ends
  fun_prop

/-! ### A quadratic certificate bound -/

private theorem route_size {r : Route} (hv : Valid i r) (hr : Small i r) :
    (bitEncode r).length ≤ 6 * (bitEncode i).length ^ 2 + 5 * (bitEncode i).length + 1 := by
  have hi := PolyRaw.length_encode_prod i
  have h₂ := PolyRaw.length_encode_prod i.2
  have h₃ := PolyRaw.length_encode_prod i.2.2
  have h₄ := PolyRaw.length_encode_prod i.2.2.2
  have hE := PolyRaw.length_le_encode_list i.2.1
  have hl := PolyRaw.length_encode_list_le r.2 (3 * (bitEncode i).length) fun a ha => by
    have h₁ := PolyRaw.length_encode_nat_mono (hr.2 a ha).1.le
    have h₂ := PolyRaw.length_encode_nat_mono (hr.2 a ha).2
    rw [PolyRaw.length_encode_prod]
    omega
  have hr₁ := PolyRaw.length_encode_nat_mono hv.1
  have hm := Nat.mul_le_mul_right (2 * (3 * (bitEncode i).length) + 1) (hr.1.trans hE)
  rw [PolyRaw.length_encode_prod]
  nlinarith

/-- **MINIMUM MAXIMUM DISJOINT CONNECTING PATHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem minMaxDisjointConnectingPaths_mem_NP :
    minMaxDisjointConnectingPathsDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cr : PolyCanonical Route :=
    polyCanonical_prod cn (polyCanonical_list (polyCanonical_prod cn cn))
  have dr : PolyDecodable Route :=
    polyDecodable_prod dn (polyDecodable_list (polyDecodable_prod dn dn))
  refine mem_NP_of_polyRaw (α := Input)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn
      (polyCanonical_prod cn cn))) (polyCanonical_prod cn (polyCanonical_prod cn cn))))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn
      (polyDecodable_prod dn dn))) (polyDecodable_prod dn (polyDecodable_prod dn dn))))
    (polyCanonical_prod cr cr) (polyDecodable_prod dr dr)
    (P := fun i => WellFormed i ∧ MinMaxDisjointConnectingPathsFeasible i) (fun x => ?_)
    polyRaw_check (fun i c h => ?_) (18 * Polynomial.X ^ 2 + 15 * Polynomial.X + 4)
    fun i ⟨hw, hf⟩ => ?_
  · cases hx : bitDecode (α := Input) x <;> simp [minMaxDisjointConnectingPathsDec, hx]
  · obtain ⟨hw, hg⟩ := check_iff.mp h
    exact ⟨hw, sound hw hg⟩
  · obtain ⟨p, q, hg, hp, hq⟩ := complete hw hf
    refine ⟨(p, q), check_iff.mpr ⟨hw, hg⟩, ?_⟩
    have h₁ := route_size hg.1 hp
    have h₂ := route_size hg.2.1 hq
    rw [PolyRaw.length_encode_prod]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    omega

end MetaMathlibExt.Complexity.NPComplete.MinMaxDisjointConnectingPaths
