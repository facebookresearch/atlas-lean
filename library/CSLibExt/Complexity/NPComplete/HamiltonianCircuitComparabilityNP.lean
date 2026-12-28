/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedDefs
public import MathlibExt.Combinatorics.SimpleGraph.Comparability
import CSLibExt.Complexity.NPComplete.ThreeColorabilityRegularHamiltonianMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.InducedPathMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Hamiltonian circuits in comparability graphs belong to NP

`hamiltonianCircuitComparabilityDec` belongs to NP. Its yes-instances are bitstrings encoding a
well-formed simple edge list on at least three vertices whose graph is both Hamiltonian and a
comparability graph. Malformed inputs are no-instances.

## References

- [Garey and Johnson, *Computers and Intractability* (GT37)][garey1979computers]
  (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitComparability

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
open ThreeColorabilityRegularHamiltonian (cycleCheck polyCycleCheck hamiltonian_of_cycleCheck
  cycleCheck_of_isHamiltonianCycle)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode polyConst polyFromRaw)

@[expose] public section

/-- Well-formedness of an instance: a well-formed HAMILTONIAN CIRCUIT instance (a simple edge
list on `Fin n`, `n > 0`) whose graph is a comparability graph. -/
def WellFormed (i : HamiltonianCycleUndirectedInstance) : Prop :=
  HamiltonianCycleUndirected.WellFormed i ∧
    ComparabilityGraphSandwich.IsComparabilityGraph (Graph i)

open Classical in
/-- HAMILTONIAN CIRCUIT on comparability graphs as a decision problem over bitstrings. -/
noncomputable def hamiltonianCircuitComparabilityDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := HamiltonianCycleUndirectedInstance) x with
  | some i => decide (WellFormed i ∧ HamiltonianCycleUndirectedFeasible i)
  | none => false

end

private abbrev Data := HamiltonianCycleUndirectedInstance × List ℕ × List Bool

private def orient (e : ℕ × ℕ) (b : Bool) : ℕ × ℕ := if b then e else e.swap

private def arcs (es : List (ℕ × ℕ)) (bs : List Bool) : List (ℕ × ℕ) := es.zipWith orient bs

-- Build one row per source by marking the destinations reached by arcs from that source.
private def row (n u : ℕ) (rs : List (ℕ × ℕ)) : Array Bool :=
  rs.foldr (fun e a => if e.1 = u then a.setIfInBounds e.2 true else a) (Array.replicate n false)

private def transitiveCheck (n : ℕ) (rs : List (ℕ × ℕ)) : Bool :=
  let table := Array.ofFn fun u : Fin n => row n u rs
  let dir := fun u v => (table.getD u #[]).getD v false
  let vertices := List.range n
  vertices.all fun u => vertices.all fun v => !dir u v ||
    vertices.all fun w => !dir v w || dir u w

private theorem size_row (n u : ℕ) (rs : List (ℕ × ℕ)) : (row n u rs).size = n := by
  induction rs with
  | nil => simp [row]
  | cons e rs ih =>
    change (if e.1 = u then (row n u rs).setIfInBounds e.2 true else row n u rs).size = n
    split <;> simp [ih]

private theorem row_spec {n u v : ℕ} (hv : v < n) (rs : List (ℕ × ℕ)) :
    (row n u rs).getD v false = decide ((u, v) ∈ rs) := by
  induction rs with
  | nil => simp [row, Array.getD_eq_getD_getElem?, hv]
  | cons e rs ih =>
    rcases e with ⟨a, b⟩
    change (if a = u then (row n u rs).setIfInBounds b true else row n u rs).getD v false = _
    by_cases ha : a = u
    · subst a
      by_cases hb : b = v
      · subst b
        simp [Array.getD_eq_getD_getElem?, size_row, hv]
      · simpa [Array.getD_eq_getD_getElem?, hb, Ne.symm hb] using ih
    · simp [ha, Ne.symm ha, ih]

private def scan (vs : List ℕ) (rs : List (ℕ × ℕ)) : Bool :=
  let dir := fun u v => decide ((u, v) ∈ rs)
  vs.all fun u => vs.all fun v => !dir u v || vs.all fun w => !dir v w || dir u w

private theorem transitiveCheck_eq (n : ℕ) (rs : List (ℕ × ℕ)) :
    transitiveCheck n rs = scan (List.range n) rs := by
  have cell {u v : ℕ} (hu : u < n) (hv : v < n) :
      ((Array.ofFn fun i : Fin n => row n i rs).getD u #[]).getD v false =
        decide ((u, v) ∈ rs) := by
    rw [Array.getD_eq_getD_getElem? (xs := Array.ofFn _), Array.getElem?_ofFn, dite_eq_left hu]
    exact row_spec hv rs
  apply Bool.eq_iff_iff.mpr
  simp only [transitiveCheck, scan, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true']
  refine forall_congr' fun u => forall_congr' fun hu =>
    forall_congr' fun v => forall_congr' fun hv => ?_
  rw [cell hu hv]
  refine or_congr Iff.rfl (forall_congr' fun w => forall_congr' fun hw => ?_)
  rw [cell hv hw, cell hu hw]

private theorem transitiveCheck_iff {n : ℕ} {rs : List (ℕ × ℕ)} :
    transitiveCheck n rs = true ↔ ∀ u v w : Fin n, (u.val, v.val) ∈ rs →
      (v.val, w.val) ∈ rs → (u.val, w.val) ∈ rs := by
  simp only [transitiveCheck_eq, scan, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, or_iff_not_imp_left, not_not,
    Fin.forall_iff]
  exact ⟨fun h u hu v hv w hw huv => h u hu v hv huv w hw,
    fun h u hu v hv huv w hw => h u hu v hv w hw huv⟩

private theorem underlying {es : List (ℕ × ℕ)} {bs : List Bool} (hl : bs.length = es.length)
    {u v : ℕ} : ((u, v) ∈ arcs es bs ∨ (v, u) ∈ arcs es bs) ↔ ((u, v) ∈ es ∨ (v, u) ∈ es) := by
  induction es generalizing bs with
  | nil => simp_all [arcs]
  | cons e es ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      have h := ih (bs := bs) (by simpa only [List.length_cons, Nat.add_right_cancel_iff] using hl)
      rcases e with ⟨a, c⟩
      cases b <;> simp only [arcs, List.zipWith_cons_cons, orient, Bool.false_eq_true,
        ↓reduceIte, Prod.swap_prod_mk, List.mem_cons, Prod.mk.injEq] at h ⊢ <;> tauto

private theorem orientation_sound {n : ℕ} {es : List (ℕ × ℕ)} {bs : List Bool}
    (hw : HamiltonianCycleUndirected.WellFormed (n, es)) (hl : bs.length = es.length)
    (ht : transitiveCheck n (arcs es bs) = true) :
    ComparabilityGraphSandwich.IsComparabilityGraph (Graph (n, es)) := by
  let r (u v : Fin n) := (u.val, v.val) ∈ arcs es bs
  have irr (u : Fin n) : ¬r u u := by
    intro h
    rcases (underlying hl (u := u.val) (v := u.val)).mp (.inl h) with he | he <;>
      exact (hw.2.2 _ he).2.2.1 rfl
  refine ⟨r, { irrefl := irr, trans := transitiveCheck_iff.mp ht }, fun u v => ?_⟩
  change (u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es)) ↔ r u v ∨ r v u
  rw [← underlying hl]
  refine and_iff_right_of_imp ?_
  rintro (h | h) rfl <;> exact irr u h

private theorem orientation_complete {n : ℕ} {es : List (ℕ × ℕ)}
    (hw : HamiltonianCycleUndirected.WellFormed (n, es))
    (hc : ComparabilityGraphSandwich.IsComparabilityGraph (Graph (n, es))) :
    ∃ bs : List Bool, bs.length = es.length ∧ transitiveCheck n (arcs es bs) = true := by
  classical
  obtain ⟨r, ho, adj⟩ := hc
  let R (e : ℕ × ℕ) := ∃ u v : Fin n, e = (u.val, v.val) ∧ r u v
  have spec (u v : Fin n) : R (u.val, v.val) ↔ r u v := by
    refine ⟨?_, fun h => ⟨u, v, rfl, h⟩⟩
    rintro ⟨a, b, he, hab⟩
    obtain rfl : u = a := Fin.ext (Prod.mk.inj he).1
    obtain rfl : v = b := Fin.ext (Prod.mk.inj he).2
    exact hab
  let bit (e : ℕ × ℕ) := decide (R e)
  let bs := es.map bit
  have hl : bs.length = es.length := List.length_map bit
  have forward {e} (he : e ∈ arcs es bs) : R e := by
    rw [arcs, List.zipWith_map_right, List.zipWith_self] at he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp he
    obtain ⟨ha, hb, hne, -⟩ := hw.2.2 (a, b) hab
    let u : Fin n := ⟨a, ha⟩
    let v : Fin n := ⟨b, hb⟩
    have hadj : (Graph (n, es)).Adj u v := ⟨fun h => hne (congrArg Fin.val h), .inl hab⟩
    by_cases h : R (a, b)
    · simp [orient, bit, h]
    · have hrev := ((adj u v).mp hadj).resolve_left (fun huv => h ((spec u v).mpr huv))
      simpa [orient, bit, h] using (spec v u).mpr hrev
  have mem (u v : Fin n) : (u.val, v.val) ∈ arcs es bs ↔ r u v := by
    refine ⟨fun h => (spec u v).mp (forward h), fun huv => ?_⟩
    have hadj := (adj u v).mpr (.inl huv)
    refine ((underlying hl (u := u.val) (v := v.val)).mpr hadj.2).resolve_right fun h => ?_
    exact ho.irrefl u (ho.trans u v u huv ((spec v u).mp (forward h)))
  refine ⟨bs, hl, transitiveCheck_iff.mpr fun u v w huv hvw => ?_⟩
  exact (mem u w).mpr (ho.trans u v w ((mem u v).mp huv) ((mem v w).mp hvw))

private def fits (i : HamiltonianCycleUndirectedInstance) : Bool :=
  decide (3 ≤ i.1) && decide (i.1 ≤ 2 * i.2.length)

private def body (i : HamiltonianCycleUndirectedInstance) (c : List ℕ × List Bool) : Bool :=
  decide (c.1.length = i.1) && decide (c.2.length = i.2.length) &&
    GraphColoring.Verification.ok i.1 i.1 i.2 i.2 &&
    cycleCheck (bitEncode i.1) (bitEncode i.2) (bitEncode c.1) &&
    transitiveCheck c.1.length (arcs i.2 c.2)

/-- Check a Hamiltonian circuit listing and a transitive orientation of a simple edge list.
A true bit keeps its input edge as listed; a false bit reverses it. -/
public def verifyCertificate (i : HamiltonianCycleUndirectedInstance) (c : List ℕ × List Bool) :
    Bool := fits i && body i c

private theorem sound {n : ℕ} {es : List (ℕ × ℕ)} {c : List ℕ × List Bool}
    (h : verifyCertificate (n, es) c = true) :
    WellFormed (n, es) ∧ HamiltonianCycleUndirectedFeasible (n, es) := by
  simp only [verifyCertificate, fits, body, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h₃, -⟩, ⟨⟨⟨⟨hlen, hbits⟩, hg⟩, hcycle⟩, ht⟩⟩ := h
  have he := (GraphColoring.Verification.sound hg).1
  have hw : HamiltonianCycleUndirected.WellFormed (n, es) := ⟨by omega, he⟩
  have hh := hamiltonian_of_cycleCheck (Computability.decode_encodeNat n)
    (bitDecode_bitEncode es) he hcycle
  exact ⟨⟨hw, orientation_sound hw hbits (hlen ▸ ht)⟩, h₃, hh.1⟩

-- Each edge occupies its outer frame and, inside that, at least the first endpoint's delimiter.
private theorem endpoint_bits {x : List Bool} {n : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es)) : 2 * es.length ≤ x.length := by
  obtain ⟨p, r, rfl, -, hr⟩ := decoded_pair_parts hx
  suffices 2 * es.length ≤ r.length by simp only [List.length_append]; omega
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hr
  rw [blocks_decode_sound hb]
  have pairs := List.mapM_eq_some_iff_forall₂.mp hm
  clear hx hr hb hm
  induction pairs with
  | nil => simp
  | cons he _ ih =>
    obtain ⟨s, t, rfl, -, -⟩ := decoded_pair_parts he
    simp only [List.length_cons, List.map_cons, List.flatten_cons, List.length_append,
      length_delimit]
    omega

private theorem complete {x : List Bool} {n : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es)) (hw : WellFormed (n, es))
    (hf : HamiltonianCycleUndirectedFeasible (n, es)) :
    ∃ c : List ℕ × List Bool, (bitEncode c).length ≤ 8 * (x.length + 1) ^ 2 ∧
      verifyCertificate (n, es) c = true := by
  obtain ⟨hn, hh⟩ := hf
  change 3 ≤ n at hn
  obtain ⟨a, p, hp⟩ := hh (by rw [Fintype.card_fin]; omega)
  cases p with
  | nil => exact (hp.ne_nil rfl).elim
  | cons h q =>
    let vs := q.support.map Fin.val
    have hcycle := cycleCheck_of_isHamiltonianCycle (K := n) (Computability.decode_encodeNat n)
      (bitDecode_bitEncode es) h q hp
    have he : GraphColoring.WellFormed (n, es, n) := hw.1.2
    have ends := (hamiltonian_of_cycleCheck (Computability.decode_encodeNat n)
      (bitDecode_bitEncode es) he hcycle).2
    have hsub : List.range n ⊆ es.map Prod.fst ++ es.map Prod.snd :=
      fun v hv => ends ⟨v, List.mem_range.mp hv⟩
    have hnE : n ≤ 2 * es.length := by
      simpa [two_mul] using (List.nodup_range.subperm hsub).length_le
    have hlen : vs.length = n := by
      simpa only [vs, List.length_map, SimpleGraph.Walk.length_support,
        SimpleGraph.Walk.length_cons, Fintype.card_fin] using hp.length_eq
    obtain ⟨bs, hb, ht⟩ := orientation_complete hw.1 hw.2
    refine ⟨(vs, bs), ?_, ?_⟩
    · have hE := endpoint_bits hx
      have hsize := bounded_nat_list_encode_length_le vs n hlen.le (by simp [vs])
      rw [PolyRaw.encode_pair, List.length_append, length_delimit, length_bitEncode_bits, hb]
      have hnx := hnE.trans hE
      have hmul := Nat.mul_le_mul hnx (show 2 * n + 1 ≤ 2 * x.length + 1 by omega)
      nlinarith
    · change cycleCheck (bitEncode n) (bitEncode es) (bitEncode vs) = true at hcycle
      simp only [verifyCertificate, fits, body, hn, hnE, hlen, hb, InducedPath.ok_self he, hcycle,
        ht, decide_true, Bool.true_and]

/-! ### Polynomial time on the encoded input and certificate -/

private theorem polyAll {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun z : α × β => p z.1 z.2)) : PolyRaw (fun a => (l a).all (p a)) := by
  have test := polyAllF (P := fun _ xs => xs.headD false) (polyHead polyAfterFrame)
    (polyConst []) polyId
  have agg : PolyRaw (fun v : List Bool => v.all id) := by
    refine ⟨_, test.comp polyEncode, fun v => congrArg bitEncode ?_⟩
    apply allF_decode (bitDecode_bitEncode v)
    intro b a hb
    rw [bool_eq_of_decode hb]
    rfl
  exact (hl.listMap hp).comp agg |>.congr fun a => by simp

private theorem polyMem {α : Type} [BitstringEncoding α] {r : α → List (ℕ × ℕ)} {u v : α → ℕ}
    (hr : PolyRaw r) (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw (fun a => decide ((u a, v a) ∈ r a)) := by
  have neg : PolyRaw Bool.not := PolyRaw.boolOp (fun a _ => !a) PolyRaw.id PolyRaw.id
  have eq : PolyRaw (fun z : α × ℕ × ℕ => decide (z.2.1 = u z.1) && decide (z.2.2 = v z.1)) :=
    PolyRaw.boolOp Bool.and (((PolyRaw.snd.comp PolyRaw.fst).pair (PolyRaw.fst.comp hu)).comp
      PolyRaw.natEq)
      (((PolyRaw.snd.comp PolyRaw.snd).pair (PolyRaw.fst.comp hv)).comp PolyRaw.natEq)
  refine ((polyAll (p := fun a e => !(decide (e.1 = u a) && decide (e.2 = v a))) hr
    (eq.comp neg)).comp neg).congr fun a => ?_
  rw [Bool.eq_iff_iff]
  simp [← Bool.not_eq_true, List.all_eq_true, Prod.ext_iff, List.mem_iff_getElem]

private theorem polyScan {α : Type} [BitstringEncoding α] {l : α → List ℕ} {r : α → List (ℕ × ℕ)}
    (hl : PolyRaw l) (hr : PolyRaw r) : PolyRaw (fun a => scan (l a) (r a)) := by
  unfold scan
  apply polyAll hl
  apply polyAll (PolyRaw.fst.comp hl)
  have hctx : PolyRaw (fun z : (α × ℕ) × ℕ => z.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have hu : PolyRaw (fun z : (α × ℕ) × ℕ => z.1.2) := PolyRaw.fst.comp PolyRaw.snd
  apply PolyRaw.boolOp (fun b c => !b || c) (polyMem (hctx.comp hr) hu PolyRaw.snd)
  apply polyAll (hctx.comp hl)
  exact PolyRaw.boolOp (fun b c => !b || c)
    (polyMem (PolyRaw.fst.comp (hctx.comp hr)) (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd)
    (polyMem (PolyRaw.fst.comp (hctx.comp hr)) (PolyRaw.fst.comp hu) PolyRaw.snd)

private theorem polyOrientation : PolyRaw (fun z : Data =>
    transitiveCheck z.2.1.length (arcs z.1.2 z.2.2)) := by
  have he : PolyRaw (fun z : Data => z.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have hb : PolyRaw (fun z : Data => z.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have hv : PolyRaw (fun z : Data => z.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have hs : PolyRaw (fun p : ℕ × ℕ => p.swap) := PolyRaw.snd.pair PolyRaw.fst
  have hd : PolyRaw (Function.uncurry orient) :=
    PolyRaw.ite PolyRaw.snd PolyRaw.fst (PolyRaw.fst.comp hs)
  have hr : PolyRaw (fun z : Data => arcs z.1.2 z.2.2) := by
    refine (PolyRaw.listMap (f := fun _ e => Function.uncurry orient e)
      ((he.pair hb).comp PolyRaw.zip) (PolyRaw.snd.comp hd)).congr fun z => ?_
    exact List.map_uncurry_zip_eq_zipWith
  exact (polyScan (hv.comp PolyRaw.rangeLength) hr).congr fun z => (transitiveCheck_eq ..).symm

private theorem polyCertificate : PolyRaw (fun z : Data => verifyCertificate z.1 z.2) := by
  have hn : PolyRaw (fun z : Data => z.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have he : PolyRaw (fun z : Data => z.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have hv : PolyRaw (fun z : Data => z.2.1.length) := (PolyRaw.snd.comp PolyRaw.fst).comp
    PolyRaw.length
  have hb : PolyRaw (fun z : Data => z.2.2.length) := (PolyRaw.snd.comp PolyRaw.snd).comp
    PolyRaw.length
  have hle : PolyRaw (fun z : Data => decide (z.1.1 ≤ 2 * z.1.2.length)) := by
    have test := ((((he.append he).comp PolyRaw.length).pair hn).comp PolyRaw.natLt)
    refine (PolyRaw.boolOp (fun b _ => !b) test test).congr fun z => ?_
    rw [Bool.eq_iff_iff]
    simp [two_mul]
  have h₃ : PolyRaw (fun z : Data => decide (3 ≤ z.1.1)) :=
    (((PolyRaw.const 2).pair hn).comp PolyRaw.natLt).congr fun _ => rfl
  have f := polyFirstFrame
  have a := polyAfterFrame
  have N := f.comp f
  have E := f.comp a
  have W := a.comp f
  have hc : PolyRaw (fun z : Data => cycleCheck (bitEncode z.1.1) (bitEncode z.1.2)
      (bitEncode z.2.1)) := by
    refine ⟨_, (polyCycleCheck N E W).comp polyEncode, fun ⟨⟨n, es⟩, vs, bs⟩ => ?_⟩
    simp only [Function.comp_apply, PolyRaw.encode_pair, firstFrame_delimit, afterFrame_delimit]
  have hg : PolyRaw (fun z : Data => GraphColoring.Verification.ok z.1.1 z.1.1 z.1.2 z.1.2) := by
    have machine := (StreamScan.polyPair (polyPack N (polyPack E N)) E).comp
      GraphColoring.Verification.isPolyTime_gcCheck
    refine ⟨_, machine.comp polyEncode, fun ⟨⟨n, es⟩, vs, bs⟩ => ?_⟩
    simp only [Function.comp_apply, PolyRaw.encode_pair, firstFrame_delimit, afterFrame_delimit]
    change bitEncode (GraphColoring.Verification.gcCheck (bitEncode (n, es, n)) (bitEncode es)) = _
    simp only [GraphColoring.Verification.gcCheck, bitDecode_bitEncode]
  have sizes := PolyRaw.boolOp Bool.and ((hv.pair hn).comp PolyRaw.natEq)
    ((hb.pair (he.comp PolyRaw.length)).comp PolyRaw.natEq)
  exact PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and h₃ hle)
    (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and sizes hg) hc)
      polyOrientation)

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := HamiltonianCycleUndirectedInstance) q.1).elim false fun i =>
    fits i && (bitDecode (α := List ℕ × List Bool) q.2).elim false (body i)

private theorem verify_eq (x w : List Bool) : verify (x, w) =
    (bitDecode (α := Data) (delimit x ++ w)).elim false (fun z => verifyCertificate z.1 z.2) := by
  rw [GraphColoring.Verification.Top.decode_delimit_append]
  cases hi : bitDecode (α := HamiltonianCycleUndirectedInstance) x <;>
    cases hc : bitDecode (α := List ℕ × List Bool) w <;> simp [verify, hi, hc, verifyCertificate]

private theorem polyVerify : IsPolyTime verify := by
  have canonical : PolyCanonical Data := polyCanonical_prod
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_prod
      polyCanonical_nat polyCanonical_nat)))
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
      (polyCanonical_list polyCanonical_bool))
  have decodable : PolyDecodable Data := polyDecodable_prod
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_prod
      polyDecodable_nat polyDecodable_nat)))
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list polyDecodable_bool))
  have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks ..
  have pack := polyPack (polyFirstFrame.comp unframe) (polyAfterFrame.comp unframe)
  refine polyFromRaw (pack.comp (polyCertificate.decodeElim canonical decodable false)) ?_
  rintro ⟨x, w⟩
  simp only [PolyRaw.encode_pair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify_eq]

/-- **HAMILTONIAN CIRCUIT on comparability graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem hamiltonianCircuitComparability_mem_NP :
    hamiltonianCircuitComparabilityDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 8 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x with
  | none => simp [hamiltonianCircuitComparabilityDec, hx, verify_eq,
      GraphColoring.Verification.Top.decode_delimit_append]
  | some i =>
    obtain ⟨n, es⟩ := i
    simp only [hamiltonianCircuitComparabilityDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hlen, hcheck⟩ := complete hx hw hf
      exact ⟨bitEncode c, by simpa using hlen, by simpa [verify_eq,
        GraphColoring.Verification.Top.decode_delimit_append, hx] using hcheck⟩
    · rintro ⟨w, -, hv⟩
      cases hc : bitDecode (α := List ℕ × List Bool) w with
      | none => simp [verify_eq, GraphColoring.Verification.Top.decode_delimit_append, hx, hc] at hv
      | some c => exact sound (c := c) (by simpa [verify_eq,
          GraphColoring.Verification.Top.decode_delimit_append, hx, hc] using hv)

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitComparability
