/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetBipartiteMaxDegreeThreeDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Tactic.Linarith

/-!
# DOMINATING SET on bipartite graphs of maximum degree three belongs to NP

The vertex count is binary, so even a smallest dominating set may be exponentially large:
think of an edgeless graph. Instead the certificate lists the vertices *outside* a dominating
set of size exactly `K`. Each of these vertices occurs in an edge. Two endpoint lists, checked
against the input, let us count degrees by multiplicity. The sparse GRAPH COLORING verifier
checks the edge format and a two-colouring.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetBipartiteMaxDegreeThree

open DominatingSet MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod)
open DecodedInputTests

private abbrev Edges := List (ℕ × ℕ)
private abbrev Bits := List Bool

/-! ## Counting degrees and certifying the complement -/

private def arcs (es : Edges) : Edges := es ++ es.map Prod.swap

private theorem mem_arcs {es : Edges} {a b : ℕ} :
    (a, b) ∈ arcs es ↔ (a, b) ∈ es ∨ (b, a) ∈ es := by
  simp [arcs]

private theorem arc_spec {i : DominatingSetInstance} (hw : DominatingSet.WellFormed i)
    {a b : ℕ} (h : (a, b) ∈ arcs i.2.1) : a < i.1 ∧ b < i.1 ∧ a ≠ b := by
  rcases mem_arcs.mp h with he | he
  · obtain ⟨ha, hb, hab, -⟩ := hw.2 _ he
    exact ⟨ha, hb, hab⟩
  · obtain ⟨hb, ha, hba, -⟩ := hw.2 _ he
    exact ⟨ha, hb, Ne.symm hba⟩

open Classical in
private theorem degree_count {i : DominatingSetInstance} (hw : DominatingSet.WellFormed i)
    (v : Fin i.1) : (Graph i).degree v = ((arcs i.2.1).map Prod.fst).count v.val := by
  have hnd : (arcs i.2.1).Nodup := by
    refine List.nodup_append.mpr ⟨hw.1, hw.1.map Prod.swap_injective, ?_⟩
    intro e he f hf h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
    subst e
    exact (hw.2 _ hp).2.2.2 he
  rw [← SimpleGraph.card_neighborFinset_eq_degree, List.count_eq_countP, List.countP_map,
    List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
  refine Finset.card_bij (fun u _ => (v.val, u.val)) ?_ ?_ ?_
  · intro u hu
    have h := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨mem_arcs.mpr h.2, by simp⟩)
  · exact fun _ _ _ _ he => Fin.ext (Prod.mk.inj he).2
  · rintro ⟨a, b⟩ hab
    obtain ⟨he, ha⟩ := List.mem_filter.mp (List.mem_toFinset.mp hab)
    change (a == v.val) = true at ha
    have : a = v.val := by simpa using ha
    subst a
    obtain ⟨-, hb, hne⟩ := arc_spec hw he
    exact ⟨⟨b, hb⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr
      ⟨fun h => hne (congrArg Fin.val h), mem_arcs.mp he⟩, rfl⟩

private def endpoints (es : Edges) : List ℕ := es.map Prod.fst ++ es.map Prod.snd

private theorem endpoints_eq (es : Edges) : endpoints es = (arcs es).map Prod.fst := by
  simp [arcs, endpoints, Function.comp_def]

open Classical in
private theorem degree_iff {i : DominatingSetInstance} (hw : DominatingSet.WellFormed i) :
    (∀ v, (Graph i).degree v ≤ 3) ↔ ∀ a, (endpoints i.2.1).count a ≤ 3 := by
  rw [endpoints_eq]
  constructor
  · intro hd a
    by_cases h : a ∈ (arcs i.2.1).map Prod.fst
    · obtain ⟨⟨a, b⟩, he, rfl⟩ := List.mem_map.mp h
      exact (degree_count hw ⟨a, (arc_spec hw he).1⟩) ▸ hd ⟨a, (arc_spec hw he).1⟩
    · simp [List.count_eq_zero_of_not_mem h]
  · intro h v
    rw [degree_count hw]
    exact h _

/-- Every excluded vertex has an edge crossing out of the excluded list. -/
private def Crosses (es : Edges) (d : List ℕ) : Prop :=
  ∀ a ∈ d, ∃ b ∉ d, (a, b) ∈ arcs es

private theorem complement_sound {i : DominatingSetInstance} (hw : DominatingSet.WellFormed i)
    {d : List ℕ} (hd : d.Nodup) (hc : Crosses i.2.1 d) (hk : i.2.2 + d.length = i.1) :
    DominatingSetFeasible i := by
  let t := Finset.univ.filter fun v : Fin i.1 => v.val ∈ d
  have ht (v : Fin i.1) : v ∈ t ↔ v.val ∈ d := by simp [t]
  have hcard : t.card = d.toFinset.card := by
    refine Finset.card_bij (fun v _ => v.val) (fun v hv => List.mem_toFinset.mpr ((ht v).mp hv))
      (fun _ _ _ _ h => Fin.ext h) ?_
    intro a ha
    have ha' := List.mem_toFinset.mp ha
    obtain ⟨b, -, he⟩ := hc a ha'
    exact ⟨⟨a, (arc_spec hw he).1⟩, (ht _).mpr ha', rfl⟩
  refine ⟨tᶜ, ?_, fun v => ?_⟩
  · rw [Finset.card_compl, Fintype.card_fin, hcard, List.toFinset_card_of_nodup hd]
    omega
  · rw [Finset.mem_compl, ht]
    by_cases hv : v.val ∈ d
    · obtain ⟨b, hb, he⟩ := hc _ hv
      obtain ⟨-, hlt, hne⟩ := arc_spec hw he
      exact Or.inr ⟨⟨b, hlt⟩, Finset.mem_compl.mpr (mt (ht _).mp hb),
        SimpleGraph.Adj.symm (G := Graph i) (u := v) (v := ⟨b, hlt⟩)
          ⟨fun h => hne (congrArg Fin.val h), mem_arcs.mp he⟩⟩
    · exact Or.inl hv

private theorem complement_complete {i : DominatingSetInstance} (hk : i.2.2 ≤ i.1)
    (hf : DominatingSetFeasible i) :
    ∃ d : List ℕ, d.Nodup ∧ Crosses i.2.1 d ∧ i.2.2 + d.length = i.1 := by
  obtain ⟨s, hs, hdom⟩ := hf
  have hle : i.1 - i.2.2 ≤ sᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq hle
  refine ⟨t.toList.map Fin.val, t.nodup_toList.map Fin.val_injective, ?_, ?_⟩
  · intro a ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    have hvs := Finset.mem_compl.mp (ht (Finset.mem_toList.mp hv))
    obtain ⟨u, hu, hadj⟩ := (hdom v).resolve_left hvs
    refine ⟨u.val, ?_, mem_arcs.mpr hadj.symm.2⟩
    intro h
    obtain ⟨w, hw, he⟩ := List.mem_map.mp h
    have : w = u := Fin.ext he
    subst w
    exact Finset.mem_compl.mp (ht (Finset.mem_toList.mp hw)) hu
  · rw [List.length_map, Finset.length_toList, hcard]
    omega

/-! ## Tests on decoded inputs -/

private abbrev Certificate := Edges × List ℕ × List ℕ × List ℕ

private def Valid (i : DominatingSetInstance) (c : Certificate) : Prop :=
  GraphColoring.Verification.ok i.1 2 i.2.1 c.1 = true ∧ 0 < i.2.2 ∧
    c.2.1 = i.2.1.map Prod.fst ∧ c.2.2.1 = i.2.1.map Prod.snd ∧
    (∀ a, (c.2.1 ++ c.2.2.1).count a ≤ 3) ∧ c.2.2.2.Nodup ∧
    Crosses i.2.1 c.2.2.2 ∧ i.2.2 + c.2.2.2.length = i.1

-- Count only vertices in the endpoint lists: all other counts are zero.
private def checkFields (z : DominatingSetInstance × Certificate) : Bool :=
  let es := z.1.2.1
  let us := z.2.2.1
  let vs := z.2.2.2.1
  let ds := z.2.2.2.2
  decide (0 < z.1.2.2) && decide (us = es.map Prod.fst) && decide (vs = es.map Prod.snd) &&
    (us ++ vs).all (fun a => decide ((us ++ vs).count a < 4)) && decide (ds.dedup = ds) &&
    ds.all (fun a => (arcs es).any fun e => decide (e.1 = a) && !decide (e.2 ∈ ds)) &&
    decide (z.1.2.2 + ds.length = z.1.1)

private def verify (q : Bits × Bits) : Bool :=
  match bitDecode (α := DominatingSetInstance) q.1, bitDecode (α := Certificate) q.2 with
  | some i, some c => GraphColoring.Verification.ok i.1 2 i.2.1 c.1 && checkFields (i, c)
  | _, _ => false

private theorem verify_iff {x w : Bits} {n k : ℕ} {es cs : Edges} {us vs ds : List ℕ}
    (hx : bitDecode x = some (n, es, k)) (hw : bitDecode w = some (cs, us, vs, ds)) :
    verify (x, w) = true ↔ Valid (n, es, k) (cs, us, vs, ds) := by
  have degree : (∀ a ∈ us ++ vs, (us ++ vs).count a < 4) ↔ ∀ a, (us ++ vs).count a ≤ 3 := by
    refine ⟨fun h a => ?_, fun h a _ => Nat.lt_succ_of_le (h a)⟩
    by_cases ha : a ∈ us ++ vs
    · exact Nat.le_of_lt_succ (h _ ha)
    · simp [List.count_eq_zero_of_not_mem ha]
  have exits : (∀ a ∈ ds, ∃ e ∈ arcs es, e.1 = a ∧ e.2 ∉ ds) ↔ Crosses es ds := by
    constructor
    · intro h a ha
      obtain ⟨⟨u, v⟩, he, rfl, hv⟩ := h a ha
      exact ⟨v, hv, he⟩
    · intro h a ha
      obtain ⟨b, hb, he⟩ := h a ha
      exact ⟨(a, b), he, rfl, hb⟩
  simp only [verify, hx, hw, checkFields, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, degree, List.dedup_eq_self,
    exits, Valid, and_assoc]

private theorem checkPoly (hi : PolyDecodable DominatingSetInstance)
    (hc : PolyDecodable Certificate) :
    Checks (fun z : DominatingSetInstance × Certificate => Valid z.1 z.2) := by
  have h : Reads (fun z : DominatingSetInstance × Certificate => z) := Reads.self
  have hgc : Checks (fun z : DominatingSetInstance × Certificate =>
      GraphColoring.Verification.ok z.1.1 2 z.1.2.1 z.2.1 = true) := by
    obtain ⟨I, hp, hi⟩ := h.fst.fst.pair (h.fst.snd.fst.pair (Reads.const 2))
    obtain ⟨C, hq, hc⟩ := h.snd.fst
    refine ⟨_, (polyPair hp hq).comp GraphColoring.Verification.isPolyTime_gcCheck, ?_⟩
    intro s z hs
    simp only [Function.comp_apply, GraphColoring.Verification.gcCheck, hi hs, hc hs]
  have raw : PolyRaw checkFields := by
    unfold checkFields arcs
    rw [show (Prod.swap : ℕ × ℕ → ℕ × ℕ) = fun p => (p.2, p.1) from rfl]
    simp only [List.count_eq_length_filter, beq_eq_decide]
    fun_prop
  have fields : Checks (fun z => checkFields z = true) := by
    have n := polyCanonical_nat
    have es := polyCanonical_list (polyCanonical_prod n n)
    have l := polyCanonical_list n
    have input := polyCanonical_prod n (polyCanonical_prod es n)
    have cert := polyCanonical_prod es (polyCanonical_prod l (polyCanonical_prod l l))
    refine ⟨_, raw.decodeElim (polyCanonical_prod input cert) (polyDecodable_prod hi hc) false,
      fun hs => ?_⟩
    simp only [hs, Option.elim_some]
  obtain ⟨test, hp, he⟩ := hgc.and fields
  refine ⟨test, hp, ?_⟩
  rintro s ⟨⟨n, es, k⟩, cs, us, vs, ds⟩ hs
  rw [he hs]
  simpa only [verify, bitDecode_bitEncode, Bool.and_eq_true] using
    verify_iff (bitDecode_bitEncode (n, es, k)) (bitDecode_bitEncode (cs, us, vs, ds))

/-! ## The quadratic certificate bound -/

private theorem certificate_length {x : Bits} {n k : ℕ} {es cs : Edges} {ds : List ℕ}
    (hx : bitDecode x = some (n, es, k)) (hw : DominatingSet.WellFormed (n, es, k))
    (hcs : cs.length = es.length) (hc : ∀ c ∈ cs, c.1 < 2 * es.length ∧ c.2 < 2 * es.length)
    (hd : ds.Nodup) (hcross : Crosses es ds) :
    (bitEncode (cs, es.map Prod.fst, es.map Prod.snd, ds)).length ≤ 64 * (x.length + 1) ^ 2 := by
  have hm := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
    have h := length_normalizeNat_le p
    rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat, Option.some.inj hp] at h
    rw [List.length_append, length_delimit]
    omega
  have hs : ds ⊆ endpoints es := by
    intro a ha
    obtain ⟨b, -, he⟩ := hcross _ ha
    rw [endpoints_eq]
    exact List.mem_map.mpr ⟨(a, b), he, rfl⟩
  have hb (a : ℕ) (ha : a ∈ endpoints es) : a.size ≤ x.length + 1 := by
    rw [endpoints_eq] at ha
    obtain ⟨⟨u, v⟩, he, rfl⟩ := List.mem_map.mp ha
    exact (Nat.size_le_size (arc_spec hw he).1.le).trans hn
  have hl := hd.length_le_of_subset hs
  simp only [endpoints, List.length_append, List.length_map] at hl
  have hd' := list_nat_encode_length_le ds (x.length + 1) fun a ha => hb a (hs ha)
  have hf := list_nat_encode_length_le (es.map Prod.fst) (x.length + 1)
    fun a ha => hb a (List.mem_append_left _ ha)
  have hg := list_nat_encode_length_le (es.map Prod.snd) (x.length + 1)
    fun a ha => hb a (List.mem_append_right _ ha)
  have hcol := GraphColoring.Verification.witness_length_le cs _ hc
  simp only [length_bitEncode_prod, List.length_map, hcs] at hf hg hcol ⊢
  nlinarith [Nat.mul_le_mul_right (2 * (x.length + 1) + 1) hl,
    Nat.mul_le_mul_right (x.length + 1) hm, Nat.mul_le_mul hm hm]

/-- **DOMINATING SET on bipartite graphs of maximum degree 3 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem dominatingSetBipartiteMaxDegreeThree_mem_NP :
    dominatingSetBipartiteMaxDegreeThreeDec ∈ Cslib.Complexity.NP := by
  have nat := polyDecodable_nat
  have edges := polyDecodable_list (polyDecodable_prod nat nat)
  have l := polyDecodable_list nat
  have hi := polyDecodable_prod nat (polyDecodable_prod edges nat)
  have hc := polyDecodable_prod edges (polyDecodable_prod l (polyDecodable_prod l l))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ DominatingSetFeasible i)
    hi hc (Polynomial.C 64 * (Polynomial.X + 1) ^ 2) (fun x => ?_) (checkPoly hi hc)
    (fun i c h => ?_) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := DominatingSetInstance) x <;>
      simp [dominatingSetBipartiteMaxDegreeThreeDec, hx]
  · obtain ⟨n, es, k⟩ := i
    obtain ⟨cs, us, vs, ds⟩ := c
    obtain ⟨hc, hp, rfl, rfl, hdeg, hd, hcross, hsize⟩ := h
    obtain ⟨hgood, hbip⟩ := GraphColoring.Verification.sound hc
    have hg : DominatingSet.WellFormed (n, es, k) := hgood
    exact ⟨⟨hg, hp, Nat.le.intro hsize, hbip, (degree_iff hg).mpr hdeg⟩,
      complement_sound hg hd hcross hsize⟩
  · obtain ⟨n, es, k⟩ := i
    obtain ⟨⟨hw, hpos, hle, hbip, hdeg⟩, hf⟩ := h
    obtain ⟨cs, hc, hlen, hsmall⟩ := GraphColoring.Verification.complete
      (n := n) (es := es) (K := 2) hw hbip
    obtain ⟨ds, hd, hcross, hsize⟩ := complement_complete hle hf
    exact ⟨(cs, es.map Prod.fst, es.map Prod.snd, ds),
      ⟨hc, hpos, rfl, rfl, (degree_iff hw).mp hdeg, hd, hcross, hsize⟩,
      by simpa using certificate_length hx hw hlen hsmall hd hcross⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetBipartiteMaxDegreeThree
