/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetLocallyConnectedDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# DOMINATING SET on locally connected graphs belongs to NP

This module proves `dominatingSetLocallyConnected_mem_NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetLocallyConnected

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open DecodedInputTests
open DominatingSet (DominatingSetInstance Graph DominatingSetFeasible)
open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise)

private abbrev Row := ℕ × ℕ × List ℕ
private abbrev Cert := List (ℕ × ℕ) × List ℕ × List Row

private def linked (E : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  !(decide (a = b)) && E.any fun e => decide (e = (a, b)) || decide (e = (b, a))

private theorem linked_iff {i : DominatingSetInstance} {a b : Fin i.1} :
    linked i.2.1 a b = true ↔ (Graph i).Adj a b := by
  simp [linked, Graph, Cslib.Complexity.Karp.edgeGraph, Fin.ext_iff, and_or_left, exists_or]

private def descent (E : List (ℕ × ℕ)) (R : List Row) (t : Row) : Bool :=
  linked E t.1 t.2.1 && R.all fun u =>
    !linked E t.1 u.1 || decide (u.1 = t.2.1) || R.any fun w =>
      linked E t.1 w.1 && linked E u.1 w.1 &&
        decide (t.2.2.getD w.1 0 < t.2.2.getD u.1 0)

private def check (i : DominatingSetInstance) (c : Cert) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 c.1 &&
    decide (0 < i.2.2) && !(decide (i.1 < i.2.2)) && !(decide (i.2.2 < c.2.1.length)) &&
    decide (c.2.2.length = i.1) && ascending Prod.fst c.2.2 (i.1, 0, []) &&
    c.2.2.all fun t => decide (t.2.1 < i.1) && descent i.2.1 c.2.2 t &&
      c.2.1.any fun u => decide (u < i.1) && (decide (u = t.1) || linked i.2.1 u t.1)

/-! ### Correctness of the checks on decoded data -/

private theorem connected_of_descent {i : DominatingSetInstance} {R : List Row}
    (cover : ∀ v : Fin i.1, ∃ t ∈ R, t.1 = v.val) (bound : ∀ t ∈ R, t.1 < i.1)
    {v r : Fin i.1} {D : List ℕ} (h : descent i.2.1 R (v.val, r.val, D) = true) :
    ((Graph i).induce ((Graph i).neighborSet v)).Connected := by
  simp only [descent, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
    decide_eq_true_eq, Bool.not_eq_true'] at h
  let N := (Graph i).neighborSet v
  let root : N := ⟨r, linked_iff.mp h.1⟩
  let H := (Graph i).induce N
  have reach : ∀ d, ∀ u : N, D.getD u.val.val 0 = d → H.Reachable u root := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro u hu
      obtain ⟨t, ht, he⟩ := cover u.val
      have step := h.2 t ht
      rw [he, linked_iff.mpr (show (Graph i).Adj v u.val from u.property)] at step
      rcases step with (hf | hr) | ⟨w, hw, ⟨hv, ha⟩, hd⟩
      · contradiction
      · exact (show u = root from Subtype.ext (Fin.ext hr)) ▸ SimpleGraph.Reachable.rfl
      · let p : Fin i.1 := ⟨w.1, bound w hw⟩
        let q : N := ⟨p, (linked_iff (i := i) (a := v) (b := p)).mp hv⟩
        have hadj : H.Adj u q := (linked_iff (i := i) (a := u.val) (b := p)).mp ha
        exact hadj.reachable.trans (ih _ (hd.trans_eq hu) q rfl)
  have : Nonempty N := ⟨root⟩
  exact ⟨fun a b => (reach _ a rfl).trans (reach _ b rfl).symm⟩

private theorem sound {i : DominatingSetInstance} {c : Cert} (h : check i c = true) :
    WellFormed i ∧ DominatingSetFeasible i := by
  obtain ⟨C, L, R⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.all_eq_true, List.any_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hc, hk⟩, hkn⟩, hl⟩, hlen⟩, ha⟩, rows⟩ := h
  obtain ⟨-, hp, hb⟩ := ascending_iff.mp ha
  have cover : ∀ v : Fin i.1, ∃ t ∈ R, t.1 = v.val := by
    intro v
    apply (List.mem_map (f := Prod.fst) (l := R)).mp
    refine mem_of_pairwise hp ?_ (by simpa using hlen) v.isLt
    intro a ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    exact hb t ht
  let S := Finset.univ.filter fun v : Fin i.1 => v.val ∈ L
  refine ⟨⟨(GraphColoring.Verification.sound hc).1, hk, hkn, ?_⟩, S, ?_, ?_⟩
  · intro v
    obtain ⟨⟨a, r, D⟩, ht, he⟩ := cover v
    dsimp only at he
    subst a
    obtain ⟨⟨hr, hd⟩, -⟩ := rows _ ht
    exact connected_of_descent cover hb (r := ⟨r, hr⟩) (D := D) hd
  · have hsub : S.map Fin.valEmbedding ⊆ L.toFinset := by
      intro a ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ha
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
    rw [← Finset.card_map Fin.valEmbedding]
    exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le L).trans hl)
  · intro v
    obtain ⟨t, ht, he⟩ := cover v
    obtain ⟨u, hu, hub, hdom⟩ := (rows t ht).2
    rw [he] at hdom
    have hm : (⟨u, hub⟩ : Fin i.1) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    rcases hdom with heq | hadj
    · exact Or.inl ((show (⟨u, hub⟩ : Fin i.1) = v from Fin.ext heq) ▸ hm)
    · exact Or.inr ⟨_, hm, linked_iff.mp hadj⟩

-- A row can be chosen independently of the other rows: only their keys matter.
private theorem row_exists {i : DominatingSetInstance} (v : Fin i.1)
    (h : ((Graph i).induce ((Graph i).neighborSet v)).Connected) :
    ∃ t : Row, t.1 = v.val ∧ t.2.1 < i.1 ∧ (bitEncode t.2.2).length ≤ i.1 * (2 * i.1 + 1) ∧
      ∀ R : List Row, (∀ u : Fin i.1, ∃ s ∈ R, s.1 = u.val) →
        (∀ s ∈ R, s.1 < i.1) → descent i.2.1 R t = true := by
  classical
  let N := (Graph i).neighborSet v
  let H := (Graph i).induce N
  obtain ⟨r⟩ := h.nonempty
  let depth (u : Fin i.1) := if hu : u ∈ N then H.dist r ⟨u, hu⟩ else 0
  let D := List.ofFn depth
  have hd (u : N) : D.getD u.val.val 0 = H.dist r u := by
    rw [List.getD_eq_getElem _ _ (by simp [D])]
    simp [D, depth, u.property]
  refine ⟨(v.val, r.val.val, D), rfl, r.val.isLt, ?_, ?_⟩
  · refine bounded_nat_list_encode_length_le D i.1 (by simp [D]) ?_
    intro d hd'
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hd'
    unfold depth
    split
    · rename_i hu
      obtain ⟨p, hp, hl⟩ := h.exists_path_of_dist r ⟨u, hu⟩
      have hlt := hp.length_lt
      rw [hl] at hlt
      exact hlt.trans_le (by
        simpa only [Fintype.card_fin] using
          Fintype.card_le_of_injective (Subtype.val : N → Fin i.1) Subtype.val_injective)
    · exact Nat.zero_lt_of_lt v.isLt
  · intro R cover bound
    simp only [descent, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
      decide_eq_true_eq, Bool.not_eq_true']
    refine ⟨linked_iff.mpr (show (Graph i).Adj v r.val from r.property), fun s hs => ?_⟩
    by_cases hs' : linked i.2.1 v.val s.1 = true
    · let u : N := ⟨⟨s.1, bound s hs⟩,
        (linked_iff (i := i) (a := v) (b := ⟨s.1, bound s hs⟩)).mp hs'⟩
      by_cases hur : u = r
      · exact Or.inl (Or.inr (congrArg (fun z : N => z.val.val) hur))
      obtain ⟨p, hadj, hdist⟩ := SimpleGraph.exists_parent h hur
      obtain ⟨w, hw, he⟩ := cover p.val
      refine Or.inr ⟨w, hw, ?_⟩
      rw [he]
      refine ⟨⟨linked_iff.mpr (show (Graph i).Adj v p.val from p.property),
        linked_iff.mpr (show (Graph i).Adj u.val p.val from hadj)⟩, ?_⟩
      change D.getD p.val.val 0 < D.getD u.val.val 0
      rw [hd p, hd u]
      exact Nat.lt_of_succ_le hdist.le
    · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr hs'))

-- Nonempty neighbourhoods bound the binary vertex count by the length of the edge list.
private theorem vertex_bound {i : DominatingSetInstance} (h : WellFormed i) :
    i.1 ≤ 2 * i.2.1.length := by
  let ends := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  have hs : Finset.range i.1 ⊆ ends.toFinset := by
    intro a ha
    let v : Fin i.1 := ⟨a, Finset.mem_range.mp ha⟩
    obtain ⟨u⟩ := (h.2.2.2 v).nonempty
    have hu : (Graph i).Adj v u.val := u.property
    change v ≠ u.val ∧ ((a, u.val.val) ∈ i.2.1 ∨ (u.val.val, a) ∈ i.2.1) at hu
    apply List.mem_toFinset.mpr
    rcases hu.2 with he | he
    · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_, he, rfl⟩))
    · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_, he, rfl⟩))
  simpa [ends, two_mul] using (Finset.card_le_card hs).trans (List.toFinset_card_le ends)

private theorem complete {x : List Bool} {i : DominatingSetInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : DominatingSetFeasible i) :
    ∃ c : Cert, check i c = true ∧ (bitEncode c).length ≤ 160 * (x.length + 1) ^ 3 := by
  classical
  have hcol : GraphColoring.GraphColoringFeasible (i.1, i.2.1, i.1) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1).colorable_of_fintype
  obtain ⟨C, hc, hcl, hcb⟩ := GraphColoring.Verification.complete (K := i.1) hw.1 hcol
  obtain ⟨S, hs, hdom⟩ := hf
  let L := S.toList.map Fin.val
  have hL : L.length ≤ i.2.2 := by simpa [L] using hs
  choose row hkey hroot hdepth hdesc using fun v => row_exists v (hw.2.2.2 v)
  let R := List.ofFn row
  have hr : R.length = i.1 := List.length_ofFn
  have hkeys : R.map Prod.fst = List.range i.1 := by
    apply List.ext_getElem
    · simp [hr]
    · intro j hj hj'
      simp [R, hkey]
  have cover : ∀ v : Fin i.1, ∃ t ∈ R, t.1 = v.val :=
    fun v => ⟨row v, List.mem_ofFn.mpr ⟨v, rfl⟩, hkey v⟩
  have bound : ∀ t ∈ R, t.1 < i.1 := by
    intro t ht
    rw [← List.mem_range, ← hkeys]
    exact List.mem_map.mpr ⟨t, ht, rfl⟩
  refine ⟨(C, L, R), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt, List.all_eq_true, List.any_eq_true, Bool.or_eq_true]
    refine ⟨⟨⟨⟨⟨⟨hc, hw.2.1⟩, hw.2.2.1⟩, hL⟩, hr⟩, ?_⟩, ?_⟩
    · refine ascending_iff.mpr ⟨?_, hkeys.symm ▸ List.pairwise_lt_range, bound⟩
      exact List.ne_nil_of_length_pos (hr.symm ▸ hw.2.1.trans_le hw.2.2.1)
    · intro t ht
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ht
      refine ⟨⟨hroot v, hdesc v R cover bound⟩, ?_⟩
      rw [hkey v]
      have mem (u : Fin i.1) (hu : u ∈ S) : u.val ∈ L :=
        List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hu, rfl⟩
      rcases hdom v with hv | ⟨u, hu, ha⟩
      · exact ⟨v.val, mem v hv, v.isLt, Or.inl rfl⟩
      · exact ⟨u.val, mem u hu, u.isLt, Or.inr (linked_iff.mpr ha)⟩
  · have hC := GraphColoring.Verification.witness_length_le C (2 * i.2.1.length) hcb
    rw [hcl] at hC
    have hL' := bounded_nat_list_encode_length_le L i.1 (hL.trans hw.2.2.1) (by
      intro a ha
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp ha
      exact u.isLt)
    have hR : (bitEncode R).length ≤ R.length * (2 * (4 * i.1 + 2 + i.1 * (2 * i.1 + 1)) + 1) := by
      refine Cslib.Complexity.PolyTimeKit.length_bitEncode_list_le fun t ht => ?_
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ht
      change (delimit (bitEncode (row v).1) ++ (delimit (bitEncode (row v).2.1) ++
        bitEncode (row v).2.2)).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode, hkey]
      have hv := Nat.size_le.mpr (v.isLt.trans Nat.lt_two_pow_self)
      have hu := Nat.size_le.mpr ((hroot v).trans Nat.lt_two_pow_self)
      have := hdepth v
      omega
    rw [hr] at hR
    have he : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
    have hn := (vertex_bound hw).trans (Nat.mul_le_mul_left 2 he)
    change (delimit (bitEncode C) ++ (delimit (bitEncode L) ++ bitEncode R)).length ≤ _
    simp only [List.length_append, length_delimit]
    calc
      _ ≤ 2 * (x.length * (6 * (2 * x.length) + 3)) + 1 +
          (2 * (2 * x.length * (2 * (2 * x.length) + 1)) + 1 +
            2 * x.length * (2 * (4 * (2 * x.length) + 2 +
              2 * x.length * (2 * (2 * x.length) + 1)) + 1)) := by
        apply Nat.add_le_add
        · gcongr; exact hC.trans (by gcongr)
        · apply Nat.add_le_add
          · gcongr; exact hL'.trans (by gcongr)
          · exact hR.trans (by gcongr)
      _ ≤ _ := by ring_nf; omega

/-! ### Polynomial-time checks on decoded rows -/

private theorem checkPoly :
    Checks (fun z : DominatingSetInstance × Cert => check z.1 z.2 = true) := by
  have link (E : List (ℕ × ℕ)) (a b : ℕ) : linked E a b = true ↔ joins E a b := by
    simp [linked, joins, and_or_left, exists_or]
  have h : Reads (fun z : DominatingSetInstance × Cert => z) := Reads.self
  have n := h.fst.fst
  have e := h.fst.snd.fst
  have k := h.fst.snd.snd
  have l := h.snd.snd.fst
  have r := h.snd.snd.snd
  simp only [check, descent, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    not_lt, ← Bool.not_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, link]
  have base := ((Checks.colour n e h.snd.fst).and (Checks.lt (.const 0) k)).and
    (Decoded.Test.le k n)
  apply Checks.and (((base.and (Checks.lengthLe l k)).and (Checks.lengthEq r n)).and
    (Checks.ordered r n))
  apply Checks.all r
  have t : Reads (fun z : (DominatingSetInstance × Cert) × Row => z.2) := Reads.self.snd
  refine Checks.and ((Checks.lt t.snd.fst n.lift).and
    ((Checks.joins e.lift t.fst t.snd.fst).and ?_)) ?_
  · apply Checks.all r.lift
    have u : Reads (fun z : ((DominatingSetInstance × Cert) × Row) × Row => z.2.1) :=
      Reads.self.snd.fst
    apply Checks.or ((Checks.joins e.lift.lift t.fst.lift u).not.or
      (Checks.eq u t.snd.fst.lift))
    apply Checks.any r.lift.lift
    refine Checks.and ((Checks.joins e.lift.lift.lift t.fst.lift.lift Reads.self.snd.fst).and
      (Checks.joins e.lift.lift.lift u.lift Reads.self.snd.fst)) ?_
    exact Checks.lt (Decoded.Readable.get t.snd.snd.lift.lift Reads.self.snd.fst 0)
      (Decoded.Readable.get t.snd.snd.lift.lift u.lift 0)
  · apply Checks.any l.lift
    exact (Checks.lt Reads.self.snd n.lift.lift).and ((Checks.eq Reads.self.snd t.fst.lift).or
      (Checks.joins e.lift.lift Reads.self.snd t.fst.lift))

private abbrev Bits := List Bool

-- Executable form of the same decoded check for the certificate examples.
private def verify (q : Bits × Bits) : Bool :=
  match bitDecode (α := Cert) q.2, bitDecode (α := DominatingSetInstance) q.1 with
  | some c, some i => check i c
  | _, _ => false

private theorem verify_eq {x w : Bits} {i : DominatingSetInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verify (x, w) = check i c := by
  simp [verify, hx, hw]

/-- **DOMINATING SET on locally connected graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem dominatingSetLocallyConnected_mem_NP :
    dominatingSetLocallyConnectedDec ∈ Cslib.Complexity.NP := by
  classical
  have n := polyDecodable_nat
  have edges := polyDecodable_list (polyDecodable_prod n n)
  have nums := polyDecodable_list n
  have inst : PolyDecodable DominatingSetInstance :=
    polyDecodable_prod n (polyDecodable_prod edges n)
  have cert : PolyDecodable Cert := polyDecodable_prod edges (polyDecodable_prod nums
    (polyDecodable_list (polyDecodable_prod n (polyDecodable_prod n nums))))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ DominatingSetFeasible i)
    (check := fun i c => check i c = true) inst cert (Polynomial.C 160 * (Polynomial.X + 1) ^ 3)
    (fun x => ?_) checkPoly (fun _ _ h => sound h) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := DominatingSetInstance) x <;>
      simp [dominatingSetLocallyConnectedDec, hx]
  · obtain ⟨c, hc, hb⟩ := complete hx h.1 h.2
    exact ⟨c, hc, by simpa using hb⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetLocallyConnected
