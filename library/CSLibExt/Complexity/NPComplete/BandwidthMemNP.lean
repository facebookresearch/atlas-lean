/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BandwidthDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Fintype

/-!
# BANDWIDTH belongs to NP

With `n` in binary a whole ordering need not fit in a polynomial certificate. Instead, record
one pair of positions and one distance per edge. Run the GRAPH COLORING verifier twice: first
with the positions as colors of the endpoints, then with the endpoints as colors of the
positions. This gives a partial injection, which extends to a permutation on `Fin n`. A separate
pass checks the distances by binary addition and comparison.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Bandwidth

/-- **BANDWIDTH feasibility.** A BANDWIDTH instance $(n, E, K)$ is feasible when there is an
ordering of the numbers $0, \dots, n-1$ such that $|p(u) - p(v)| \le K$ for every pair $(u, v)$
in $E$, where $p(m)$ is the position of $m$ in the ordering, counting from $0$, and $p(m) = n$
when $m$ is not among $0, \dots, n-1$. -/
def BandwidthFeasible
    (i : BandwidthInstance) : Prop :=
  ∃ perm : List ℕ, perm.Perm (List.range i.1) ∧
    ∀ e ∈ i.2.1, Nat.dist (perm.idxOf e.1) (perm.idxOf e.2) ≤ i.2.2

open Classical in
/-- **The BANDWIDTH decision problem.** BANDWIDTH accepts a bitstring $x$ exactly when $x$
decodes, under the canonical bitstring encoding of triples $(n, E, K)$ of a natural number, a
list of pairs of natural numbers and a natural number, to a BANDWIDTH instance that is both well
formed and feasible. Bitstrings that do not decode to such a triple are rejected. -/
noncomputable def bandwidthDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := BandwidthInstance) x with
  | some i => decide (WellFormed i ∧ BandwidthFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open GraphColoring.Verification
open MaximumWeightConnectedSubgraph (polyNatAdd length_encode_list_le size_decodeNat_le)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Certificate := List (ℕ × ℕ) × List ℕ

private def gap (k : ℕ) (p : ℕ × ℕ) (d : ℕ) : Bool :=
  !decide (k < d) && (decide (p.1 + d = p.2) || decide (p.2 + d = p.1))

private def check (i : BandwidthInstance) (w : Certificate) : Bool :=
  ok i.1 i.1 i.2.1 w.1 && ok i.1 i.1 w.1 i.2.1 &&
    (decide (w.1.length = w.2.length) && (w.1.zip w.2).all fun t => gap i.2.2 t.1 t.2)

/-! ### Soundness -/

-- In a successful coloring check the entire second list is obtained by relabeling the first.
private theorem relabel {n : ℕ} {es cs : List (ℕ × ℕ)} (h : ok n n es cs = true) :
    ∃ f : ℕ → ℕ, cs = es.map (Prod.map f f) := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hl, -⟩, hs⟩, hp⟩ := h
  let f := colorOf (recs es cs)
  refine ⟨f, ?_⟩
  have hm : (recs es cs).map (fun r => r.2.2) = cs := by
    rw [recs, List.map_zipWith]
    simpa only [List.zip_eq_zipWith, List.map_zipWith] using List.map_snd_zip hl.ge
  calc
    cs = (recs es cs).map (fun r => r.2.2) := hm.symm
    _ = (recs es cs).map (fun r => (f r.1, f r.2.1)) := by
      apply List.map_eq_map_iff.mpr
      intro r hr
      obtain ⟨h₁, h₂⟩ := colorOf_rec hs hp hr
      exact Prod.ext h₁.symm h₂.symm
    _ = es.map (Prod.map f f) := by
      simpa only [List.map_map, Function.comp_def, Prod.map_apply] using
        congrArg (List.map (Prod.map f f)) (map_recs es cs hl)

-- Extend the mutually inverse assignments where they agree, not on the isolated vertices.
private theorem extendPositions {n : ℕ} (f g : ℕ → ℕ) :
    ∃ l : List ℕ, l.Perm (List.range n) ∧
      ∀ v < n, f v < n → g (f v) = v → l.idxOf v = f v := by
  let S := {v : Fin n // f v < n ∧ g (f v) = v.val}
  let pos : S → Fin n := fun v => ⟨f v.val, v.property.1⟩
  have hinj : Function.Injective pos := by
    intro v w h
    apply Subtype.ext
    apply Fin.ext
    exact v.property.2.symm.trans ((congrArg g (congrArg Fin.val h)).trans w.property.2)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair pos (fun v : S => v.val) hinj
    Subtype.val_injective
  let l := List.ofFn (Fin.val ∘ σ)
  have he : List.ofFn (@Fin.val n) = List.range n := by
    apply List.ext_getElem <;> simp
  have hp : l.Perm (List.range n) := he ▸ σ.ofFn_comp_perm Fin.val
  refine ⟨l, hp, ?_⟩
  intro v hv hfv hgf
  let a : S := ⟨⟨v, hv⟩, hfv, hgf⟩
  let j : Fin l.length := ⟨f v, by simpa [l] using hfv⟩
  have hj : l.get j = v := by
    rw [List.get_ofFn]
    change (σ (pos a)).val = v
    rw [hσ]
  have h := List.get_idxOf (hp.nodup_iff.mpr List.nodup_range) j
  rw [hj] at h
  exact h

private theorem check_sound {n k : ℕ} {es cs : List (ℕ × ℕ)} {ds : List ℕ}
    (h : check (n, es, k) (cs, ds) = true) :
    WellFormed (n, es, k) ∧ BandwidthFeasible (n, es, k) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨h₁, h₂⟩, hl, hd⟩ := h
  have hw : WellFormed (n, es, k) := (sound h₁).1
  have hc := (sound h₂).1
  have hdist : ∀ c ∈ cs, Nat.dist c.1 c.2 ≤ k := by
    intro c hmem
    rw [← List.map_fst_zip hl.le] at hmem
    obtain ⟨⟨a, d⟩, ht, rfl⟩ := List.mem_map.mp hmem
    have hg := hd _ ht
    simp only [gap, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      Bool.or_eq_true, decide_eq_true_eq] at hg
    change Nat.dist a.1 a.2 ≤ k
    unfold Nat.dist
    omega
  obtain ⟨f, rfl⟩ := relabel h₁
  obtain ⟨g, hg⟩ := relabel h₂
  have he : es.map (Prod.map g g ∘ Prod.map f f) = es.map id := by
    rw [← List.map_map, List.map_id]
    exact hg.symm
  obtain ⟨l, hp, hpos⟩ := extendPositions (n := n) f g
  refine ⟨hw, l, hp, ?_⟩
  intro e hm
  have hm' := List.mem_map_of_mem (f := Prod.map f f) hm
  have hb := hc.2 _ hm'
  have hi := List.map_eq_map_iff.mp he e hm
  obtain ⟨hu, hv, -⟩ := hw.2 e hm
  rw [hpos _ hu hb.1 (congrArg Prod.fst hi), hpos _ hv hb.2.1 (congrArg Prod.snd hi)]
  exact hdist _ hm'

/-! ### Completeness -/

-- Both passes succeed when the endpoints are relabeled by an injection on the vertex set.
private theorem both_ok {n k : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es, k))
    (f : ℕ → ℕ) (hb : ∀ v < n, f v < n) (hi : ∀ v < n, ∀ w, f v = f w → v = w) :
    ok n n es (es.map (Prod.map f f)) = true ∧ ok n n (es.map (Prod.map f f)) es = true := by
  have hn : n = 0 ∨ n ≠ 0 := eq_or_ne _ _
  simp only [ok, Bool.and_eq_true, List.length_map, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    hn, true_and, List.all_eq_true, allPairs_iff, recs, List.zipWith_map_left,
    List.zipWith_map_right, List.zipWith_self, List.pairwise_map]
  have hs : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ f e.1 < n ∧ f e.2 < n ∧ e.1 ≠ e.2 ∧ f e.1 ≠ f e.2 := by
    intro e he
    obtain ⟨hu, hv, hne, -⟩ := hw.2 e he
    exact ⟨hu, hv, hb _ hu, hb _ hv, hne, fun h => hne (hi _ hu _ h)⟩
  have hr : ∀ e ∈ es, ∀ p ∈ es, ¬ (e.1 = p.2 ∧ e.2 = p.1) := by
    intro e he p hp h
    exact (hw.2 p hp).2.2.2 ((Prod.ext h.1 h.2 : e = (p.2, p.1)) ▸ he)
  refine ⟨⟨?_, hw.1.imp_of_mem ?_⟩, ?_, hw.1.imp_of_mem ?_⟩
  · intro r hr'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr'
    exact (single_iff ..).mpr (hs e he)
  · intro e p he hp hne
    rw [pairOk_iff]
    exact ⟨fun h => hne (Prod.ext h.1 h.2), hr e he p hp, congrArg f, congrArg f,
      congrArg f, congrArg f⟩
  · intro r hr'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr'
    obtain ⟨a, b, c, d, u, v⟩ := hs e he
    exact (single_iff ..).mpr ⟨c, d, a, b, v, u⟩
  · intro e p he hp hne
    have hu := hi _ (hw.2 e he).1
    have hv := hi _ (hw.2 e he).2.1
    rw [pairOk_iff]
    exact ⟨fun h => hne (Prod.ext (hu _ h.1) (hv _ h.2)),
      fun h => hr e he p hp ⟨hu _ h.1, hv _ h.2⟩, hu _, hu _, hv _, hv _⟩

private theorem check_complete {x : List Bool} {n k : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode (α := BandwidthInstance) x = some (n, es, k)) (hw : WellFormed (n, es, k))
    (hf : BandwidthFeasible (n, es, k)) :
    ∃ w : Certificate, check (n, es, k) w = true ∧
      (bitEncode w).length ≤ 24 * (x.length + 1) ^ 2 := by
  obtain ⟨l, hp, hd⟩ := hf
  have hm : ∀ v < n, v ∈ l := fun _ hv => hp.mem_iff.mpr (List.mem_range.mpr hv)
  have hb : ∀ v < n, l.idxOf v < n := by
    intro v hv
    simpa only [hp.length_eq, List.length_range] using List.idxOf_lt_length_iff.mpr (hm v hv)
  let cs := es.map (Prod.map l.idxOf l.idxOf)
  let dist := fun c : ℕ × ℕ => Nat.dist c.1 c.2
  have ho : ok n n es cs = true ∧ ok n n cs es = true :=
    both_ok hw l.idxOf hb fun v hv _ => (List.idxOf_inj (hm v hv)).mp
  have hc : ∀ c ∈ cs, c.1 < n ∧ c.2 < n ∧ dist c ≤ k := by
    intro c h
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    obtain ⟨hu, hv, -⟩ := hw.2 e he
    exact ⟨hb _ hu, hb _ hv, hd e he⟩
  refine ⟨(cs, cs.map dist), ?_, ?_⟩
  · simp only [check, ho.1, ho.2, Bool.true_and, List.length_map, decide_true, List.all_eq_true,
      List.zip_eq_zipWith, List.zipWith_map_right, List.zipWith_self]
    intro t ht
    obtain ⟨c, hmem, rfl⟩ := List.mem_map.mp ht
    change gap k c (dist c) = true
    have hd' := (hc c hmem).2.2
    unfold gap
    rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true,
      decide_eq_true_eq, decide_eq_true_eq]
    refine ⟨not_lt.mpr hd', ?_⟩
    unfold dist Nat.dist
    omega
  · have hm' : cs.length ≤ x.length := by
      rw [List.length_map]
      exact Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
    have hn : n.size ≤ x.length + 1 := by
      obtain ⟨p, r, rfl, hp', -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
      have hs := size_decodeNat_le p
      rw [Option.some.inj hp'] at hs
      rw [List.length_append, length_delimit]
      omega
    have hcs := length_encode_list_le (3 * n.size + 1) cs fun c h => by
      obtain ⟨hu, hv, -⟩ := hc c h
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      have := Nat.size_le_size hu.le
      have := Nat.size_le_size hv.le
      omega
    have hds := length_encode_list_le n.size (cs.map dist) fun d h => by
      obtain ⟨c, hc', rfl⟩ := List.mem_map.mp h
      obtain ⟨hu, hv, -⟩ := hc c hc'
      rw [BinaryNatEncoding.length_bitEncode]
      apply Nat.size_le_size
      unfold dist Nat.dist
      omega
    rw [List.length_map] at hds
    change (delimit (bitEncode cs) ++ bitEncode (cs.map dist)).length ≤ _
    rw [List.length_append, length_delimit]
    have hprod := Nat.mul_le_mul hm' hn
    nlinarith

/-! ### Verification on bitstrings -/

private def gapRaw (K p d : List Bool) : Bool :=
  gap (decodeNat K) (decodeNat (firstFrame p), decodeNat (afterFrame p)) (decodeNat d)

private def raw (N E K C D : List Bool) : Bool :=
  gcCheck (delimit N ++ (delimit E ++ N)) C && gcCheck (delimit N ++ (delimit C ++ N)) E &&
    all2 gapRaw K C D

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := BandwidthInstance) q.1).isSome && (bitDecode (α := Certificate) q.2).isSome &&
    raw (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
      (firstFrame q.2) (afterFrame q.2)

private theorem verify_eq {x w : List Bool} {i : BandwidthInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verify (x, w) = check i c := by
  obtain ⟨n, es, k⟩ := i
  obtain ⟨cs, ds⟩ := c
  obtain ⟨hN, hr⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hr
  obtain ⟨hC, hD⟩ := decode_pair_fields hw
  have hg : all2 gapRaw (afterFrame (afterFrame x)) (firstFrame w) (afterFrame w) =
      (decide (cs.length = ds.length) && (cs.zip ds).all fun t => gap k t.1 t.2) := by
    refine all2_decode (Q := gap k) hC hD fun p d a b ha hb => ?_
    obtain ⟨hu, hv⟩ := decode_pair_fields ha
    simp only [gapRaw, Option.some.inj hK, Option.some.inj hu, Option.some.inj hv,
      Option.some.inj hb]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, raw, hg, gcCheck,
    Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    Option.bind_some, hN, hE, hC, Option.map_some, check]

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hX := hF.comp hu
  have hW := hA.comp hu
  have hN := hX.comp hF
  have hE := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hC := hW.comp hF
  have hD := hW.comp hA
  have hpairs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi : PolyDecodable BandwidthInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hpairs polyDecodable_nat)
  have hc : PolyDecodable Certificate :=
    polyDecodable_prod hpairs (polyDecodable_list polyDecodable_nat)
  have hgap : IsPolyTime fun s => gapRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have ha := (hA.comp hF).comp hF
    have hb := (hA.comp hF).comp hA
    have hd := hA.comp hA
    exact combine Bool.and (polyNotB (polyNatLt hF hd))
      (combine Bool.or (polyNatAdd ha hd hb) (polyNatAdd hb hd ha))
  have hpair := @Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
  have h₁ := (hpair (polyPack hN (polyPack hE hN)) hC).comp isPolyTime_gcCheck
  have h₂ := (hpair (polyPack hN (polyPack hC hN)) hE).comp isPolyTime_gcCheck
  have h := combine Bool.and (combine Bool.and (hi _ hX) (hc _ hW))
    (combine Bool.and (combine Bool.and h₁ h₂) (polyAll2 hgap hK hC hD))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify, raw]

/-- **BANDWIDTH belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem bandwidth_mem_NP :
    bandwidthDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 24 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := BandwidthInstance) x with
  | none => simp [bandwidthDec, hx, verify]
  | some i =>
    obtain ⟨n, es, k⟩ := i
    simp only [bandwidthDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := check_complete hx hw hf
      refine ⟨bitEncode c, by simpa using hl, ?_⟩
      rwa [verify_eq hx (bitDecode_bitEncode _)]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        rw [verify_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.Bandwidth
