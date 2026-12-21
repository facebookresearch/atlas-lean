/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DirectedBandwidthDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Forall2
import Mathlib.Logic.Equiv.Fintype

/-!
# DIRECTED BANDWIDTH belongs to NP

The vertex count is binary, so a certificate listing every isolated vertex could be too long.
Instead, for each arc we give its two endpoint positions and the distance between them. We run
the sparse GRAPH COLORING check twice, once with positions as colours of vertices and once
with vertices as colours of positions. The first check makes the positions consistent; the
second makes the assignment injective. A partial injection extends to a permutation, and
strict increase along every arc rules out cycles without a separate reachability check.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DirectedBandwidth

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open GraphColoring.Verification

private abbrev Certificate := List (ℕ × ℕ) × List ℕ

-- The two colour checks concern the same pairs in the same order. The gaps witness
-- subtraction by an addition test on binary numbers.
private def Pass (n : ℕ) (E : List (ℕ × ℕ)) (K : ℕ) (C : List (ℕ × ℕ)) (D : List ℕ) : Prop :=
  0 < K ∧ K ≤ n ∧ ok n n E C = true ∧ ok n n C E = true ∧
    List.Forall₂ (fun c d => c.1 < c.2 ∧ d ≤ K ∧ c.1 + d = c.2) C D

private theorem colouring_map {n : ℕ} {E C : List (ℕ × ℕ)} (hn : 0 < n)
    (h : ok n n E C = true) :
    ∃ f : ℕ → ℕ, (∀ v, f v < n) ∧ C = E.map (Prod.map f f) := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hlen, -⟩, hs⟩, hp⟩ := h
  refine ⟨colorOf (recs E C), colorOf_lt hs hn, List.ext_getElem (by simp [hlen]) ?_⟩
  intro j hj hj'
  have hr : j < (recs E C).length := by simp [recs, hlen, hj]
  have hc := colorOf_rec hs hp (List.getElem_mem hr)
  simp only [recs, List.getElem_zipWith] at hc
  rw [List.getElem_map]
  exact Prod.ext hc.1.symm hc.2.symm

-- Complete only the part on which the two colourings are inverse. The remaining vertices
-- and positions may be paired arbitrarily.
private theorem extend_positions {n : ℕ} {f g : ℕ → ℕ} (hf : ∀ v, f v < n) :
    ∃ l : List ℕ, l.Perm (List.range n) ∧ ∀ v < n, g (f v) = v → l.idxOf v = f v := by
  let S := {v : Fin n // g (f v.val) = v.val}
  let pos : S → Fin n := fun v => ⟨f v.val.val, hf _⟩
  have hi : Function.Injective pos := by
    intro v w hvw
    apply Subtype.ext
    apply Fin.ext
    exact v.property.symm.trans ((congrArg g (congrArg Fin.val hvw)).trans w.property)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair pos (fun v : S => v.val) hi
    Subtype.val_injective
  let l := List.ofFn (Fin.val ∘ σ)
  have hr : List.ofFn (@Fin.val n) = List.range n := by
    apply List.ext_getElem <;> simp
  have hp : l.Perm (List.range n) := hr ▸ σ.ofFn_comp_perm Fin.val
  refine ⟨l, hp, fun v hv hgv => ?_⟩
  have hj : f v < l.length := by simpa [l] using hf v
  have he : l[f v] = v := by
    simp only [l, List.getElem_ofFn]
    exact congrArg Fin.val (hσ ⟨⟨v, hv⟩, hgv⟩)
  simpa only [he] using (hp.symm.nodup List.nodup_range).idxOf_getElem (f v) hj

private theorem pass_sound {n K : ℕ} {E C : List (ℕ × ℕ)} {D : List ℕ}
    (h : Pass n E K C D) : WellFormed (n, E, K) ∧ DirectedBandwidthFeasible (n, E, K) := by
  obtain ⟨hk, hkn, hEC, hCE, hd⟩ := h
  obtain ⟨hnd, he⟩ := (sound hEC).1
  obtain ⟨f, hf, rfl⟩ := colouring_map (hk.trans_le hkn) hEC
  obtain ⟨g, -, hg⟩ := colouring_map (hk.trans_le hkn) hCE
  obtain ⟨l, hp, hl⟩ := extend_positions (g := g) hf
  have hback : ∀ e ∈ E, g (f e.1) = e.1 ∧ g (f e.2) = e.2 := by
    intro e hem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hem
    have heq := congrArg (fun L => L[j]?) hg
    simp [List.getElem?_map, List.getElem?_eq_getElem hj] at heq
    exact ⟨congrArg Prod.fst heq.symm, congrArg Prod.snd heq.symm⟩
  have ha : ∀ e ∈ E, l.idxOf e.1 < l.idxOf e.2 ∧ l.idxOf e.2 - l.idxOf e.1 ≤ K := by
    intro e hem
    obtain ⟨hu, hv, -⟩ := he e hem
    obtain ⟨hu', hv'⟩ := hback e hem
    rw [hl _ hu hu', hl _ hv hv']
    obtain ⟨hlen, hzip⟩ := List.forall₂_iff_zip.mp hd
    have hm := List.mem_map_of_mem (f := Prod.map f f) hem
    rw [← List.map_fst_zip hlen.le] at hm
    obtain ⟨⟨c, d⟩, hc, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hlt, hle, hadd⟩ := hzip hc
    change f e.1 + d = f e.2 at hadd
    exact ⟨hlt, by omega⟩
  refine ⟨⟨⟨hnd, fun e hem => ?_⟩, ?_, hk, hkn⟩, l, hp, ha⟩
  · obtain ⟨hu, hv, hne, -⟩ := he e hem
    exact ⟨hu, hv, hne⟩
  · intro v hcycle
    have hlt : Relation.TransGen (· < ·) (l.idxOf v) (l.idxOf v) :=
      Relation.TransGen.lift (r := fun u w => (u, w) ∈ E) (p := (· < ·))
        (fun u => l.idxOf u) (fun u w huw => (ha (u, w) huw).1) v v hcycle
    rw [Relation.transGen_eq_self] at hlt
    exact (lt_irrefl _) hlt

-- A feasible permutation gives two mutually consistent sparse colourings.
private theorem both_checks {n K : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E, K))
    (f : ℕ → ℕ) (hf : ∀ v < n, f v < n) (hinj : ∀ v < n, ∀ w, f v = f w → v = w)
    (ha : ∀ e ∈ E, f e.1 < f e.2) :
    ok n n E (E.map (Prod.map f f)) = true ∧ ok n n (E.map (Prod.map f f)) E = true := by
  obtain ⟨⟨hnd, he⟩, -, hk, hkn⟩ := hw
  have hn : n ≠ 0 := (hk.trans_le hkn).ne'
  simp only [ok, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, hn,
    List.length_map, List.all_eq_true, allPairs_iff, recs, List.zipWith_map_right,
    List.zipWith_map_left, List.zipWith_self, List.pairwise_map, true_and, ne_eq, or_true,
    not_false_eq_true]
  refine ⟨⟨?_, hnd.imp_of_mem ?_⟩, ?_, hnd.imp_of_mem ?_⟩
  · intro r hr
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hu, hv, hne⟩ := he e hem
    exact (single_iff _ _ _).mpr ⟨hu, hv, hf _ hu, hf _ hv, hne, (ha e hem).ne⟩
  · intro e e' hem hem' hne
    rw [pairOk_iff]
    dsimp only [Prod.map]
    have h := ha e hem
    have h' := ha e' hem'
    exact ⟨fun h => hne (Prod.ext h.1 h.2), fun ⟨h₁, h₂⟩ => by rw [h₁, h₂] at h; omega,
      congrArg f, congrArg f, congrArg f, congrArg f⟩
  · intro r hr
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hu, hv, hne⟩ := he e hem
    exact (single_iff _ _ _).mpr ⟨hf _ hu, hf _ hv, hu, hv, (ha e hem).ne, hne⟩
  · intro e e' hem hem' hne
    rw [pairOk_iff]
    dsimp only [Prod.map]
    obtain ⟨hu, hv, -⟩ := he e hem
    have h := ha e hem
    have h' := ha e' hem'
    exact ⟨fun h => hne (Prod.ext (hinj _ hu _ h.1) (hinj _ hv _ h.2)),
      fun ⟨h₁, h₂⟩ => by omega, hinj _ hu _, hinj _ hu _, hinj _ hv _, hinj _ hv _⟩

private theorem pass_complete {n K : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E, K))
    (h : DirectedBandwidthFeasible (n, E, K)) :
    ∃ C D, Pass n E K C D ∧ C.length = E.length ∧ D.length = E.length ∧
      (∀ c ∈ C, c.1 < n ∧ c.2 < n) ∧ ∀ d ∈ D, d ≤ n := by
  obtain ⟨l, hp, ha⟩ := h
  let f : ℕ → ℕ := fun v => l.idxOf v
  have hm : ∀ v < n, v ∈ l := fun v hv => hp.mem_iff.mpr (List.mem_range.mpr hv)
  have hf : ∀ v < n, f v < n := by
    intro v hv
    simpa only [hp.length_eq, List.length_range] using List.idxOf_lt_length_of_mem (hm v hv)
  obtain ⟨h₁, h₂⟩ := both_checks hw f hf (fun v hv _ => (List.idxOf_inj (hm v hv)).mp)
    (fun e he => (ha e he).1)
  let C := E.map (Prod.map f f)
  have hc : ∀ c ∈ C, c.1 < n ∧ c.2 < n := by
    intro c hmem
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨hu, hv, -⟩ := hw.1.2 e he
    exact ⟨hf _ hu, hf _ hv⟩
  refine ⟨C, C.map (fun c => c.2 - c.1), ⟨hw.2.2.1, hw.2.2.2, h₁, h₂, ?_⟩,
    by simp [C], by simp [C], hc, ?_⟩
  · rw [List.forall₂_map_right_iff, List.forall₂_same]
    intro c hmem
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨hlt, hle⟩ := ha e he
    exact ⟨hlt, hle, Nat.add_sub_of_le hlt.le⟩
  · intro d hd
    obtain ⟨c, hmem, rfl⟩ := List.mem_map.mp hd
    exact (Nat.sub_le _ _).trans (hc c hmem).2.le

/-! ### The bit-string verifier -/

private def gapRaw (k c d : List Bool) : Bool :=
  decide (decodeNat (firstFrame c) < decodeNat (afterFrame c)) &&
    (!decide (decodeNat k < decodeNat d) &&
      decide (decodeNat (firstFrame c) + decodeNat d = decodeNat (afterFrame c)))

private def colourRaw (n es cs : List Bool) : Bool :=
  gcCheck (delimit n ++ (delimit es ++ n)) cs

private def verify (q : List Bool × List Bool) : Bool :=
  let n := firstFrame q.1
  let es := firstFrame (afterFrame q.1)
  let k := afterFrame (afterFrame q.1)
  let cs := firstFrame q.2
  (bitDecode (α := DirectedBandwidthInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome &&
    (!k.isEmpty && (!decide (decodeNat n < decodeNat k) &&
      (colourRaw n es cs && (colourRaw n cs es && all2 gapRaw k cs (afterFrame q.2)))))

private theorem colourRaw_eq {n : ℕ} {E C : List (ℕ × ℕ)} {p es cs : List Bool}
    (hn : bitDecode p = some n) (he : bitDecode es = some E) (hc : bitDecode cs = some C) :
    colourRaw p es cs = ok n n E C := by
  simp only [colourRaw, gcCheck, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, Option.bind_some, hn, he, hc, Option.map_some]

private theorem verify_iff {x w : List Bool} {n K : ℕ} {E C : List (ℕ × ℕ)} {D : List ℕ}
    (hx : bitDecode x = some (n, E, K)) (hw : bitDecode w = some (C, D)) :
    verify (x, w) = true ↔ Pass n E K C D := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  obtain ⟨hc, hd⟩ := decode_pair_fields hw
  have hg := all2_decode (P := gapRaw) (c := afterFrame (afterFrame x))
    (Q := fun c d => decide (c.1 < c.2) && (!decide (K < d) && decide (c.1 + d = c.2)))
    hc hd (fun p q a b hp hq => by
      obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
      simp only [gapRaw, Option.some.inj h₁, Option.some.inj h₂, Option.some.inj hq,
        Option.some.inj hk])
  have hpos : (! (afterFrame (afterFrame x)).isEmpty) = true ↔ 0 < K := by
    rw [← show decodeNat (afterFrame (afterFrame x)) = K from Option.some.inj hk,
      Nat.pos_iff_ne_zero, Ne, decodeNat_eq_zero_iff]
    simp
  simp only [verify, hx, hw, Option.isSome_some, Bool.and_eq_true, true_and, hpos,
    colourRaw_eq hn he hc, colourRaw_eq hn hc he, hg, Option.some.inj hn, Option.some.inj hk,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, decide_eq_true_eq, List.all_eq_true,
    Pass, List.forall₂_iff_zip, Prod.forall]

private theorem polyColourRaw {n es cs : List Bool → List Bool} (hn : IsPolyTime n)
    (he : IsPolyTime es) (hc : IsPolyTime cs) :
    IsPolyTime fun s => colourRaw (n s) (es s) (cs s) :=
  (StreamScan.polyPair (polyPack hn (polyPack he hn)) hc).comp isPolyTime_gcCheck

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hx := hF.comp hu
  have hw := hA.comp hu
  have hn := hx.comp hF
  have he := (hx.comp hA).comp hF
  have hk := (hx.comp hA).comp hA
  have hc := hw.comp hF
  have hd := hw.comp hA
  have hpair := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi : PolyDecodable DirectedBandwidthInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hpair polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod hpair (polyDecodable_list polyDecodable_nat)
  have hgap : IsPolyTime fun s => gapRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have ha := (hA.comp hF).comp hF
    have hb := (hA.comp hF).comp hA
    have hd' := hA.comp hA
    exact combine Bool.and (polyNatLt ha hb) (combine Bool.and (polyNotB (polyNatLt hF hd'))
      (MaximumWeightConnectedSubgraph.polyNatAdd ha hd' hb))
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hcert _ hw))
    (combine Bool.and (polyNotB (hk.comp polyIsEmpty))
      (combine Bool.and (polyNotB (polyNatLt hn hk)) (combine Bool.and (polyColourRaw hn he hc)
        (combine Bool.and (polyColourRaw hn hc he) (polyAll2 hgap hk hc hd)))))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h ?_
  rintro ⟨x, w⟩
  have heq : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [heq, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### Bounding the witness by the input length, not the number of vertices -/

private theorem certificate_bound {x : List Bool} {n K : ℕ} {E C : List (ℕ × ℕ)} {D : List ℕ}
    (hx : bitDecode x = some (n, E, K)) (hlc : C.length = E.length) (hld : D.length = E.length)
    (hc : ∀ c ∈ C, c.1 < n ∧ c.2 < n) (hd : ∀ d ∈ D, d ≤ n) :
    (bitEncode (C, D)).length ≤ 16 * (x.length + 1) ^ 2 := by
  have hlen := decoded_middle_list_length_le hx
  have hs : n.size ≤ x.length + 1 := by
    have hn : decodeNat (firstFrame x) = n := Option.some.inj (decode_pair_fields hx).1
    rw [← hn]
    exact (MaximumWeightConnectedSubgraph.size_decodeNat_le _).trans (by
      have := length_frames x
      omega)
  have hC : (bitEncode C).length ≤ x.length * (6 * (x.length + 1) + 3) := by
    rw [encoded_pairs_length]
    apply le_trans (List.sum_le_length_nsmul _ (6 * (x.length + 1) + 3) ?_)
    · simp only [List.length_map, smul_eq_mul, hlc]
      exact Nat.mul_le_mul_right _ hlen
    · intro m hm
      obtain ⟨c, hmem, rfl⟩ := List.mem_map.mp hm
      have h₁ := Nat.size_le_size (hc c hmem).1.le
      have h₂ := Nat.size_le_size (hc c hmem).2.le
      omega
  have hD := (list_nat_encode_length_le D (x.length + 1)
    (fun d hmem => (Nat.size_le_size (hd d hmem)).trans hs)).trans
      (Nat.mul_le_mul_right _ (hld.le.trans hlen))
  change (delimit (bitEncode C) ++ bitEncode D).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith

/-- **DIRECTED BANDWIDTH belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem directedBandwidth_mem_NP :
    directedBandwidthDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := DirectedBandwidthInstance) x with
  | none => simp [directedBandwidthDec, hx, verify]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [directedBandwidthDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨C, D, hpass, hlc, hld, hc, hd⟩ := pass_complete hw hf
      refine ⟨bitEncode (C, D), ?_, (verify_iff hx (bitDecode_bitEncode _)).mpr hpass⟩
      simpa using certificate_bound hx hlc hld hc hd
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c => exact pass_sound ((verify_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.DirectedBandwidth
