/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetClawFreeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.NPComplete.GraphColoring.InducedSubgraph
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Data.Finset.Fin

/-!
# DOMINATING SET for claw-free graphs belongs to NP

As in `DominatingSetBipartiteMemNP`, certify the complement of a dominating set. Every listed
vertex needs an edge to an unlisted vertex, so the list is short even when the binary vertex
count hides many isolated vertices. We check distinctness and compute the length directly from
the list; the certificate needs no other fields.

As in `IndependentSetK14FreeMemNP`, use `GraphColoring.exists_isPolyTime_isIndContained` to
check the forbidden induced star. It suffices to search edge endpoints since every vertex of
the star has a neighbour.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetClawFree

open BitstringEncoding Computability ComplexityTheory
open DominatingSet (DominatingSetInstance DominatingSetFeasible)
open BanksWinner (nodupRaw nodupRaw_pair polyNodupRaw polyNodupNat arcRaw arcRaw_eq polyArcRaw)
open MinimumEquivalentDigraph (arcOk arcOkRaw arcOkRaw_eq polyArcOkRaw size_decodeNat_le)
open ClosureCertificatesRaw (natMemRaw natMemRaw_eq polyNatMemRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool

/-! ### The complement certificate -/

private def Omissions (i : DominatingSetInstance) (d : List ℕ) : Prop :=
  d.Nodup ∧ i.1 ≤ i.2.2 + d.length ∧
    ∀ v ∈ d, ∃ u ∉ d, (u, v) ∈ i.2.1 ∨ (v, u) ∈ i.2.1

private theorem feasible_iff {i : DominatingSetInstance} (hw : DominatingSet.WellFormed i) :
    DominatingSetFeasible i ↔ ∃ d, Omissions i d := by
  constructor
  · rintro ⟨s, hs, hdom⟩
    refine ⟨sᶜ.toList.map Fin.val, (Finset.nodup_toList _).map Fin.val_injective, ?_, ?_⟩
    · rw [List.length_map, Finset.length_toList, Finset.card_compl, Fintype.card_fin]
      omega
    · intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      obtain ⟨u, hu, -, he⟩ := (hdom a).resolve_left (Finset.mem_compl.mp (Finset.mem_toList.mp ha))
      exact ⟨u.val, by simp [Fin.val_injective.eq_iff, hu], he⟩
  · rintro ⟨d, hnd, hsize, hdom⟩
    have bounds {a b : ℕ} (h : (a, b) ∈ i.2.1 ∨ (b, a) ∈ i.2.1) : a < i.1 ∧ b < i.1 := by
      rcases h with h | h
      · exact ⟨(hw.2 _ h).1, (hw.2 _ h).2.1⟩
      · exact ⟨(hw.2 _ h).2.1, (hw.2 _ h).1⟩
    have hd : ∀ v ∈ d.toFinset, v < i.1 := by
      intro v hv
      obtain ⟨u, -, he⟩ := hdom v (List.mem_toFinset.mp hv)
      exact (bounds he).2
    refine ⟨(d.toFinset.attachFin hd)ᶜ, ?_, fun v => ?_⟩
    · rw [Finset.card_compl, Fintype.card_fin, Finset.card_attachFin,
        List.toFinset_card_of_nodup hnd]
      omega
    · simp only [Finset.mem_compl, Finset.mem_attachFin, List.mem_toFinset]
      by_cases hv : v.val ∈ d
      · obtain ⟨u, hu, he⟩ := hdom _ hv
        refine .inr ⟨⟨u, (bounds he).1⟩, hu, ?_, he⟩
        exact fun h => hu ((show v.val = u from congrArg Fin.val h.symm) ▸ hv)
      · exact .inl hv

private theorem short {x : Bits} {i : DominatingSetInstance} {d : List ℕ}
    (hx : bitDecode x = some i) (hw : DominatingSet.WellFormed i) (hd : Omissions i d) :
    (bitEncode d).length ≤ 2 * x.length * (2 * (x.length + 1) + 1) := by
  have sub : d ⊆ i.2.1.map Prod.fst ++ i.2.1.map Prod.snd := by
    intro v hv
    obtain ⟨u, -, h | h⟩ := hd.2.2 v hv
    · exact List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) h)
    · exact List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) h)
  have len : d.length ≤ 2 * i.2.1.length := by
    simpa [two_mul] using hd.1.length_le_of_subset sub
  have hn := size_decodeNat_le (firstFrame x)
  rw [show decodeNat (firstFrame x) = i.1 from Option.some.inj (decode_pair_fields hx).1] at hn
  refine (list_nat_encode_length_le d (x.length + 1) ?_).trans
    (Nat.mul_le_mul_right _ (len.trans (Nat.mul_le_mul_left 2 (decoded_middle_list_length_le hx))))
  intro v hv
  have hvn : v < i.1 := by
    obtain ⟨u, -, h | h⟩ := hd.2.2 v hv
    · exact (hw.2 _ h).2.1
    · exact (hw.2 _ h).1
  exact (Nat.size_le_size hvn.le).trans (hn.trans (by have := length_frames x; omega))

/-! ### Checks on raw bit strings -/

-- Check both orientations: no edge may appear twice, even in reverse order.
private def simple (N E : Bits) : Bool :=
  nodupRaw false E && allF arcOkRaw N E &&
    allF (fun es e => !arcRaw es (afterFrame e) (firstFrame e)) E E

private theorem simple_iff {x : Bits} {i : DominatingSetInstance} (hx : bitDecode x = some i) :
    simple (firstFrame x) (firstFrame (afterFrame x)) = true ↔ DominatingSet.WellFormed i := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  have he := (decode_pair_fields hr).1
  rw [simple, nodupRaw_pair he, allF_decode he (fun _ _ h => arcOkRaw_eq _ h),
    allF_decode (Q := fun e => !i.2.1.contains (e.2, e.1)) he (by
      intro b e hb
      rw [arcRaw_eq he, Option.some.inj (decode_pair_fields hb).1,
        Option.some.inj (decode_pair_fields hb).2])]
  simp [arcOk, Option.some.inj hn, DominatingSet.WellFormed, and_assoc, forall_and]

-- `ctx` packs the omitted list and the edge list. For each occurrence of `v` as an
-- endpoint, look up the opposite endpoint in the omitted list by its decoded value.
private def hasExit (ctx v : Bits) : Bool :=
  anyF (fun dv e =>
    let hit := fun a b =>
      !natMemRaw (firstFrame dv) a && decide (decodeNat b = decodeNat (afterFrame dv))
    hit (firstFrame e) (afterFrame e) || hit (afterFrame e) (firstFrame e))
    (delimit (firstFrame ctx) ++ v) (afterFrame ctx)

private theorem exits_iff {D E : Bits} {d : List ℕ} {es : List (ℕ × ℕ)}
    (hd : bitDecode D = some d) (he : bitDecode E = some es) :
    allF hasExit (delimit D ++ E) D = true ↔
      ∀ v ∈ d, ∃ u ∉ d, (u, v) ∈ es ∨ (v, u) ∈ es := by
  rw [allF_decode (Q := fun v => es.any fun e =>
      (!d.contains e.1 && decide (e.2 = v)) || (!d.contains e.2 && decide (e.1 = v))) hd (by
    intro b v hb
    rw [hasExit, firstFrame_delimit, afterFrame_delimit]
    apply anyF_decode he
    intro r e hr
    obtain ⟨ha, hc⟩ := decode_pair_fields hr
    simp only [firstFrame_delimit, afterFrame_delimit, natMemRaw_eq hd, Option.some.inj ha,
      Option.some.inj hc, Option.some.inj hb])]
  simp only [List.all_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem, decide_eq_true_eq]
  refine forall_congr' fun v => forall_congr' fun _ => ?_
  constructor
  · rintro ⟨⟨a, b⟩, h, ⟨ha, rfl⟩ | ⟨hb, rfl⟩⟩
    · exact ⟨a, ha, .inl h⟩
    · exact ⟨b, hb, .inr h⟩
  · rintro ⟨u, hu, h | h⟩
    · exact ⟨_, h, .inl ⟨hu, rfl⟩⟩
    · exact ⟨_, h, .inr ⟨hu, rfl⟩⟩

private def verify (claw : Bits → Bool) (q : Bits × Bits) : Bool :=
  let x := q.1
  let D := q.2
  let N := firstFrame x
  let E := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame x)
  let d := bitDecode (α := List ℕ) D
  (bitDecode (α := DominatingSetInstance) x).isSome &&
    (simple N E && !claw x && decide (0 < decodeNat K) && !decide (decodeNat N < decodeNat K)) &&
    (d.any (fun l => decide l.Nodup) &&
      !decide (decodeNat K + d.elim 0 List.length < decodeNat N) &&
      allF hasExit (delimit D ++ E) D)

private theorem polyVerify {claw : Bits → Bool} (ht : IsPolyTime claw) :
    IsPolyTime (verify claw) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have unpack : IsPolyTime unframeBits := polyBlocks ..
  have x := f.comp unpack
  have d := a.comp unpack
  have n := x.comp f
  have e := (x.comp a).comp f
  have k := (x.comp a).comp a
  have valid := polyDecodable_prod polyDecodable_nat (polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) polyDecodable_nat)
  have rev := polyAllF (P := fun es b => !arcRaw es (afterFrame b) (firstFrame b))
    (polyNotB (polyArcRaw f (a.comp a) (a.comp f))) e e
  have graph := combine Bool.and (combine Bool.and (polyNodupRaw false e)
    (polyAllF polyArcOkRaw n e)) rev
  have wf := combine Bool.and (combine Bool.and (combine Bool.and graph (polyNotB (x.comp ht)))
    (polyNatLt (polyConst []) k)) (polyNotB (polyNatLt n k))
  have exit : IsPolyTime fun s => hasExit (firstFrame s) (afterFrame s) := by
    unfold hasExit
    refine polyAnyF ?_ (polyPack (f.comp f) a) (f.comp a)
    exact combine Bool.or
      (combine Bool.and (polyNotB (polyNatMemRaw (f.comp f) (a.comp f)))
        (polyNatEq (a.comp a) (f.comp a)))
      (combine Bool.and (polyNotB (polyNatMemRaw (f.comp f) (a.comp a)))
        (polyNatEq (a.comp f) (f.comp a)))
  have count := PolyRaw.length.decodeElim (polyCanonical_list polyCanonical_nat)
    (polyDecodable_list polyDecodable_nat) 0
  have budget := polyNotB (polyNatLt (polyEncodeAdd k ((d.comp count).comp polyEncode)) n)
  have cert := combine Bool.and (combine Bool.and (polyNodupNat d) budget)
    (polyAllF exit (polyPack d e) d)
  refine polyFromRaw (combine Bool.and (combine Bool.and (valid _ x) wf) cert) ?_
  rintro ⟨s, w⟩
  simp only [Function.comp_apply, PolyRaw.encode_pair, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, PolyRaw.encode_nat, decode_encodeNat, verify, simple]
  rfl

/-- **DOMINATING SET for claw-free graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem dominatingSetClawFree_mem_NP :
    dominatingSetClawFreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨claw, ht, spec⟩ := GraphColoring.exists_isPolyTime_isIndContained
    (SimpleGraph.starGraph (0 : Fin 4)) (by simp only [SimpleGraph.starGraph_adj]; decide)
  refine ⟨Polynomial.C 2 * Polynomial.X * (Polynomial.C 2 * (Polynomial.X + 1) + 1),
    verify claw, polyVerify ht, fun x => ?_⟩
  unfold dominatingSetClawFreeDec
  cases hx : bitDecode (α := DominatingSetInstance) x with
  | none => simp [verify, hx]
  | some i =>
    obtain ⟨hn, hr⟩ := decode_pair_fields hx
    obtain ⟨he, hk⟩ := decode_pair_fields hr
    have check {D : Bits} {d : List ℕ} (hd : bitDecode D = some d) :
        verify claw (x, D) = true ↔ WellFormed i ∧ Omissions i d := by
      simp only [verify, hx, hd, Option.isSome_some, Option.any_some, Option.elim_some,
        Bool.and_eq_true, true_and, simple_iff hx, Bool.not_eq_true', Option.some.inj hn,
        Option.some.inj hk, decide_eq_true_eq, decide_eq_false_iff_not, not_lt, exits_iff hd he,
        WellFormed, Omissions, and_assoc]
      refine and_congr_right fun hw => ?_
      rw [SimpleGraph.isClawFree_iff_not_isIndContained, Bool.eq_false_iff]
      exact and_congr (not_congr (spec x i hx hw)) Iff.rfl
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨d, hd⟩ := (feasible_iff hw.1).mp hf
      exact ⟨bitEncode d, by simpa using short hx hw.1 hd,
        (check (bitDecode_bitEncode _)).mpr ⟨hw, hd⟩⟩
    · rintro ⟨D, -, h⟩
      cases hd : bitDecode (α := List ℕ) D with
      | none => simp [verify, hd] at h
      | some d =>
        obtain ⟨hw, hc⟩ := (check hd).mp h
        exact ⟨hw, (feasible_iff hw.1).mpr ⟨d, hc⟩⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetClawFree
